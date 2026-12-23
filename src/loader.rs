//! Finds and parses every module a specification depends on.
//!
//! A module named in `EXTENDS` or `INSTANCE` is looked up, in order, among: modules nested in the
//! importing file (or in modules it extends), sources given with [`Loader::module_source`], the
//! root file's directory, the directories given with [`Loader::library_dir`], the standard
//! modules bundled with this crate, and further modules written after the root module in its file.
use crate::ast::*;
use crate::deep::deeper;
use crate::diag::{Code, Diagnostic};
use crate::ops::Dialect;
use crate::parser::parse_module_with;
use crate::visit::{self, Visit};
use std::collections::HashMap;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The standard modules distributed with the TLA+ tools (MIT licence, see `src/std/LICENSE`).
const STANDARD: &[(&str, &str)] = &[
    ("Bags", include_str!("std/Bags.tla")),
    ("FiniteSets", include_str!("std/FiniteSets.tla")),
    ("Integers", include_str!("std/Integers.tla")),
    ("Json", include_str!("std/Json.tla")),
    ("Naturals", include_str!("std/Naturals.tla")),
    ("Randomization", include_str!("std/Randomization.tla")),
    ("RealTime", include_str!("std/RealTime.tla")),
    ("Reals", include_str!("std/Reals.tla")),
    ("Sequences", include_str!("std/Sequences.tla")),
    ("TLC", include_str!("std/TLC.tla")),
    ("TLCExt", include_str!("std/TLCExt.tla")),
    ("Toolbox", include_str!("std/Toolbox.tla")),
];

/// Source text of a bundled standard module.
pub fn standard_module(name: &str) -> Option<&'static str> {
    STANDARD.iter().find(|(n, _)| *n == name).map(|(_, s)| *s)
}

#[derive(Debug, Clone)]
pub struct SourceFile {
    /// Path of the file, or `<Name>` for a bundled or in-memory module.
    pub path: String,
    pub text: String,
    pub module: Module,
}

/// A root module and everything it imports. Each file comes after the files it depends on, so
/// the root is last.
#[derive(Debug, Clone)]
pub struct Spec {
    pub files: Vec<SourceFile>,
}

impl Spec {
    pub fn root(&self) -> &SourceFile {
        self.files.last().expect("a loaded spec has a root file")
    }
}

#[derive(Debug, Clone, Default)]
pub struct Loader {
    dialect: Dialect,
    dirs: Vec<PathBuf>,
    memory: HashMap<String, String>,
}

impl Loader {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn dialect(mut self, dialect: Dialect) -> Self {
        self.dialect = dialect;
        self
    }

    /// Adds a directory searched for `Name.tla` after the root file's own directory.
    pub fn library_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.dirs.push(dir.into());
        self
    }

    /// Supplies the source of module `name` from memory. It takes priority over files.
    pub fn module_source(mut self, name: impl Into<String>, source: impl Into<String>) -> Self {
        self.memory.insert(name.into(), source.into());
        self
    }

    /// Loads the specification whose root module is in the file at `path`.
    pub fn load_file(&self, path: impl AsRef<Path>) -> Result<Spec, Vec<Diagnostic>> {
        let path = path.as_ref();
        let shown = path.display().to_string();
        let text = std::fs::read_to_string(path).map_err(|e| {
            vec![Diagnostic { code: Code::ModuleNotFound, message: e.to_string(), path: shown.clone(), span: None }]
        })?;
        let mut dirs = vec![path.parent().map(Path::to_path_buf).unwrap_or_default()];
        dirs.extend(self.dirs.iter().cloned());
        let stem = path.file_stem().map(|s| s.to_string_lossy().into_owned());
        self.run(dirs, shown, text, stem)
    }

    /// Loads the specification whose root module is `source`.
    pub fn load_source(&self, source: &str) -> Result<Spec, Vec<Diagnostic>> {
        self.run(self.dirs.clone(), "<input>".into(), source.to_string(), None)
    }

    fn run(&self, dirs: Vec<PathBuf>, path: String, text: String, name: Option<String>) -> Result<Spec, Vec<Diagnostic>> {
        let root = (path.clone(), text.clone());
        let mut run = Run { loader: self, dirs, root, files: Vec::new(), state: HashMap::new(), chain: Vec::new(), diags: Vec::new() };
        run.load(path, text, None, name.as_deref());
        if run.diags.is_empty() {
            Ok(Spec { files: run.files })
        } else {
            Err(run.diags)
        }
    }
}

/// The modules nested in a module, which importers of that module can refer to.
#[derive(Debug, Default)]
struct Nested(HashMap<String, Arc<Nested>>);

impl Drop for Nested {
    /// Without recursion, unlike the default.
    fn drop(&mut self) {
        let mut modules: Vec<_> = self.0.drain().collect();
        while let Some((_, module)) = modules.pop() {
            modules.extend(Arc::into_inner(module).into_iter().flat_map(|mut m| std::mem::take(&mut m.0)));
        }
    }
}

enum State {
    Loading,
    Done(Arc<Nested>),
    Failed,
}

struct Run<'a> {
    loader: &'a Loader,
    dirs: Vec<PathBuf>,
    /// Path and text of the root file.
    root: (String, String),
    files: Vec<SourceFile>,
    state: HashMap<String, State>,
    /// Names of the files being loaded, from the root down.
    chain: Vec<String>,
    diags: Vec<Diagnostic>,
}

impl Run<'_> {
    /// Parses a module and loads what it imports. With `section`, only that part of `text`.
    fn load(&mut self, path: String, text: String, section: Option<Range<usize>>, name: Option<&str>) -> Option<Arc<Nested>> {
        // Blanking out what precedes the section keeps the positions in it right.
        let padded = section.map(|s| {
            let blank = text[..s.start].bytes().map(|b| if b == b'\n' { '\n' } else { ' ' });
            blank.chain(text[s].chars()).collect::<String>()
        });
        let module = match parse_module_with(padded.as_deref().unwrap_or(&text), self.loader.dialect) {
            Ok(m) => m,
            Err(e) => {
                let at = Pos { offset: offset_of(&text, e.line, e.col), line: e.line, col: e.col };
                let span = Some(Span { start: at, end: at });
                self.diags.push(Diagnostic { code: Code::Syntax, message: e.message, path, span });
                return None;
            }
        };
        if let Some(name) = name.filter(|n| module.name != **n) {
            self.diags.push(Diagnostic {
                code: Code::ModuleNameMismatch,
                message: format!("module `{}` is in a file named `{name}.tla`", module.name),
                path,
                span: Some(module.name.span),
            });
            return None;
        }
        let key = module.name.text.clone();
        self.state.insert(key.clone(), State::Loading);
        self.chain.push(key.clone());
        let mut imports = Imports { run: self, path: &path, scopes: Vec::new() };
        let nested = Arc::new(deeper(|| imports.module(&module)));
        self.chain.pop();
        self.state.insert(key, State::Done(nested.clone()));
        self.files.push(SourceFile { path, text, module });
        Some(nested)
    }

    /// Makes the external module `name` available, reporting problems at its use in `path`.
    fn import(&mut self, name: &Name, path: &str) -> Option<Arc<Nested>> {
        let fail = |code, message| Diagnostic { code, message, path: path.to_string(), span: Some(name.span) };
        match self.state.get(&name.text) {
            Some(State::Done(nested)) => return Some(nested.clone()),
            Some(State::Failed) => return None,
            Some(State::Loading) => {
                let from = self.chain.iter().position(|n| *name == **n).unwrap_or(0);
                let cycle = self.chain[from..].join(" -> ");
                self.diags.push(fail(Code::CircularDependency, format!("circular dependency: {cycle} -> {name}")));
                return None;
            }
            None => {}
        }
        let found = self.find(name);
        let result = match found {
            Some((path, Ok(text))) => self.load(path, text, None, Some(name)),
            Some((file, Err(e))) => {
                self.diags.push(fail(Code::ModuleNotFound, format!("cannot read `{file}`: {e}")));
                None
            }
            None => match section(&self.root.1, name) {
                Some(range) => {
                    let (path, text) = self.root.clone();
                    self.load(path, text, Some(range), Some(name))
                }
                None => {
                    self.diags.push(fail(Code::ModuleNotFound, format!("cannot find module `{name}`")));
                    None
                }
            },
        };
        if result.is_none() {
            self.state.insert(name.text.clone(), State::Failed);
        }
        result
    }

    fn find(&self, name: &str) -> Option<(String, std::io::Result<String>)> {
        if let Some(text) = self.loader.memory.get(name) {
            return Some((format!("<{name}>"), Ok(text.clone())));
        }
        for dir in &self.dirs {
            let file = dir.join(format!("{name}.tla"));
            if file.is_file() {
                return Some((file.display().to_string(), std::fs::read_to_string(&file)));
            }
        }
        standard_module(name).map(|text| (format!("<{name}>"), Ok(text.to_string())))
    }
}

/// The part of a file from the line `---- MODULE name ----` to the next line starting with `====`.
fn section(text: &str, name: &str) -> Option<Range<usize>> {
    let is_header = |line: &str| {
        let line = line.trim_end_matches(['\r', '\n']);
        let rest = line.trim_start_matches('-');
        let title = rest.trim_end_matches('-');
        line.len() - rest.len() >= 4
            && rest.len() - title.len() >= 3
            && title.trim().strip_prefix("MODULE").is_some_and(|n| n.starts_with([' ', '\t']) && n.trim() == name)
    };
    let (mut at, mut start) = (0, None);
    for line in text.split_inclusive('\n') {
        if start.is_none() && is_header(line) {
            start = Some(at);
        }
        at += line.len();
        if start.is_some() && line.starts_with("====") {
            break;
        }
    }
    start.map(|s| s..at)
}

/// Byte offset of a 1-based line and column.
fn offset_of(text: &str, line: usize, col: usize) -> usize {
    let start: usize = text.split_inclusive('\n').take(line - 1).map(str::len).sum();
    let rest = &text[start.min(text.len())..];
    start + rest.char_indices().nth(col - 1).map_or(rest.len(), |(i, _)| i)
}

/// Walks one file in source order and loads what it imports.
struct Imports<'r, 'a> {
    run: &'r mut Run<'a>,
    path: &'r str,
    /// Nested modules visible at this point, innermost module last.
    scopes: Vec<Nested>,
}

impl Imports<'_, '_> {
    fn module(&mut self, m: &Module) -> Nested {
        self.scopes.push(Nested::default());
        for e in &m.extends {
            if let Some(nested) = self.lookup(e) {
                let inherited = nested.0.iter().map(|(n, m)| (n.clone(), m.clone()));
                self.scopes.last_mut().unwrap().0.extend(inherited);
            }
        }
        m.units.iter().for_each(|u| self.visit_unit(u));
        self.scopes.pop().unwrap()
    }

    fn lookup(&mut self, name: &Name) -> Option<Arc<Nested>> {
        match self.scopes.iter().rev().find_map(|s| s.0.get(&name.text)) {
            Some(nested) => Some(nested.clone()),
            None => self.run.import(name, self.path),
        }
    }
}

impl Visit for Imports<'_, '_> {
    fn visit_expr(&mut self, e: &Expr) {
        deeper(|| visit::walk_expr(self, e))
    }

    fn visit_unit(&mut self, u: &Unit) {
        if let UnitKind::Module(m) = &u.kind {
            let nested = deeper(|| self.module(m));
            self.scopes.last_mut().unwrap().0.insert(m.name.text.clone(), Arc::new(nested));
        } else {
            visit::walk_unit(self, u);
        }
    }

    fn visit_instance(&mut self, i: &Instance) {
        self.lookup(&i.module);
        visit::walk_instance(self, i);
    }
}
