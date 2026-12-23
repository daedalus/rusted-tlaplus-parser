use rusted_tlaplus_parser::{check_levels, parse_module_with, resolve, Diagnostic, Dialect, Loader, UnitKind};
use std::io::Read;

const USAGE: &str = "usage: rusted-tlaplus-parser [--ast|--ast-compact|--fmt|--check] [--sany-2024] [-I dir]... <file.tla | ->";

fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(2);
}

fn main() {
    let (mut mode, mut path, mut dirs) = (String::new(), None, Vec::new());
    let mut dialect = Dialect::Current;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--ast" | "--ast-compact" | "--fmt" | "--check" => mode = a,
            "--sany-2024" => dialect = Dialect::Sany2024,
            "-I" => dirs.push(args.next().unwrap_or_else(|| usage())),
            _ if path.is_none() && (a == "-" || !a.starts_with('-')) => path = Some(a),
            _ => usage(),
        }
    }
    let Some(path) = path else { usage() };
    if mode == "--check" {
        let loader = dirs.into_iter().fold(Loader::new().dialect(dialect), Loader::library_dir);
        std::process::exit(check(&loader, &path));
    }
    let src = if path == "-" { read_stdin() } else { std::fs::read_to_string(&path) };
    let src = src.unwrap_or_else(|e| {
        eprintln!("{path}: {e}");
        std::process::exit(2);
    });
    match parse_module_with(&src, dialect) {
        Ok(m) => match mode.as_str() {
            "--ast" => println!("{m:#?}"),
            "--ast-compact" => println!("{m:?}"),
            "--fmt" => println!("{m}"),
            _ => {
                let is_def = |k: &UnitKind| matches!(k, UnitKind::OpDef { .. } | UnitKind::FnDef { .. });
                let defs = m.units.iter().filter(|u| is_def(&u.kind)).count();
                println!("OK: module {} ({} units, {} definitions)", m.name, m.units.len(), defs);
            }
        },
        Err(e) => {
            eprintln!("{path}:{e}");
            std::process::exit(1);
        }
    }
}

fn read_stdin() -> std::io::Result<String> {
    let mut src = String::new();
    std::io::stdin().read_to_string(&mut src).map(|_| src)
}

/// Loads the spec with everything it imports, checks names and levels, and prints problems.
fn check(loader: &Loader, path: &str) -> i32 {
    let loaded = if path == "-" {
        match read_stdin() {
            Ok(src) => loader.load_source(&src),
            Err(e) => {
                eprintln!("{path}: {e}");
                return 2;
            }
        }
    } else {
        loader.load_file(path)
    };
    let diagnostics = match &loaded {
        Ok(spec) => {
            let names = resolve(spec);
            let levels = if names.has_errors() { vec![] } else { check_levels(spec, &names).diagnostics };
            names.diagnostics.into_iter().chain(levels).collect()
        }
        Err(diagnostics) => diagnostics.clone(),
    };
    diagnostics.iter().for_each(|d| eprintln!("{d}"));
    if diagnostics.iter().any(Diagnostic::is_error) {
        return 1;
    }
    if let Ok(spec) = loaded {
        println!("OK: module {} ({} files)", spec.root().module.name, spec.files.len());
    }
    0
}
