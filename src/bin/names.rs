//! Reads file paths from stdin and prints `<path> <verdict>` like `difftest/SemV.java`: `ok`,
//! `syntax`, or the SANY codes of the errors found. Arguments are library directories.
//! With `--levels` as the first argument, also checks levels.
use rusted_tlaplus_parser::{check_levels, resolve, Code, Diagnostic, Loader};
use std::collections::BTreeSet;

fn main() {
    let mut args = std::env::args().skip(1).peekable();
    let levels = args.next_if(|a| a == "--levels").is_some();
    let loader = args.fold(Loader::new(), Loader::library_dir);
    for path in std::io::stdin().lines().map(|l| l.expect("stdin is readable")) {
        let diagnostics = match loader.load_file(&path) {
            Ok(spec) => {
                let names = resolve(&spec);
                match levels && !names.has_errors() {
                    true => check_levels(&spec, &names).diagnostics,
                    false => names.diagnostics,
                }
            }
            Err(diagnostics) => diagnostics,
        };
        let errors = || diagnostics.iter().filter(|d| d.is_error());
        let codes: BTreeSet<String> = errors().map(|d: &Diagnostic| d.code.sany().unwrap_or(4004).to_string()).collect();
        let verdict = if errors().any(|d| d.code == Code::Syntax) {
            "syntax".into()
        } else if codes.is_empty() {
            "ok".into()
        } else {
            codes.into_iter().collect::<Vec<_>>().join(",")
        };
        println!("{path} {verdict}");
    }
}
