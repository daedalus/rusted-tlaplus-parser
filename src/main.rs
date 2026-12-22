use std::io::Read;
use rusted_tlaplus_parser::{parse_module_with, Dialect, UnitKind};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let flag = |f: &str| args.iter().any(|a| a == f);
    let Some(path) = args.iter().find(|a| !a.starts_with("--") || *a == "-") else {
        eprintln!("usage: rusted-tlaplus-parser [--ast|--fmt] [--sany-2024] <file.tla | ->");
        std::process::exit(2);
    };
    let mut src = String::new();
    let res = if path == "-" {
        std::io::stdin().read_to_string(&mut src).map(|_| ())
    } else {
        std::fs::read_to_string(path).map(|s| src = s)
    };
    if let Err(e) = res {
        eprintln!("{path}: {e}");
        std::process::exit(2);
    }
    let dialect = if flag("--sany-2024") { Dialect::Sany2024 } else { Dialect::Current };
    match parse_module_with(&src, dialect) {
        Ok(m) => {
            if flag("--ast") {
                println!("{m:#?}");
            } else if flag("--fmt") {
                println!("{m}");
            } else {
                let defs = m.units.iter().filter(|u| matches!(u.kind, UnitKind::OpDef { .. } | UnitKind::FnDef { .. })).count();
                println!("OK: module {} ({} units, {} definitions)", m.name, m.units.len(), defs);
            }
        }
        Err(e) => {
            eprintln!("{path}:{e}");
            std::process::exit(1);
        }
    }
}
