// Differential-test harness for tla/ (see tla/README.md): reads token strings (one per line),
// parses each with the real parser and prints `ok\t<tree as JSON>` or `err\t-`.
// Usage: cargo build --release --example tlc_diff   (after copying this file to examples/)
use rusted_tlaplus_parser::{parse_expression_with, Dialect, Expr};
use std::io::{self, BufRead};

fn j(e: &Expr) -> String {
    match e {
        Expr::Number(_) => "[\"leaf\"]".into(),
        Expr::Ident(s) => format!("[\"opref\",{:?}]", s),
        Expr::Paren(x) => format!("[\"par\",{}]", j(x)),
        Expr::Prefix { op, arg } => format!("[\"pre\",{:?},{}]", op, j(arg)),
        Expr::Postfix { op, arg } => format!("[\"post\",{:?},{}]", op, j(arg)),
        Expr::Infix { op, lhs, rhs } => format!("[\"inf\",{:?},{},{}]", op, j(lhs), j(rhs)),
        other => format!("[\"OTHER\",{:?}]", other),
    }
}

fn main() {
    let dialect = if std::env::args().nth(1).as_deref() == Some("sany2024") { Dialect::Sany2024 } else { Dialect::Current };
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let src: Vec<&str> = line.split(' ').filter(|t| !t.is_empty())
            .map(|t| if t == "a" { "1" } else { t }).collect();
        let src = src.join(" ");
        match parse_expression_with(&src, dialect) {
            Ok(e) => println!("ok\t{}", j(&e)),
            Err(_) => println!("err\t-"),
        }
    }
}
