//! Prints the tree shape of the body of `Def` as nested parentheses (leaves are `a`),
//! for comparison with SANY's XML export. Prints UNSUPPORTED for constructs not compared.
use rusted_tlaplus_parser::{parse_module_with, Dialect, Expr, Unit};

fn shape(e: &Expr) -> Option<String> {
    let node = |kids: Vec<Option<String>>| -> Option<String> {
        let kids: Option<Vec<String>> = kids.into_iter().collect();
        let kids = kids?;
        Some(if kids.is_empty() { "a".into() } else { format!("({})", kids.join(" ")) })
    };
    match e {
        Expr::Ident(_) | Expr::Number(_) | Expr::Str(_) => Some("a".into()),
        Expr::Paren(i) => shape(i),
        Expr::Infix { lhs, rhs, .. } => node(vec![shape(lhs), shape(rhs)]),
        Expr::Prefix { arg, .. } | Expr::Postfix { arg, .. } => node(vec![shape(arg)]),
        Expr::Apply { args, .. } => node(args.iter().map(shape).collect()),
        Expr::FnApply { f, args } => node(std::iter::once(shape(f)).chain(args.iter().map(shape)).collect()),
        Expr::Tuple(v) | Expr::SetEnum(v) => node(v.iter().map(shape).collect()),
        Expr::Junction { items, .. } => node(items.iter().map(shape).collect()),
        Expr::If { cond, then_branch, else_branch } => node(vec![shape(cond), shape(then_branch), shape(else_branch)]),
        _ => None,
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("file");
    let src = std::fs::read_to_string(path).unwrap();
    let dialect = if std::env::args().any(|a| a == "--sany-2024") { Dialect::Sany2024 } else { Dialect::Current };
    let m = match parse_module_with(&src, dialect) {
        Ok(m) => m,
        Err(_) => return println!("REJECT"),
    };
    for u in m.units.iter().rev() {
        if let Unit::OpDef { def, .. } = u {
            if def.name == "Def" {
                return println!("{}", shape(&def.body).unwrap_or_else(|| "UNSUPPORTED".into()));
            }
        }
    }
    println!("NODEF");
}
