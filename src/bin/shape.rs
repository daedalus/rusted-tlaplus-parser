//! Prints the tree shape of the body of `Def` as nested parentheses (leaves are `a`),
//! for comparison with SANY's XML export. Prints UNSUPPORTED for constructs not compared.
use rusted_tlaplus_parser::{parse_module_with, Dialect, Expr, ExprKind, UnitKind};

fn shape(e: &Expr) -> Option<String> {
    let node = |kids: Vec<Option<String>>| -> Option<String> {
        let kids: Option<Vec<String>> = kids.into_iter().collect();
        let kids = kids?;
        Some(if kids.is_empty() { "a".into() } else { format!("({})", kids.join(" ")) })
    };
    match &e.kind {
        ExprKind::Ident(_) | ExprKind::Number(_) | ExprKind::Str(_) => Some("a".into()),
        ExprKind::Paren(i) => shape(i),
        ExprKind::Infix { lhs, rhs, .. } => node(vec![shape(lhs), shape(rhs)]),
        ExprKind::Prefix { arg, .. } | ExprKind::Postfix { arg, .. } => node(vec![shape(arg)]),
        ExprKind::Apply { args, .. } => node(args.iter().map(shape).collect()),
        ExprKind::FnApply { f, args } => node(std::iter::once(shape(f)).chain(args.iter().map(shape)).collect()),
        ExprKind::Tuple(v) | ExprKind::SetEnum(v) => node(v.iter().map(shape).collect()),
        ExprKind::Junction { items, .. } => node(items.iter().map(shape).collect()),
        ExprKind::If { cond, then_branch, else_branch } => node(vec![shape(cond), shape(then_branch), shape(else_branch)]),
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
        if let UnitKind::OpDef { def, .. } = &u.kind {
            if def.name == "Def" {
                return println!("{}", shape(&def.body).unwrap_or_else(|| "UNSUPPORTED".into()));
            }
        }
    }
    println!("NODEF");
}
