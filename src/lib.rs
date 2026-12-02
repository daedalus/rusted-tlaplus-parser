//! A dependency-free TLA+ parser based on Lamport's *Specifying Systems* grammar.
pub mod ast;
pub mod lexer;
pub mod ops;
pub mod unicode;
pub mod parser;

pub use ast::*;
pub use ops::Dialect;
pub use parser::{parse_expression, parse_expression_with, parse_module, parse_module_with, ParseError};
