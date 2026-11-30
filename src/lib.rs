//! A dependency-free TLA+ parser based on Lamport's *Specifying Systems* grammar.
pub mod ast;
pub mod lexer;
pub mod ops;
pub mod parser;

pub use ast::*;
pub use parser::{parse_expression, parse_module, ParseError};
