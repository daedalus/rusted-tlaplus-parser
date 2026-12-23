//! A dependency-free TLA+ parser based on Lamport's *Specifying Systems* grammar.
pub mod ast;
mod deep;
pub mod diag;
mod hash;
pub mod levels;
pub mod lexer;
pub mod loader;
pub mod ops;
pub mod parser;
mod print;
pub mod resolve;
pub mod unicode;
pub mod visit;

pub use ast::*;
pub use deep::MAX_NESTING;
pub use diag::{Code, Diagnostic, Severity};
pub use levels::{check_levels, Level, Levels};
pub use loader::{Loader, SourceFile, Spec};
pub use ops::Dialect;
pub use parser::{parse_expression, parse_expression_with, parse_module, parse_module_with, ParseError};
pub use resolve::{resolve, Location, Resolution, Substitution, Symbol, SymbolId, SymbolKind};
