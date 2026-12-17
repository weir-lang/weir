//! Reading one surface file: its tokens (`lex`, with the format-spec grammar of `fmt_spec`), the
//! lossless tree (`cst`), the parser that builds it and recovers from errors (`parse`), the tree's
//! typed view (`ast`), and the formatter that prints a tree back (`format`). This layer sees one
//! file's text at a time: it knows nothing of loading the files a program `use`s, of lowering to
//! Core W, or of drops, which sit above it in `surface`.

pub mod ast;
pub mod cst;
pub mod fmt_spec;
pub mod format;
pub mod lex;
pub mod parse;
