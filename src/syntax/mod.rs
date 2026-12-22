//! Core W concrete syntax: tokens, AST, recursive-descent parser. Bottom to top: positions
//! (`source`); the AST, as the leaf vocabulary (`vocab`), written bounds (`bounds`), types
//! (`ty`), expressions and blocks (`expr`) and declarations (`decl`), with the span walk's
//! trait (`spans`) below the nodes; reserved names (`builtin`), raw identifiers (`raw`) and
//! tokens (`lex`); the tables a program leaves implicit (`derive`, `fill`); the grammar
//! (`parse`); how a message reads to its author (`reading`).

/// The types of plain values: no type argument, region, resource or capability. A type query
/// that tells none of them apart answers them all at once.
macro_rules! plain_ty {
    () => {
        Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Error
            | Ty::Waker
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..)
    };
}

/// The types that hold no type argument, region or release list: every structural walk over
/// `Ty` leaves them as they are.
macro_rules! scalar_ty {
    () => {
        $crate::syntax::plain_ty!()
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Answer(_)
    };
}

/// The types that are handles into a region or its owner, through whose copies code writes one
/// storage (R-TypeBound clause 8).
macro_rules! region_handle_ty {
    () => {
        Ty::RRef(..) | Ty::Gen(..) | Ty::Rc(..) | Ty::Ptr(..) | Ty::Mem(_) | Ty::Owner(..)
    };
}

pub(crate) use {plain_ty, region_handle_ty, scalar_ty};

/// Writes each value to `$f` under `$f`'s own flags, as `write!` does not: `{:#}` of a node,
/// Core W text (`raw`), is `{:#}` of every name in it.
macro_rules! emit {
    ($f:ident; $($x:expr),+ $(,)?) => {{
        $(fmt::Display::fmt(&$x, $f)?;)+
        fmt::Result::Ok(())
    }};
}

pub(crate) use emit;

mod bounds;
mod builtin;
mod decl;
mod derive;
mod expr;
mod fill;
mod lex;
mod parse;
mod raw;
mod reading;
mod source;
mod spans;
mod ty;
mod vocab;

pub use bounds::*;
pub use builtin::*;
pub use decl::*;
pub use derive::*;
pub use expr::*;
pub use fill::*;
pub use lex::*;
pub use parse::*;
pub(crate) use raw::*;
pub use reading::*;
pub use source::*;
pub use spans::*;
pub use ty::*;
pub use vocab::*;
