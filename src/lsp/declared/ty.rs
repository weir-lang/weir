//! A type as the declarations a buffer reaches write it (`Ty`): a named type with the
//! declaration it resolves to (`Decl`) and its arguments, a reference, an array, a trait's
//! implementor, a type parameter in scope, or what the declarations do not tell; what is behind
//! its references and smart pointers, and how hover shows it. `typing` resolves written types to
//! it; completion lists the members of the declaration it names.

use std::fmt;

use crate::surface::read::cst::{Node, SyntaxKind as K};

/// What a type name names: a struct, enum or trait of a unit (its index and node), or a type
/// no surface file declares, a built-in or prelude one, by its name alone.
#[derive(Clone, Copy, Debug)]
pub(in crate::lsp) enum Decl<'u> {
    Item(usize, &'u Node),
    Builtin,
}

/// Whether `a` and `b`, each a declaration with its name, are one type.
pub(super) fn same(a: (Decl<'_>, &str), b: (Decl<'_>, &str)) -> bool {
    match (a.0, b.0) {
        (Decl::Item(_, n), Decl::Item(_, m)) => std::ptr::eq(n, m),
        (Decl::Builtin, Decl::Builtin) => a.1 == b.1,
        _ => false,
    }
}

/// A type the declarations give an expression.
#[derive(Clone, Debug)]
pub(in crate::lsp) enum Ty<'u> {
    Named {
        decl: Decl<'u>,
        name: &'u str,
        args: Vec<Ty<'u>>,
    },
    Ref {
        mutable: bool,
        to: Box<Ty<'u>>,
    },
    /// Fixed-size array `[T; N]` (including `[u8; N]`).
    Array(Box<Ty<'u>>),
    /// `Self` in a trait: whatever implements it (the trait's unit and node).
    Implementor(usize, &'u Node),
    /// A type parameter in scope at the position asked, by its name: rigid, it has no members
    /// of its own and matches no concrete type.
    Param(&'u str),
    /// What the declarations do not tell: a callee's type parameter nothing fixed. It may be any
    /// type, so it matches every pattern.
    Unknown,
}

impl<'u> Ty<'u> {
    pub(super) fn builtin(name: &'static str, args: Vec<Ty<'u>>) -> Self {
        Ty::Named {
            decl: Decl::Builtin,
            name,
            args,
        }
    }

    pub(super) fn is_u8(&self) -> bool {
        matches!(
            self,
            Ty::Named {
                decl: Decl::Builtin,
                name: "u8",
                ..
            }
        )
    }

    /// The type of the value behind its references and smart pointers (`Box`, `Rc`, `Arc`).
    pub(super) fn deref(&self) -> &Self {
        match self {
            Ty::Ref { to, .. } => to.deref(),
            Ty::Named {
                decl: Decl::Builtin,
                name: "Box" | "Rc" | "Arc",
                args,
            } => args.first().map_or(self, Ty::deref),
            ty => ty,
        }
    }

    /// One dereference (`*x`) through `&`, `Box`, `Rc`, or `Arc`.
    pub(super) fn peel_one(&self) -> Option<Self> {
        match self {
            Ty::Ref { to, .. } => (**to).clone().known(),
            Ty::Named {
                decl: Decl::Builtin,
                name: "Box" | "Rc" | "Arc",
                args,
            } => args.first().cloned().and_then(Ty::known),
            _ => None,
        }
    }

    pub(super) fn known(self) -> Option<Self> {
        (!matches!(self, Ty::Unknown)).then_some(self)
    }

    /// Whether the innermost borrow around a slice in `self` is shared (`&[u8]`,
    /// `&mut &[T]`, `Rc<&[u8]>`): the receivers the compiler looks borrowed-view impls up at
    /// (`innermost_shared_unsized`), a `Box`, `Rc` or `Arc` dereferenced as `method_on` does.
    pub(super) fn is_shared_view(&self) -> bool {
        let mut at = self;
        loop {
            at = match at {
                Ty::Ref { mutable, to } => match &**to {
                    Ty::Named {
                        decl: Decl::Builtin,
                        name: "Slice",
                        ..
                    } => return !mutable,
                    inner => inner,
                },
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Box" | "Rc" | "Arc",
                    args,
                } => match args.first() {
                    Some(inner) => inner,
                    None => return false,
                },
                _ => return false,
            };
        }
    }

    /// Which borrowed-view `impl`s a value of this type has (`is_shared_view`).
    pub(super) fn views(&self) -> RefViews {
        match self.is_shared_view() {
            true => RefViews::Shared,
            false => RefViews::Excluded,
        }
    }
}

/// Each type argument node of `targs` with the argument of `args` at its place, unknown past
/// those `args` holds (a built-in written with none: `None`'s `Option`).
pub(super) fn with_args<'n, 't, 'u>(
    targs: &'n Node,
    args: &'t [Ty<'u>],
) -> impl Iterator<Item = (&'n Node, &'t Ty<'u>)> {
    (targs.child_nodes_of(K::Ty).enumerate()).map(|(k, p)| (p, args.get(k).unwrap_or(&Ty::Unknown)))
}

/// Which `impl`s for a borrowed view (`impl Eq for &[u8]`) a type's members come from: those
/// of a value whose innermost borrow around the view is shared, or none (a type path, an owned
/// or a `&mut` view).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RefViews {
    Shared,
    Excluded,
}

/// As hover shows it: `_` for what the declarations do not tell.
impl fmt::Display for Ty<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Named {
                decl: Decl::Builtin,
                name: "Slice",
                args,
            } if args.len() == 1 => write!(f, "[{}]", args[0]),
            Ty::Named { name, args, .. } => {
                f.write_str(name)?;
                for (k, a) in args.iter().enumerate() {
                    f.write_str(if k == 0 { "<" } else { ", " })?;
                    write!(f, "{a}")?;
                }
                if args.is_empty() {
                    Ok(())
                } else {
                    f.write_str(">")
                }
            }
            Ty::Ref { mutable, to } => write!(f, "&{}{to}", if *mutable { "mut " } else { "" }),
            Ty::Array(elem) => write!(f, "[{elem}; _]"),
            Ty::Implementor(..) => f.write_str("Self"),
            Ty::Param(name) => f.write_str(name),
            Ty::Unknown => f.write_str("_"),
        }
    }
}
