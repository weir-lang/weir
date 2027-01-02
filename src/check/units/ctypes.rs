//! What crosses to C and back (W-Link clauses 3–5, R-ExportType): the types C lays out as Weir
//! does, and the register class each crosses in.

use super::*;

/// A number, whose layout C and Weir share.
fn number(t: &Ty) -> bool {
    matches!(t, Ty::Int | Ty::Fixed(_) | Ty::Float(_))
}

/// `T` of an `Option<T>`, which C sees as `T`'s pointer or null (research/ffi.md §4.5).
pub(crate) fn c_nullable(t: &Ty) -> Option<&Ty> {
    match t {
        Ty::Named(n, None, args) if n == "Option" && args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

/// How one C argument or result travels: two types of one class are one to the C ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::check) enum CClass {
    /// 64 bits in an integer register: a word, an address.
    Word,
    /// Of so many bits, extended as its sign says where they are under 32.
    Narrow(u32, bool),
    Float(FloatTy),
    Nothing,
    /// The call does not return.
    Never,
}

/// The classes `t` crosses in: two for a view, its address and its length.
fn classes(t: &Ty, out: &mut Vec<CClass>) {
    let class = match t {
        Ty::Fixed(it) if it.bits() == 32 => CClass::Narrow(32, false),
        Ty::Fixed(it) if it.bits() < 32 => CClass::Narrow(it.bits(), it.signed()),
        Ty::Bool => CClass::Narrow(1, false),
        Ty::Float(f) => CClass::Float(*f),
        Ty::Unit => CClass::Nothing,
        Ty::Never => CClass::Never,
        Ty::Borrow(_, v, _) if matches!(**v, Ty::Slice(_)) => {
            out.push(CClass::Word);
            CClass::Word
        }
        _ => CClass::Word,
    };
    out.push(class);
}

/// The C type of a function, as its symbol's callers see it: its parameters' classes, then its
/// result's.
pub(super) fn signature(params: &[Param], ret: &Ty) -> Vec<CClass> {
    let mut out = Vec::new();
    for p in params {
        classes(&p.ty, &mut out);
    }
    classes(ret, &mut out);
    out
}

impl Index<'_> {
    /// Storage whose layout is C's, which a pointer handed to or taken from C may address
    /// (W-Link clause 4).
    pub(in crate::check) fn c_storage(&self, t: &Ty) -> bool {
        self.c_storage_in(t, &mut Vec::new())
    }

    /// `c_storage`, `seen` the structs being read: one holding itself by value is W-Type's.
    fn c_storage_in(&self, t: &Ty, seen: &mut Vec<String>) -> bool {
        match t {
            Ty::Array(_, e) => self.c_storage_in(e, seen),
            // A struct may point to another of itself, as a list's node does.
            Ty::Ptr(_, u) => match &**u {
                Ty::Named(n, ..) if seen.iter().any(|s| **s == **n) => true,
                u => self.c_storage_in(u, seen),
            },
            Ty::Atomic(e) => number(e),
            Ty::Named(n, _, args) if !seen.iter().any(|s| **s == **n) => {
                // C keeps no `invariant`, whose facts every read of the struct assumes, and has one
                // that is exported by a handle alone.
                let laid = |s: &StructDecl| s.invariant.is_empty() && !s.exported;
                if !self.struct_decl(n).is_some_and(laid) {
                    return false;
                }
                let fields = self.fields_at(n, args).unwrap_or_default();
                seen.push(n.to_string());
                let all = !fields.is_empty() && fields.iter().all(|f| self.c_storage_in(f, seen));
                seen.pop();
                all
            }
            t => number(t),
        }
    }

    /// A pointer to C storage: a borrow or a `Ptr`, one word.
    fn c_pointer(&self, t: &Ty) -> bool {
        matches!(t, Ty::Borrow(_, inner, _) if self.c_storage(inner))
            || matches!(t, Ty::Ptr(..) if self.c_storage(t))
    }

    /// A view C takes as two arguments, its address then its length.
    fn c_view(&self, t: &Ty) -> bool {
        match t {
            Ty::Borrow(_, inner, _) => {
                matches!(&**inner, Ty::Slice(e) if self.c_storage(e))
            }
            _ => false,
        }
    }

    /// The elements of a view or a borrowed array, which C makes.
    pub(super) fn c_made<'t>(&self, t: &'t Ty) -> Option<&'t Ty> {
        match t {
            Ty::Borrow(_, inner, _) => match &**inner {
                Ty::Slice(e) | Ty::Array(_, e) => Some(e),
                _ => None,
            },
            _ => None,
        }
    }

    /// A value C and Weir pass alike: a scalar, a pointer to C storage or a view of it.
    pub(super) fn c_value(&self, t: &Ty) -> bool {
        number(t) || *t == Ty::Bool || self.c_pointer(t) || self.c_view(t)
    }

    /// What a linked extern may pass to C (W-Link clause 4).
    pub(super) fn c_param(&self, t: &Ty) -> bool {
        self.c_value(t) || *t == Ty::Str || c_nullable(t).is_some_and(|t| self.c_pointer(t))
    }

    /// What C may answer, or an export answer C (W-Link clause 5): a pointer addresses memory
    /// no Weir region owns.
    pub(super) fn c_result(&self, t: &Ty) -> bool {
        let foreign =
            |t: &Ty| matches!(t, Ty::Ptr(r, _) if r == FOREIGN_REGION) && self.c_storage(t);
        number(t)
            || matches!(t, Ty::Bool | Ty::Unit | Ty::Never)
            || foreign(t)
            || c_nullable(t).is_some_and(foreign)
    }
}
