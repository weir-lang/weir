//! `Index::layout`: the canonical size and alignment of a Core W type, the `Layout` an
//! allocation hands its `Alloc` (design decision 52, research/alloc-storage.md §2.1), over the
//! layout arithmetic native code lays out its MIR types with (`crate::layout`), so the
//! interpreter, which keeps no memory layout, asks a clause for the bytes native code will
//! write; native lowering checks the two agree at every allocation it lowers. And
//! `Index::param_alias`: whether a borrow parameter may alias for a call, which native code
//! marks `noalias` and the interpreter's `noalias` monitor watches.

use super::*;
use crate::layout::{self, Field, raise_align, struct_layout};
use crate::syntax::plain_ty;

/// One layout walk: the instances it is inside, and the layout of each it finished.
#[derive(Default)]
struct Laying {
    inside: Vec<Ty>,
    done: crate::fxhash::FxMap<Ty, (usize, usize)>,
}

impl Index<'_> {
    /// `(size, align)` of a value of `ty`, in bytes. A type with no size (a type parameter, an
    /// unsized `Bytes` or `Slice`, a length an unchecked run's failed `const` leaves unvalued,
    /// an abstract answer) is one word: no allocation has one.
    pub fn layout(&self, ty: &Ty) -> (usize, usize) {
        self.layout_in(ty, &mut Laying::default())
    }

    /// `(size, align)` of a `dyn` box's block holding captures of `captures` (R-Dyn): a struct
    /// whose field 0 is the literal's number, an `Int`, then one field per capture, in order.
    pub fn dyn_layout<'t>(&self, captures: impl IntoIterator<Item = &'t Ty>) -> (usize, usize) {
        let fields = std::iter::once(&Ty::Int).chain(captures);
        struct_layout(fields.map(|t| self.layout(t)), |_| ())
    }

    fn layout_in(&self, ty: &Ty, seen: &mut Laying) -> (usize, usize) {
        match ty {
            Ty::Unit | Ty::Never | Ty::Bool => (1, 1),
            Ty::Fixed(it) => {
                let n = (it.bits() / 8) as usize;
                (n, n)
            }
            Ty::Float(ft) => {
                let n = (ft.bits() / 8) as usize;
                (n, n)
            }
            Ty::Char => (4, 4),
            Ty::Int | Ty::Str | Ty::Fd | Ty::Group | Ty::Gen(..) => (8, 8),
            Ty::Bytes(Some(n)) => n.value().map_or((8, 8), |n| (n as usize, 1)),
            // A mask is laid out as its vector: one lane-wide all-ones or zero per lane.
            Ty::Simd(n, lane) | Ty::Mask(n, lane) => n.value().map_or((8, 8), |n| {
                let size = (n * lane.bytes()) as usize;
                (size, size)
            }),
            // `n` elements at the element's stride, which its size already is (R-Array).
            Ty::Array(n, t) => {
                let (size, align) = self.layout_in(t, seen);
                n.value()
                    .map_or((8, 8), |n| (size.saturating_mul(n as usize), align))
            }
            Ty::Mem(_) => layout::words(&layout::MEM),
            Ty::Borrow(_, inner, _) if matches!(**inner, Ty::Bytes(None) | Ty::Slice(..)) => {
                layout::words(&layout::VIEW)
            }
            Ty::Borrow(..)
            | Ty::Boxed(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Rc(..)
            | Ty::Dyn(..)
            | Ty::Cont(..) => (8, 8),
            Ty::Fn(_) => layout::words(&layout::CLOSURE),
            Ty::Waker => layout::words(&layout::WAKER),
            Ty::Queue(..) | Ty::NewQueue => layout::words(&layout::QUEUE),
            Ty::Slots(..) | Ty::NewSlots => layout::words(&layout::SLOTS),
            Ty::Owner(RegionClass::Pool, ..) => layout::POOL,
            Ty::Owner(..) => layout::ARENA,
            Ty::Atomic(t) => self.layout_in(t, seen),
            Ty::Mutex(t) => struct_layout([(8, 8), self.layout_in(t, seen)], |_| ()),
            // An instance's layout is its type's: laid out once per walk, however many fields
            // hold it (`P<P<…>>` with `struct P<T> { a: T, b: T }`, decision 7276). One that
            // holds itself by value is infinite (W-Type) and laid out only by an unchecked run:
            // inside itself it is one word.
            Ty::Named(n, home, args) => {
                if let Some(&l) = seen.done.get(ty) {
                    return l;
                }
                if seen.inside.contains(ty) {
                    return (8, 8);
                }
                seen.inside.push(ty.clone());
                let out = if let Some(s) = self.struct_decl(n) {
                    let sub = subst_for(&s.tparams, args);
                    let fields: Vec<(usize, usize)> = (s.fields.iter())
                        .map(|f| {
                            let t = f.ty.subst_ty(&sub);
                            let t = match home {
                                Some(h) => t.subst_region(HOME, h),
                                None => t,
                            };
                            self.layout_in(&t, seen)
                        })
                        .collect();
                    raise_align(
                        struct_layout(fields, |_| ()),
                        Align::floor(s.align) as usize,
                    )
                } else if let Some(e) = self.enum_decl(n) {
                    let sub = subst_for(&e.tparams, args);
                    let variants: Vec<Vec<Field>> = (e.variants.iter())
                        .map(|v| {
                            (v.fields.iter())
                                .map(|(t, _)| {
                                    let t = t.subst_ty(&sub);
                                    if never_null(&t) {
                                        Field::NonNull
                                    } else {
                                        let (size, align) = self.layout_in(&t, seen);
                                        Field::Plain(size, align)
                                    }
                                })
                                .collect()
                        })
                        .collect();
                    // `align(N)`: as if each value were wrapped in a struct of that alignment.
                    let natural = layout::enum_layout(variants, |_, _| ());
                    raise_align(natural.size_align(), Align::floor(e.align) as usize)
                } else {
                    (8, 8)
                };
                seen.inside.pop();
                seen.done.insert(ty.clone(), out);
                out
            }
            Ty::Param(_) | Ty::Answer(_) | Ty::Error | Ty::Bytes(None) | Ty::Slice(..) => (8, 8),
        }
    }

    /// How a parameter of type `ty` (substituted at the instance) may alias for a call (decisions
    /// 440, 3856): what native code marks `noalias` (`Unique`) and `noalias readonly` (`Frozen`),
    /// and what the interpreter's `noalias` monitor watches (`interp/alias.rs`, core.md §8.24). An
    /// `&mut` is `Unique` and an `&` `Frozen` only when its pointee is plain
    /// (`plain_reach`): R-Loan makes the borrow the only path to its storage for the call, and
    /// W-Type clause 15 freezes what an `&` reaches, but a `Ref`, `Rc` or `Gen` target is
    /// aliasable storage (design §5.7) that a handle read out of the pointee may write
    /// (`q.back.v = 5` with `q.back` the pointee's own handle), and a lock or an atomic is
    /// written behind an `&`. A borrow always lowers to a pointer or a view.
    pub fn param_alias(&self, ty: &Ty) -> Alias {
        let Ty::Borrow(m, pointee, _) = ty else {
            return Alias::May;
        };
        if !plain_reach(self, pointee, &mut Vec::new()) {
            return Alias::May;
        }
        match m {
            Mutability::Mut => Alias::Unique,
            Mutability::Shared => Alias::Frozen,
        }
    }
}

/// Whether no value of `ty` is the null pointer, so that an enum may take null for a
/// field-less variant (`layout::Tag::Null`): a borrow that is no view, the address of a place
/// (a local, a field, a payload, an allocation), and a `Box`, a block of storage, which no
/// allocator places at address 0 (core.md §8.20 *Storage*). A raw `Ptr` may be null
/// (`ptr_null`), and a borrow made from one in `unsafe` code is that code's obligation
/// (R-Provenance). Both are `MirTy::Ptr` natively.
pub fn never_null(ty: &Ty) -> bool {
    match ty {
        Ty::Borrow(_, inner, _) => !matches!(**inner, Ty::Bytes(None) | Ty::Slice(..)),
        Ty::Boxed(..) => true,
        _ => false,
    }
}

/// Whether a pointer parameter may share memory with any other pointer the callee reaches
/// (`Index::param_alias`): a fact of the check both back ends read. `Unique` and `Frozen` are
/// given only where the pointee reaches no storage a `Ref`, `Rc` or `Gen` handle, a lock or an
/// atomic may write behind the borrow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alias {
    May,
    /// The checker proved the pointee reachable only through this parameter for the call (R-Loan, R-Spawn's handing check): LLVM `noalias` on the address, a view's first word.
    Unique,
    /// A shared borrow's pointee, frozen for the call (W-Type clause 15): nothing writes it,
    /// through this parameter or another path. LLVM `noalias readonly`, as Rust's `&T`
    /// without `UnsafeCell`.
    Frozen,
}

/// Whether everything a value of `ty` reaches, through its fields and payloads and through
/// boxes, borrows, `Arc`s and raw pointers (element storage included), is plain data no
/// built-in writes behind a borrow: no `Ref`, `Rc` or `Gen` handle, no `Mutex` or `Atomic`,
/// no closure, continuation, owner or table, and nothing opaque. `seen` holds the
/// named types under visit; one met again adds nothing.
fn plain_reach(idx: &Decls<'_>, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
    match ty {
        plain_ty!() | Ty::Fd | Ty::Group => !matches!(ty, Ty::Waker | Ty::Error),
        Ty::Borrow(_, t, _)
        | Ty::Boxed(_, t)
        | Ty::Ptr(_, t)
        | Ty::Slice(_, t)
        | Ty::Array(_, t)
        | Ty::Rc(Count::Atomic, _, t) => plain_reach(idx, t, seen),
        Ty::Named(n, _, args) => {
            let key = ty.erase_regions();
            if seen.contains(&key) {
                return true;
            }
            seen.push(key);
            (idx.fields_at(n, args)).is_some_and(|fs| fs.iter().all(|t| plain_reach(idx, t, seen)))
        }
        Ty::RRef(..)
        | Ty::Rc(Count::Plain, ..)
        | Ty::Gen(..)
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Mem(_)
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::NewQueue
        | Ty::Slots(..)
        | Ty::NewSlots
        | Ty::Owner(..)
        | Ty::Fn(_)
        | Ty::Dyn(..)
        | Ty::Answer(_)
        | Ty::Param(_) => false,
    }
}
