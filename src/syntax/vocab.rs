//! The leaf vocabulary the other nodes store, holding no node itself: control kinds, edge
//! sets, destruction kinds, region classes and names, integer and float types, lengths,
//! borrow mutability, atomic orderings; and `Commas`, the list printer every node's one-line
//! text uses.

use std::fmt;
use std::sync::Arc;

/// Control kinds (core.md §1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    Tail,
    Fallible,
    Raise,
    Terminal,
    Linear,
    Once,
}

impl Kind {
    pub fn edges(self) -> Edges {
        let (a, s) = match self {
            Kind::Tail | Kind::Terminal => (false, false),
            Kind::Fallible | Kind::Raise => (true, false),
            Kind::Linear => (false, true),
            Kind::Once => (true, true),
        };
        Edges { a, s }
    }
    /// Suspending kinds bind a continuation in their clauses.
    pub fn suspends(self) -> bool {
        matches!(self, Kind::Linear | Kind::Once)
    }

    pub const ALL: [Kind; 6] = [
        Kind::Tail,
        Kind::Fallible,
        Kind::Raise,
        Kind::Terminal,
        Kind::Linear,
        Kind::Once,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Kind::Tail => "tail",
            Kind::Fallible => "fallible",
            Kind::Raise => "raise",
            Kind::Terminal => "terminal",
            Kind::Linear => "linear",
            Kind::Once => "once",
        }
    }

    pub fn from_name(s: &str) -> Option<Kind> {
        Kind::ALL.into_iter().find(|k| k.name() == s)
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// An edge set ω ⊆ {A, S}.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Edges {
    pub a: bool,
    pub s: bool,
}

impl Edges {
    pub const ALL: Edges = Edges { a: true, s: true };
    pub fn subset(self, o: Edges) -> bool {
        (!self.a || o.a) && (!self.s || o.s)
    }
    pub fn union(self, o: Edges) -> Edges {
        Edges {
            a: self.a || o.a,
            s: self.s || o.s,
        }
    }
    pub fn intersect(self, o: Edges) -> Edges {
        Edges {
            a: self.a && o.a,
            s: self.s && o.s,
        }
    }
    pub fn minus(self, o: Edges) -> Edges {
        Edges {
            a: self.a && !o.a,
            s: self.s && !o.s,
        }
    }
}

impl fmt::Display for Edges {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match (self.a, self.s) {
            (false, false) => "{}",
            (true, false) => "{A}",
            (false, true) => "{S}",
            (true, true) => "{A, S}",
        })
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Destr {
    #[default]
    Forget,
    Destruct,
    Linear,
}

impl fmt::Display for Destr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl Destr {
    pub const ALL: [Destr; 3] = [Destr::Forget, Destr::Destruct, Destr::Linear];

    pub fn name(self) -> &'static str {
        match self {
            Destr::Forget => "forget",
            Destr::Destruct => "destruct",
            Destr::Linear => "linear",
        }
    }

    pub fn from_name(s: &str) -> Option<Destr> {
        Destr::ALL.into_iter().find(|d| d.name() == s)
    }

    pub fn join(self, o: Self) -> Self {
        self.max(o)
    }

    pub fn meet(self, o: Self) -> Self {
        self.min(o)
    }
}

/// What a handler's clauses may assume of an abstract answer type: its destruction kind,
/// whether it is copy and portable, and whether destroying it performs nothing (an empty drop
/// row: no effect atoms, `get`s or frees; R-Bound). The most permissive bound, for a `with`,
/// assumes the least: `linear`, not copy, not portable, any drop row.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AnswerKind {
    pub destr: Destr,
    pub copy: bool,
    pub portable: bool,
    pub quiet: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegionClass {
    Arena,
    Tracked,
    Pool,
}

impl fmt::Display for RegionClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            RegionClass::Arena => "Arena",
            RegionClass::Tracked => "Tracked",
            RegionClass::Pool => "Pool",
        })
    }
}

/// The region name a struct declaration uses for its own home region (design §4.5).
pub const HOME: &str = "home";

/// The ambient region of a function signature (design §4.5 rule 2).
pub const AMBIENT: &str = "_";

/// The caller's ambient region inside a function body (design decision 47).
pub const CALLER: &str = "caller";

/// The region of memory no Weir region owns, which C allocated or maps (`Ptr[foreign] T`,
/// systems.md §3.4).
pub const FOREIGN_REGION: &str = "foreign";

/// The prefix of the struct a closure-trait literal lowers to, `Clo__N_M`, which no surface name
/// holds (`__`): the lowering names the struct so, and the checker reads a struct literal so
/// named as a closure's captures (R-Loan).
pub const CLOSURE_STRUCT: &str = "Clo__";

/// An `Rc` cell's count: `Plain` (`Rc`, one thread) or `Atomic` (`Arc`, shared across threads,
/// its payload frozen; decision 775).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Count {
    Plain,
    Atomic,
}

impl Count {
    /// The type constructor's name: `Rc` or `Arc`.
    pub fn type_name(self) -> &'static str {
        match self {
            Count::Plain => "Rc",
            Count::Atomic => "Arc",
        }
    }
}

/// Whether a `dyn` box may hold a borrow (R-Dyn clause 3): `Owned` holds none, Rust's
/// `Box<dyn Fn()>` with its `'static` default, and is the unmarked form; `Borrows` may hold
/// `&` copies, Rust's `Box<dyn Fn() + 'a>`, written `Box[r] dyn & fn…` (surface
/// `Box<dyn Fn() + &>`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DynHolds {
    Owned,
    Borrows,
}

impl DynHolds {
    /// `Borrows` where a front end's flag says the marker was written.
    pub fn of(borrows: bool) -> DynHolds {
        match borrows {
            true => DynHolds::Borrows,
            false => DynHolds::Owned,
        }
    }

    /// The Core W marker after `dyn [mut]`: `& ` or nothing.
    pub fn marker(self) -> &'static str {
        match self {
            DynHolds::Owned => "",
            DynHolds::Borrows => "& ",
        }
    }
}

/// Whether a borrow may write through: `&` (`Shared`) or `&mut` (`Mut`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mutability {
    Shared,
    Mut,
}

impl Mutability {
    /// `Mut` where a front end's flag says `&mut` was written.
    pub fn of(mutable: bool) -> Mutability {
        if mutable {
            Mutability::Mut
        } else {
            Mutability::Shared
        }
    }

    pub fn is_mut(self) -> bool {
        self == Mutability::Mut
    }

    /// The borrow's written operator: `&` or `&mut `.
    pub fn prefix(self) -> &'static str {
        match self {
            Mutability::Shared => "&",
            Mutability::Mut => "&mut ",
        }
    }
}

/// The length of an `Array[n] T`, `Simd[n] T` or `Mask[n] T`: an integer literal, or a `usize`
/// `const` (W-Const clause 3) with the value `fill_values` wrote in, `None` while it has none
/// (R-Comptime clause 2). A known length compares, orders and hashes by its value alone, so
/// `Array[N] u8` is `Array[4] u8` when `N` is 4; one without a value is equal only to itself,
/// by the `const` it names.
#[derive(Clone, Debug)]
pub enum Len {
    Lit(u64),
    Const(Arc<str>, Option<u64>),
}

impl Len {
    /// The number of bytes, once known.
    pub fn value(&self) -> Option<u64> {
        match self {
            Len::Lit(n) => Some(*n),
            Len::Const(_, n) => *n,
        }
    }

    /// `value` in a checked program, where every `const` has one (R-Comptime clause 2).
    pub fn known(&self) -> u64 {
        self.value()
            .expect("a checked program's lengths have values")
    }

    /// What equality, order and hashing read: the value, or the unvalued `const`'s name.
    fn key(&self) -> Result<u64, &str> {
        match self {
            Len::Lit(n) | Len::Const(_, Some(n)) => Ok(*n),
            Len::Const(c, None) => Err(c),
        }
    }
}

impl PartialEq for Len {
    fn eq(&self, o: &Self) -> bool {
        self.key() == o.key()
    }
}

impl Eq for Len {}

impl PartialOrd for Len {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Len {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        self.key().cmp(&o.key())
    }
}

impl std::hash::Hash for Len {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.key().hash(h)
    }
}

impl fmt::Display for Len {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Len::Lit(n) => write!(f, "{n}"),
            Len::Const(c, _) => super::Name::plain(c).fmt(f),
        }
    }
}

/// Fixed-width integer types (systems.md §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
}

impl IntTy {
    pub const ALL: [IntTy; 10] = [
        IntTy::I8,
        IntTy::I16,
        IntTy::I32,
        IntTy::I64,
        IntTy::Isize,
        IntTy::U8,
        IntTy::U16,
        IntTy::U32,
        IntTy::U64,
        IntTy::Usize,
    ];

    pub fn from_name(s: &str) -> Option<IntTy> {
        Some(match s {
            "i8" => IntTy::I8,
            "i16" => IntTy::I16,
            "i32" => IntTy::I32,
            "i64" => IntTy::I64,
            "isize" => IntTy::Isize,
            "u8" => IntTy::U8,
            "u16" => IntTy::U16,
            "u32" => IntTy::U32,
            "u64" => IntTy::U64,
            "usize" => IntTy::Usize,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::Isize => "isize",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::Usize => "usize",
        }
    }

    /// Two's-complement wrapping of `x` into this width and signedness.
    pub fn wrap(self, x: i128) -> i128 {
        match self {
            IntTy::I8 => (x as i8) as i128,
            IntTy::I16 => (x as i16) as i128,
            IntTy::I32 => (x as i32) as i128,
            IntTy::I64 | IntTy::Isize => (x as i64) as i128,
            IntTy::U8 => (x as u8) as i128,
            IntTy::U16 => (x as u16) as i128,
            IntTy::U32 => (x as u32) as i128,
            IntTy::U64 | IntTy::Usize => (x as u64) as i128,
        }
    }

    pub fn signed(self) -> bool {
        matches!(
            self,
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize
        )
    }

    /// Execution bit width in the reference interpreter (64-bit pointer width for `isize`/`usize`).
    pub fn bits(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 | IntTy::Isize | IntTy::Usize => 64,
        }
    }

    pub fn min_val(self) -> i128 {
        match self {
            IntTy::I8 => i8::MIN as i128,
            IntTy::I16 => i16::MIN as i128,
            IntTy::I32 => i32::MIN as i128,
            IntTy::I64 | IntTy::Isize => i64::MIN as i128,
            IntTy::U8 | IntTy::U16 | IntTy::U32 | IntTy::U64 | IntTy::Usize => 0,
        }
    }

    pub fn max_val(self) -> i128 {
        match self {
            IntTy::I8 => i8::MAX as i128,
            IntTy::I16 => i16::MAX as i128,
            IntTy::I32 => i32::MAX as i128,
            IntTy::I64 | IntTy::Isize => i64::MAX as i128,
            IntTy::U8 => u8::MAX as i128,
            IntTy::U16 => u16::MAX as i128,
            IntTy::U32 => u32::MAX as i128,
            IntTy::U64 | IntTy::Usize => u64::MAX as i128,
        }
    }

    /// R-Convert: whether every value of `src` fits in `self` on every supported target
    /// (pointer width ≥ 32 bits, at most 64 bits; systems.md §1.1, §1.2).
    pub fn lossless_from(self, src: IntTy) -> bool {
        if self == src {
            return true;
        }
        matches!(
            (src, self),
            (
                IntTy::U8,
                IntTy::U16 | IntTy::U32 | IntTy::U64 | IntTy::Usize
            ) | (IntTy::U16, IntTy::U32 | IntTy::U64 | IntTy::Usize)
                | (IntTy::U32, IntTy::U64 | IntTy::Usize)
                | (IntTy::Usize, IntTy::U64)
                | (
                    IntTy::I8,
                    IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize
                )
                | (IntTy::I16, IntTy::I32 | IntTy::I64 | IntTy::Isize)
                | (IntTy::I32, IntTy::I64 | IntTy::Isize)
                | (IntTy::Isize, IntTy::I64)
                | (
                    IntTy::U8,
                    IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize
                )
                | (IntTy::U16, IntTy::I32 | IntTy::I64 | IntTy::Isize)
                | (IntTy::U32, IntTy::I64)
        )
    }
}

impl fmt::Display for IntTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The IEEE 754 binary formats (systems.md §1.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FloatTy {
    F32,
    F64,
}

impl FloatTy {
    pub const ALL: [FloatTy; 2] = [FloatTy::F32, FloatTy::F64];

    pub fn from_name(s: &str) -> Option<FloatTy> {
        Some(match s {
            "f32" => FloatTy::F32,
            "f64" => FloatTy::F64,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            FloatTy::F32 => "f32",
            FloatTy::F64 => "f64",
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            FloatTy::F32 => 32,
            FloatTy::F64 => 64,
        }
    }

    /// The unsigned integer type of the same width (`to_bits`, `from_bits`).
    pub fn bits_ty(self) -> IntTy {
        match self {
            FloatTy::F32 => IntTy::U32,
            FloatTy::F64 => IntTy::U64,
        }
    }

    /// The bits of the literal digits `s` rounded to this type, ties to even (`f32` bits in
    /// the low 32); `None` when they round to infinity (systems.md §1.7).
    pub fn lit_bits(self, s: &str) -> Option<u64> {
        match self {
            FloatTy::F32 => (s.parse::<f32>().ok())
                .filter(|x| x.is_finite())
                .map(|x| u64::from(x.to_bits())),
            FloatTy::F64 => (s.parse::<f64>().ok())
                .filter(|x| x.is_finite())
                .map(f64::to_bits),
        }
    }

    /// R-Convert: whether every value of integer type `src` is exactly a value of this type
    /// (its significand holds 24 or 53 bits; systems.md §1.7).
    pub fn exact_from_int(self, src: IntTy) -> bool {
        let width = match src {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 | IntTy::Isize | IntTy::Usize => 64,
        };
        match self {
            FloatTy::F32 => width <= 16,
            FloatTy::F64 => width <= 32,
        }
    }
}

impl fmt::Display for FloatTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Memory orderings for `Atomic[T]` operations (systems.md §4.1–§4.2, R-AtomicOrd).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AtomicOrd {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl AtomicOrd {
    pub const ALL: [AtomicOrd; 5] = [
        AtomicOrd::Relaxed,
        AtomicOrd::Acquire,
        AtomicOrd::Release,
        AtomicOrd::AcqRel,
        AtomicOrd::SeqCst,
    ];

    pub fn from_name(s: &str) -> Option<AtomicOrd> {
        Some(match s {
            "Relaxed" => AtomicOrd::Relaxed,
            "Acquire" => AtomicOrd::Acquire,
            "Release" => AtomicOrd::Release,
            "AcqRel" => AtomicOrd::AcqRel,
            "SeqCst" => AtomicOrd::SeqCst,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            AtomicOrd::Relaxed => "Relaxed",
            AtomicOrd::Acquire => "Acquire",
            AtomicOrd::Release => "Release",
            AtomicOrd::AcqRel => "AcqRel",
            AtomicOrd::SeqCst => "SeqCst",
        }
    }

    /// Whether `self` acquires from the atomic cell's modification clock.
    pub fn acquires(self) -> bool {
        matches!(
            self,
            AtomicOrd::Acquire | AtomicOrd::AcqRel | AtomicOrd::SeqCst
        )
    }

    /// Whether `self` releases into the atomic cell's modification clock.
    pub fn releases(self) -> bool {
        matches!(
            self,
            AtomicOrd::Release | AtomicOrd::AcqRel | AtomicOrd::SeqCst
        )
    }

    /// R-AtomicOrd: whether failure ordering `self` is no stronger than success ordering `succ`
    /// and is not `Release` or `AcqRel`.
    pub fn valid_fail_for(self, succ: AtomicOrd) -> bool {
        match self {
            AtomicOrd::Relaxed => true,
            AtomicOrd::Acquire => matches!(
                succ,
                AtomicOrd::Acquire | AtomicOrd::AcqRel | AtomicOrd::SeqCst
            ),
            AtomicOrd::SeqCst => succ == AtomicOrd::SeqCst,
            AtomicOrd::Release | AtomicOrd::AcqRel => false,
        }
    }
}

impl fmt::Display for AtomicOrd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Items printed `a, b, c`.
pub(super) struct Commas<'a, T>(pub(super) &'a [T]);

impl<T: fmt::Display> fmt::Display for Commas<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, x) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            x.fmt(f)?;
        }
        Ok(())
    }
}
