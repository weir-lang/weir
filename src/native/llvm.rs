//! Textual LLVM IR emission from MIR.

mod debug;

use std::collections::{BTreeSet, HashMap};
use std::fmt::{self, Display, Write as _};

use crate::check::Alias;
use crate::fxhash::FxMap;
use crate::layout::{StoredTag, Tag};
use crate::native::mir::{
    AtomicRmwOp, BitOp, BlockId, BranchHint, CPass, Callee, CasStrength, ConstData, ConvertKind,
    DONE, Direct, FnRoles, FnShape, ForeignDecl, Inline, IrFn, LayoutId, LayoutKind, Layouts, Main,
    MainOut, MirFn, MirProgram, MirTy, NumTy, Operand, OverflowOp, PAGE_ALIGN, Pass, Place,
    PlaceElem, Reloc, RetShape, RtFn, RtTy, Rvalue, STEP_START, SaturatingOp, SimdRv, Stmt,
    Terminator,
};
use crate::native::visit;
use crate::native::{ClaimMode, EmitOpts, Isa, Library, OptLevel, Sanitizer};
use crate::prelude::Feature as CpuFeature;
use crate::syntax::{AtomicOrd, BinOp, BitsOp, FloatOp, FloatTy, IntTy, Lane, SimdOp};
use debug::{Meta, Sub};

/// Writes one line of IR into a `String` or a [`Body`], neither of which can fail.
macro_rules! ir {
    ($out:expr) => {{
        let _ = writeln!($out);
    }};
    ($out:expr, $($arg:tt)*) => {{
        let _ = writeln!($out, $($arg)*);
    }};
}

mod claims;
mod num;
mod program;
mod share;
mod simd;

use claims::{RangeAttr, load_range, tag_range};

pub fn emit(prog: &MirProgram, opts: EmitOpts<'_>) -> String {
    let mut e = emitter(prog, opts.sanitizer, opts.opt);
    e.meta = opts.locations.map(Meta::new);
    e.isa = opts.isa;
    e.target_features = (opts.target_features.iter())
        .map(|f| format!("{}{}", if f.on { '+' } else { '-' }, f.name))
        .collect();
    e.confine = opts.confine;
    e.sealed = opts.sealed;
    e.library = opts.library;
    e.claim_mode = opts.claims;
    e.vec_mem = (prog.fns.iter()).any(|f| e.extra_features(f) != 0);
    e.emit_program()
}

/// Every function's attributes. Probed a page at a time, a megabyte frame faults in a stack's
/// guard, never past it. `clang -fsanitize=thread` instruments only `.ll` functions carrying the
/// attribute, and `-Os` and `-Oz` shrink only those carrying `optsize` and `minsize`, which
/// clang's C front end writes and its pipeline does not: without them `-Os` compiles `.ll` to
/// `-O2`'s bytes.
fn fn_attrs(sanitizer: Option<Sanitizer>, opt: OptLevel) -> &'static str {
    macro_rules! attrs {
        ($($more:literal)?) => {
            concat!("nounwind \"probe-stack\"=\"inline-asm\"", $($more)?)
        };
    }
    use OptLevel::{O0, O1, O2, O3, Os, Oz};
    match (sanitizer, opt) {
        (None, O0 | O1 | O2 | O3) => attrs!(),
        (None, Os) => attrs!(" optsize"),
        (None, Oz) => attrs!(" minsize optsize"),
        (Some(Sanitizer::Thread), O0 | O1 | O2 | O3) => attrs!(" sanitize_thread"),
        (Some(Sanitizer::Thread), Os) => attrs!(" optsize sanitize_thread"),
        (Some(Sanitizer::Thread), Oz) => attrs!(" minsize optsize sanitize_thread"),
    }
}

/// The emitter of `prog`, for generic IR.
fn emitter(prog: &MirProgram, sanitizer: Option<Sanitizer>, opt: OptLevel) -> Emitter<'_> {
    Emitter {
        prog,
        layouts: &prog.layouts,
        fn_attrs: fn_attrs(sanitizer, opt),
        fn_index: (prog.fns.iter().enumerate())
            .map(|(i, f)| (f.name.as_str(), i))
            .collect(),
        foreign: (prog.foreign.iter())
            .map(|f| (f.name.as_str(), f))
            .collect(),
        strings: FxMap::default(),
        string_list: Vec::new(),
        bytes: FxMap::default(),
        byte_list: Vec::new(),
        data: HashMap::new(),
        data_list: Vec::new(),
        intrinsics: BTreeSet::new(),
        runtime: BTreeSet::new(),
        helpers: BTreeSet::new(),
        has_branch_weights: false,
        has_unpredictable: false,
        meta: None,
        isa: Isa::default(),
        fn_isa: Isa::default(),
        confine: false,
        sealed: false,
        library: None,
        cpu_word: false,
        vec_mem: false,
        target_features: Vec::new(),
        args: String::new(),
        arg_vals: Vec::new(),
        claim_mode: ClaimMode::Stated,
        claim_sites: Vec::new(),
        strong_relaxed: strong_relaxed(prog, sanitizer),
    }
}

/// The least alignment of a local's `alloca`, whatever its type.
const ALLOCA_MIN_ALIGN: usize = 8;

/// The alignment of a `Bytes[n]` (`[u8; N]`) local's storage, its `alloca`, `byval` copy or
/// frame field (`mir::BYTES_ALIGN`): storage an allocator carves from it (`bytes_storage`) is
/// aligned as the interpreter's address model counts it, from a base at an odd multiple of 16
/// (`interp/storage.rs` `bytes_base`, decision 3871; research/alloc-storage.md §2.3).
const BYTES_ALIGN: usize = crate::native::mir::BYTES_ALIGN;

/// The thread-locals naming the frame the last suspension started at and its direct step
/// (`mir::Direct`), which every suspension that does not only pass one on writes and a drive
/// reads (`IrFn::Inner`, `IrFn::InnerStep`) once its body suspended.
const INNER_FRAME: &str = "weir.inner.frame";
const INNER_STEP: &str = "weir.inner.step";

/// The alignment `offset` bytes past an address aligned to every power of two keeps: all of it
/// at 0. Callers bound it by the base's own alignment.
fn offset_align(offset: usize) -> usize {
    1 << offset.trailing_zeros().min(usize::BITS - 1)
}

/// Ends a struct type's member list with a zero-length member aligned to `align` when that is
/// more than the members' own `natural` alignment: LLVM then aligns the type to `align` and
/// rounds its size to it (`layout::raise_align`), so an outer type's offsets agree. `<N x i8>` is
/// aligned to `N` under the x86-64 and AArch64 data layouts (no vector spec: natural alignment)
/// up to 4096 (`layouts_and_field_alignments_are_llvms`).
fn push_align_member(out: &mut String, natural: usize, align: usize) {
    if align > natural {
        let _ = write!(out, ", [0 x <{align} x i8>]");
    }
}

/// An enum's members (`layout::enum_layout`): its stored tag, then the payload area, the `n`
/// bytes from the tag padded to the payload's alignment `pa`, its first member at the payload
/// offset (`past_tag`). From 8 up it is units of `pa` bytes, which LLVM aligns there; below 8, a
/// zero-length member of `pa`'s alignment, then the bytes packed as words and a sub-word tail,
/// so a whole value moves in no more pieces than words would take.
fn push_enum_members(out: &mut String, tag: Tag, pa: usize, n: usize) {
    if let Tag::Stored(s) = tag {
        let _ = write!(out, "{}, ", llvm_int_ty(s.int.int_ty()));
    }
    match pa {
        8 => {
            let _ = write!(out, "[{} x i64]", n / 8);
        }
        16.. => {
            let _ = write!(out, "[{} x <{} x i64>]", n / pa, pa / 8);
        }
        _ => {
            let _ = write!(out, "[0 x <{pa} x i8>], <{{ [{} x i64]", n / 8);
            for w in [4, 2, 1] {
                if n & w != 0 {
                    let _ = write!(out, ", i{}", 8 * w);
                }
            }
            out.push_str(" }>");
        }
    }
}

/// The position of an enum's first member past its tag among `push_enum_members`'s, which sits
/// at the payload offset: the payload's units, or the alignment member before packed bytes.
fn past_tag(tag: Tag) -> usize {
    usize::from(matches!(tag, Tag::Stored(_)))
}

/// An `Option` of a pointer as its enum layout holds it (`Emitter::nullable_layout`): its
/// stored tag, none for a null niche (`layout::Tag::Null`), whose pointer is the whole value,
/// and the member whose first word, the payload's, holds the pointer.
struct Nullable {
    tag: Option<NullableTag>,
    member: usize,
}

/// A stored tag's IR type and its `None` and `Some` values.
#[derive(Clone, Copy)]
struct NullableTag {
    ty: &'static str,
    none: i64,
    some: i64,
}

/// Whether a `Relaxed` access is emitted at its acquire or release form. ThreadSanitizer does
/// not model `fence`, so it reports a race wherever a fence and a relaxed access synchronise; a
/// `--tsan` build of a program with a thread fence emits relaxed accesses at the ordering that
/// gives the fence's edge at the access itself (a load acquires, a store releases), a stronger
/// program TSan can check.
fn strong_relaxed(prog: &MirProgram, sanitizer: Option<Sanitizer>) -> bool {
    let mut stmts = prog
        .fns
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.stmts);
    let thread_fence = |s: &Stmt| {
        matches!(
            s,
            Stmt::Fence {
                single_thread: false,
                ..
            }
        )
    };
    sanitizer == Some(Sanitizer::Thread) && stmts.any(thread_fence)
}

/// LLVM's spelling of an atomic ordering.
fn llvm_ord(ord: AtomicOrd) -> &'static str {
    match ord {
        AtomicOrd::Relaxed => "monotonic",
        AtomicOrd::Acquire => "acquire",
        AtomicOrd::Release => "release",
        AtomicOrd::AcqRel => "acq_rel",
        AtomicOrd::SeqCst => "seq_cst",
    }
}

/// The alignment of an atomic access of `ty`: its width.
fn atomic_align(ty: &MirTy) -> u32 {
    match ty {
        MirTy::Bool => 1,
        MirTy::Fixed(it) => (it.bits() / 8).max(1),
        _ => 8,
    }
}

fn llvm_int_ty(it: IntTy) -> &'static str {
    match it {
        IntTy::I8 | IntTy::U8 => "i8",
        IntTy::I16 | IntTy::U16 => "i16",
        IntTy::I32 | IntTy::U32 => "i32",
        IntTy::I64 | IntTy::U64 | IntTy::Isize | IntTy::Usize => "i64",
    }
}

fn llvm_float_ty(ft: FloatTy) -> &'static str {
    match ft {
        FloatTy::F32 => "float",
        FloatTy::F64 => "double",
    }
}

/// `n`'s IR type: an integer's or a float's.
fn llvm_num_ty(n: NumTy) -> &'static str {
    match n {
        NumTy::Int(it) => llvm_int_ty(it),
        NumTy::Float(ft) => llvm_float_ty(ft),
        NumTy::Char => "i32",
    }
}

/// A lane's IR type.
fn llvm_lane_ty(lane: Lane) -> &'static str {
    match lane {
        Lane::Int(it) => llvm_int_ty(it),
        Lane::Float(ft) => llvm_float_ty(ft),
    }
}

/// The integer IR type of a mask lane in memory: as wide as the lane it masks.
fn llvm_mask_lane(lane: Lane) -> &'static str {
    match lane.bytes() {
        1 => "i8",
        2 => "i16",
        4 => "i32",
        _ => "i64",
    }
}

/// A scalar IR type `t`, or with `n > 0` lanes of it the vector `<n x t>`: the type a scalar
/// instruction is written at, and the same instruction lane by lane.
#[derive(Clone, Copy)]
struct Shaped {
    n: u32,
    t: &'static str,
}

impl Shaped {
    /// This shape with lanes of `t`.
    fn of(self, t: &'static str) -> Shaped {
        Shaped { n: self.n, t }
    }

    /// Constant `v` (spelled as a `t`) in every lane.
    fn k(self, v: impl Display) -> String {
        match self.n {
            0 => v.to_string(),
            _ => format!("splat ({} {v})", self.t),
        }
    }
}

impl Display for Shaped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.n {
            0 => f.write_str(self.t),
            n => write!(f, "<{n} x {}>", self.t),
        }
    }
}

/// An intrinsic's overload prefix for `n` lanes: `v<n>`, nothing for a scalar.
struct Lanes(u32);

impl Display for Lanes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            0 => Ok(()),
            n => write!(f, "v{n}"),
        }
    }
}

/// The IR spells a float constant of either type as the bits of its value as a `double`;
/// an `f32` NaN's payload is shifted into place by hand, so a signalling one stays signalling.
fn llvm_float_bits(ft: FloatTy, bits: u64) -> u64 {
    let FloatTy::F32 = ft else { return bits };
    let b = bits as u32;
    match f32::from_bits(b) {
        x if x.is_nan() => {
            (u64::from(b >> 31) << 63) | (0x7ff << 52) | (u64::from(b & 0x7f_ffff) << 29)
        }
        x => f64::from(x).to_bits(),
    }
}

fn overflow_name(op: OverflowOp) -> &'static str {
    match op {
        OverflowOp::Add => "add",
        OverflowOp::Sub => "sub",
        OverflowOp::Mul => "mul",
    }
}

/// `ty` as the IR spells it, a layout by its row's name.
#[derive(Clone, Copy)]
struct IrTy<'a>(MirTy, &'a Layouts);

impl Display for IrTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            MirTy::Unit | MirTy::Bool => f.write_str("i8"),
            MirTy::Int => f.write_str("i64"),
            MirTy::Fixed(it) => f.write_str(llvm_int_ty(it)),
            MirTy::Float(ft) => f.write_str(llvm_float_ty(ft)),
            MirTy::Simd(n, lane) => write!(f, "<{n} x {}>", llvm_lane_ty(lane)),
            MirTy::Mask(n, lane) => write!(f, "<{n} x {}>", llvm_mask_lane(lane)),
            MirTy::Str | MirTy::Ptr => f.write_str("ptr"),
            MirTy::Arena => f.write_str("%WeirArena"),
            MirTy::Pool => f.write_str("%WeirPool"),
            MirTy::Struct(id) => Ident(&self.1[id].name).fmt(f),
            MirTy::Bytes(n) => write!(f, "[{n} x i8]"),
        }
    }
}

/// A struct or enum layout's name as an IR type name: `%s.`, then the name with every byte that
/// is not alphanumeric, `_` or `.` spelled `_XX`.
struct Ident<'n>(&'n str);

impl Display for Ident<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("%s.")?;
        let mut rest = self.0;
        while let Some(i) = rest
            .bytes()
            .position(|b| !(b.is_ascii_alphanumeric() || b == b'_' || b == b'.'))
        {
            f.write_str(&rest[..i])?;
            write!(f, "_{:02x}", rest.as_bytes()[i])?;
            rest = &rest[i + 1..];
        }
        f.write_str(rest)
    }
}

/// The LLVM type of a function's result of shape `shape` (`FnShape`): `{ [i64 code,] ptr
/// unw[, value] }` when it may abort, else the value. A result in memory (`Pass::Mem`) has no
/// slot (`value` is `None`): the caller passes its destination as `%out` and the callee writes
/// it there, and a plain one is then `{}`.
#[derive(Clone, Copy)]
struct RetTy<'a> {
    value: Option<IrTy<'a>>,
    shape: FnShape,
}

impl Display for RetTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.shape {
            FnShape::Plain => {
                return match self.value {
                    Some(t) => t.fmt(f),
                    None => f.write_str("{}"),
                };
            }
            FnShape::Fallible => "{ ptr",
            FnShape::WithBody => "{ i64, ptr",
        })?;
        if let Some(t) = self.value {
            write!(f, ", {t}")?;
        }
        f.write_str(" }")
    }
}

/// A step function's result: its suspended flag before the plain result.
struct Stepped<T>(T);

impl<T: Display> Display for Stepped<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{ i8, {} }}", self.0)
    }
}

/// An SSA temporary of the function being emitted.
#[derive(Clone, Copy, Debug)]
struct Tmp(u32);

impl Display for Tmp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_numbered(f, "%t.", self.0)
    }
}

/// Writes `prefix` and `n` in decimal as one piece, as `write!(f, "{prefix}{n}")` writes them:
/// a temporary, a slot or a label is most of an instruction's operands, and one write is a
/// fraction of the formatting machinery's.
fn write_numbered(f: &mut impl fmt::Write, prefix: &str, n: u32) -> fmt::Result {
    // Up to 10 digits of a `u32` after a prefix of up to 22 bytes.
    let mut buf = [0u8; 32];
    let mut at = buf.len();
    let mut n = n;
    loop {
        at -= 1;
        buf[at] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    at -= prefix.len();
    buf[at..at + prefix.len()].copy_from_slice(prefix.as_bytes());
    f.write_str(std::str::from_utf8(&buf[at..]).expect("a prefix and ASCII digits"))
}

/// A block label numbered from the function's temporaries, unique within it.
struct Label(&'static str, u32);

impl Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)?;
        write_numbered(f, ".", self.1)
    }
}

/// An operand as the IR spells it.
#[derive(Clone, Debug)]
enum Val<'a> {
    Tmp(Tmp),
    /// A local's stack or frame slot.
    Loc(u32),
    Int(i128),
    /// A float constant by the bits of its value as a `double` (`llvm_float_bits`).
    Float(u64),
    /// A constant spelled literally (`null`, `undef`, `zeroinitializer`, `%out`).
    Lit(&'static str),
    /// The address of function `@name`.
    Fn(&'a str),
    /// The bytes of string global `@.str.id`, `len` bytes with its NUL.
    Str {
        id: usize,
        len: usize,
    },
    /// The address of byte global `@.bytes.id`.
    Bytes(usize),
    /// The address of `@.data.id`.
    Data(usize),
}

impl Display for Val<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Val::Tmp(t) => t.fmt(f),
            Val::Loc(l) => write_numbered(f, "%loc.", *l),
            Val::Int(n) => n.fmt(f),
            Val::Float(bits) => write!(f, "0x{bits:016X}"),
            Val::Lit(t) => f.write_str(t),
            Val::Fn(name) => write!(f, "@{name}"),
            Val::Str { id, len } => write!(
                f,
                "getelementptr inbounds ({{ i64, [{len} x i8] }}, ptr @.str.{id}, i64 0, i32 1, i64 0)"
            ),
            Val::Bytes(id) => write!(f, "@.bytes.{id}"),
            Val::Data(id) => write!(f, "@.data.{id}"),
        }
    }
}

impl From<Tmp> for Val<'_> {
    fn from(t: Tmp) -> Self {
        Val::Tmp(t)
    }
}

/// A place's address, and the alignment of an access of the place's type through it.
struct Addr<'a> {
    ptr: Val<'a>,
    align: usize,
}

impl Display for Addr<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.ptr.fmt(f)
    }
}

/// An LLVM intrinsic a statement calls, declared once per module.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Intrinsic {
    /// `llvm.assume`: a relation the checker proved, for the optimiser (`claims.rs`).
    Assume,
    /// `llvm.ptrmask.p0.i64`: a pointer with address bits cleared, its provenance kept.
    PtrMask,
    MemMove,
    MemSet,
    MemCpy,
    /// `llvm.prefetch.p0`: a cache hint for an address (`prefetch`).
    Prefetch,
    /// `llvm.{s,u}{add,sub}.sat`, at `n` lanes of `ty` (a scalar when `n` is 0).
    Sat {
        sign: char,
        op: &'static str,
        ty: &'static str,
        n: u32,
    },
    /// `llvm.{s,u}{add,sub,mul}.with.overflow`, at `n` lanes of `ty`.
    Overflow {
        sign: char,
        op: &'static str,
        ty: &'static str,
        n: u32,
    },
    /// `llvm.<name>` at `n` lanes of `.f32` or `.f64`, of `arity` operands of that type.
    Float {
        name: &'static str,
        ty: FloatTy,
        arity: u8,
        n: u32,
    },
    /// `llvm.fpto{s,u}i.sat` at `n` lanes: truncation toward zero, clamped, NaN to 0.
    FpToIntSat {
        sign: char,
        int: &'static str,
        ty: FloatTy,
        n: u32,
    },
    /// `llvm.vector.reduce.<op>` of `n` lanes of integer type `ty`.
    Reduce {
        op: &'static str,
        ty: &'static str,
        n: u32,
    },
    /// `llvm.{ctpop,ctlz,cttz,bswap,fshl,fshr}` at `n` lanes of integer type `ty`.
    Bits {
        name: &'static str,
        ty: &'static str,
        n: u32,
    },
    /// x86's byte shuffle within each 16 bytes on `n` = 16 (SSSE3), 32 (AVX2) or 64
    /// (AVX-512BW) bytes: `pshufb`, the table first and the indices second.
    Pshufb {
        n: u32,
    },
    /// x86's multiply-add of adjacent lane pairs on `bytes` = 16, 32 or 64 bytes of operand:
    /// `pmaddubsw` (`sat`: unsigned bytes, first, by signed ones into saturated `i16` sums; SSSE3,
    /// AVX2, AVX-512BW) or `pmaddwd` (`i16` lanes into wrapped `i32` sums; SSE2, AVX2,
    /// AVX-512BW).
    Pmadd {
        sat: bool,
        bytes: u32,
    },
    /// AArch64's `tbl` of one 16-byte table: the table first and the indices second.
    Tbl1,
    /// `llvm.is.constant` of `n` byte lanes: whether the optimiser has made them a constant,
    /// answered `false` where it has not by code generation.
    IsConstant {
        n: u32,
    },
}

impl Display for Intrinsic {
    /// The intrinsic's name.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Intrinsic::Assume => f.write_str("llvm.assume"),
            Intrinsic::PtrMask => f.write_str("llvm.ptrmask.p0.i64"),
            Intrinsic::MemMove => f.write_str("llvm.memmove.p0.p0.i64"),
            Intrinsic::MemSet => f.write_str("llvm.memset.p0.i64"),
            Intrinsic::MemCpy => f.write_str("llvm.memcpy.p0.p0.i64"),
            Intrinsic::Prefetch => f.write_str("llvm.prefetch.p0"),
            Intrinsic::Sat { sign, op, ty, n } => write!(f, "llvm.{sign}{op}.sat.{}{ty}", Lanes(n)),
            Intrinsic::Overflow { sign, op, ty, n } => {
                write!(f, "llvm.{sign}{op}.with.overflow.{}{ty}", Lanes(n))
            }
            Intrinsic::Float { name, ty, n, .. } => write!(f, "llvm.{name}.{}{ty}", Lanes(n)),
            Intrinsic::FpToIntSat { sign, int, ty, n } => {
                let v = Lanes(n);
                write!(f, "llvm.fpto{sign}i.sat.{v}{int}.{v}{ty}")
            }
            Intrinsic::Reduce { op, ty, n } => write!(f, "llvm.vector.reduce.{op}.v{n}{ty}"),
            Intrinsic::Bits { name, ty, n } => write!(f, "llvm.{name}.{}{ty}", Lanes(n)),
            Intrinsic::Pshufb { n: 16 } => f.write_str("llvm.x86.ssse3.pshuf.b.128"),
            Intrinsic::Pshufb { n: 32 } => f.write_str("llvm.x86.avx2.pshuf.b"),
            Intrinsic::Pshufb { .. } => f.write_str("llvm.x86.avx512.pshuf.b.512"),
            Intrinsic::Pmadd { sat: true, bytes } => match bytes {
                16 => f.write_str("llvm.x86.ssse3.pmadd.ub.sw.128"),
                32 => f.write_str("llvm.x86.avx2.pmadd.ub.sw"),
                _ => f.write_str("llvm.x86.avx512.pmaddubs.w.512"),
            },
            Intrinsic::Pmadd { sat: false, bytes } => match bytes {
                16 => f.write_str("llvm.x86.sse2.pmadd.wd"),
                32 => f.write_str("llvm.x86.avx2.pmadd.wd"),
                _ => f.write_str("llvm.x86.avx512.pmaddw.d.512"),
            },
            Intrinsic::Tbl1 => f.write_str("llvm.aarch64.neon.tbl1.v16i8"),
            Intrinsic::IsConstant { n } => write!(f, "llvm.is.constant.v{n}i8"),
        }
    }
}

impl Intrinsic {
    fn decl(self) -> String {
        match self {
            Intrinsic::Assume => format!("declare void @{self}(i1 noundef)"),
            Intrinsic::MemMove | Intrinsic::MemCpy => {
                format!("declare void @{self}(ptr, ptr, i64, i1)")
            }
            Intrinsic::MemSet => format!("declare void @{self}(ptr, i8, i64, i1)"),
            Intrinsic::PtrMask => format!("declare ptr @{self}(ptr, i64)"),
            Intrinsic::Prefetch => format!("declare void @{self}(ptr, i32, i32, i32)"),
            Intrinsic::Sat { ty, n, .. } => {
                let t = Shaped { n, t: ty };
                format!("declare {t} @{self}({t}, {t})")
            }
            Intrinsic::Overflow { ty, n, .. } => {
                let t = Shaped { n, t: ty };
                format!("declare {{ {t}, {} }} @{self}({t}, {t})", t.of("i1"))
            }
            Intrinsic::Float { ty, arity, n, .. } => {
                let t = Shaped {
                    n,
                    t: llvm_float_ty(ty),
                }
                .to_string();
                let params = vec![t.as_str(); usize::from(arity)].join(", ");
                format!("declare {t} @{self}({params})")
            }
            Intrinsic::FpToIntSat { int, ty, n, .. } => {
                let t = Shaped { n, t: int };
                format!("declare {t} @{self}({})", t.of(llvm_float_ty(ty)))
            }
            Intrinsic::Reduce { ty, n, .. } => {
                format!("declare {ty} @{self}({})", Shaped { n, t: ty })
            }
            Intrinsic::Bits { name, ty, n } => {
                let t = Shaped { n, t: ty };
                let params = match name {
                    // The flag: whether a zero operand is poison; never here.
                    "ctlz" | "cttz" => format!("{t}, i1"),
                    "fshl" | "fshr" => format!("{t}, {t}, {t}"),
                    "clmul" => format!("{t}, {t}"),
                    _ => t.to_string(),
                };
                format!("declare {t} @{self}({params})")
            }
            Intrinsic::Pshufb { n } => {
                let t = Shaped { n, t: "i8" };
                format!("declare {t} @{self}({t}, {t})")
            }
            Intrinsic::Pmadd { sat, bytes } => {
                let (t, r) = if sat {
                    (
                        Shaped { n: bytes, t: "i8" },
                        Shaped {
                            n: bytes / 2,
                            t: "i16",
                        },
                    )
                } else {
                    (
                        Shaped {
                            n: bytes / 2,
                            t: "i16",
                        },
                        Shaped {
                            n: bytes / 4,
                            t: "i32",
                        },
                    )
                };
                format!("declare {r} @{self}({t}, {t})")
            }
            Intrinsic::Tbl1 => format!("declare <16 x i8> @{self}(<16 x i8>, <16 x i8>)"),
            Intrinsic::IsConstant { n } => format!("declare i1 @{self}(<{n} x i8>)"),
        }
    }
}

/// IR text as it is written. With debug locations, each instruction line ends in the current
/// one (`loc`).
struct Located {
    out: String,
    loc: Option<u32>,
    /// Where the line being written starts in `out`.
    line_start: usize,
}

impl Located {
    fn new(out: String) -> Located {
        Located {
            out,
            loc: None,
            line_start: 0,
        }
    }

    /// Attaches location `loc` to the instructions written from here, at a line's start.
    fn locate(&mut self, loc: u32) {
        debug_assert!(self.out.is_empty() || self.out.ends_with('\n'));
        self.loc = Some(loc);
        self.line_start = self.out.len();
    }
}

impl fmt::Write for Located {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let Some(loc) = self.loc else {
            self.out.push_str(s);
            return Ok(());
        };
        let mut rest = s;
        while let Some(i) = rest.find('\n') {
            self.out.push_str(&rest[..i]);
            // Instructions are indented; labels and the closing brace are not.
            if self.out[self.line_start..].starts_with("  ") {
                let _ = write!(self.out, ", !dbg !{loc}");
            }
            self.out.push('\n');
            self.line_start = self.out.len();
            rest = &rest[i + 1..];
        }
        self.out.push_str(rest);
        Ok(())
    }
}

/// One function's IR as it is written: the text, and the function's next SSA temporary.
struct Body<'a> {
    f: &'a MirFn,
    text: Located,
    next: u32,
    sub: Option<Sub>,
    /// A step function's state per resume block (`StepInfo::resumes`).
    states: FxMap<BlockId, usize>,
    /// Per local, whether it is a parameter in memory, stored in its `byval` copy; all `false`
    /// in a step function, whose parameters are frame fields.
    byval: Vec<bool>,
    /// Per local, the local whose slot holds it: itself, or for a block's temporary the first
    /// temporary of its type at its position among its block's (`share_slots`).
    slot: Vec<u32>,
}

impl Body<'_> {
    fn tmp(&mut self) -> Tmp {
        let t = Tmp(self.next);
        self.next += 1;
        t
    }

    fn label(&mut self, name: &'static str) -> Label {
        Label(name, self.tmp().0)
    }

    fn locate(&mut self, loc: u32) {
        self.text.locate(loc);
    }
}

impl fmt::Write for Body<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.text.write_str(s)
    }
}

/// Stores to `dst` the block an arena's `alloc` of no bytes aligned to `align` answers: the
/// address `layout::zero_block(align)`, with no bump, so an empty `Buf` takes none of the arena's
/// storage and needs no chunk (rt.c `weir_rt_arena_alloc`, the interpreter's `owner_alloc`).
fn emit_zero_block(b: &mut Body<'_>, align: usize, dst: &Addr<'_>) {
    let at = crate::layout::zero_block(align);
    ir!(
        b,
        "  store ptr inttoptr (i64 {at} to ptr), ptr {dst}, align {}",
        dst.align
    );
}

/// Bump-allocates `n` bytes (a multiple of 8, at least 8, or more than `PTRDIFF_MAX`) aligned to
/// `align` from the arena at `a_ptr`, storing the block's address to `dst`. Up to 8 the bump is
/// inline and unpadded (`cur` stays 8-aligned), at 16 inline and padded by address (every chunk is
/// at least 16-aligned); past 16 it is `RtFn::ArenaAllocAligned`, which may raise the arena's
/// chunk alignment (rt.c). A full arena is refilled through `RtFn::ArenaRefill`, which fails an
/// impossible size. The fit test is `n <= end - cur`, which cannot wrap as `cur + n` can; rt.c
/// sets `cur` and `end` null together, so a chunkless arena has no room and needs no null test.
fn emit_arena_bump(
    e: &mut Emitter<'_>,
    b: &mut Body<'_>,
    a_ptr: &Val<'_>,
    n: impl Display,
    align: usize,
    dst: &Addr<'_>,
) {
    if align > 16 {
        let r = b.tmp();
        e.call_rt(b, Some(r), RtFn::ArenaAllocAligned, &[a_ptr, &n, &align]);
        ir!(b, "  store ptr {r}, ptr {dst}, align {}", dst.align);
        return;
    }
    let cur_ptr = b.tmp();
    let end_ptr = b.tmp();
    let cur = b.tmp();
    let end = b.tmp();
    let next = b.tmp();
    let fits = b.tmp();
    let fast = b.label("bump.fast");
    let slow = b.label("bump.slow");
    let done = b.label("bump.done");
    ir!(
        b,
        "  {cur_ptr} = getelementptr inbounds %WeirArena, ptr {a_ptr}, i32 0, i32 0"
    );
    ir!(
        b,
        "  {end_ptr} = getelementptr inbounds %WeirArena, ptr {a_ptr}, i32 0, i32 1"
    );
    ir!(b, "  {cur} = load ptr, ptr {cur_ptr}, align 8");
    ir!(b, "  {end} = load ptr, ptr {end_ptr}, align 8");
    let cur_int = b.tmp();
    let end_int = b.tmp();
    let avail = b.tmp();
    ir!(b, "  {cur_int} = ptrtoint ptr {cur} to i64");
    ir!(b, "  {end_int} = ptrtoint ptr {end} to i64");
    let at = if align > 8 {
        // `cur` padded to 16 by address: the room past it is `end - at` when `at <= end`.
        let (bumped, at_int, pad, inside, room) = (b.tmp(), b.tmp(), b.tmp(), b.tmp(), b.tmp());
        let at = b.tmp();
        ir!(b, "  {bumped} = add i64 {cur_int}, {}", align - 1);
        ir!(b, "  {at_int} = and i64 {bumped}, -{align}");
        ir!(b, "  {pad} = sub i64 {at_int}, {cur_int}");
        ir!(b, "  {at} = getelementptr i8, ptr {cur}, i64 {pad}");
        ir!(b, "  {inside} = icmp ule i64 {at_int}, {end_int}");
        ir!(b, "  {avail} = sub i64 {end_int}, {at_int}");
        ir!(b, "  {room} = icmp ule i64 {n}, {avail}");
        ir!(b, "  {fits} = and i1 {inside}, {room}");
        at
    } else {
        ir!(b, "  {avail} = sub i64 {end_int}, {cur_int}");
        ir!(b, "  {fits} = icmp ule i64 {n}, {avail}");
        cur
    };
    ir!(b, "  br i1 {fits}, label %{fast}, label %{slow}");
    ir!(b, "{fast}:");
    ir!(b, "  {next} = getelementptr inbounds i8, ptr {at}, i64 {n}");
    ir!(b, "  store ptr {next}, ptr {cur_ptr}, align 8");
    ir!(b, "  store ptr {at}, ptr {dst}, align {}", dst.align);
    ir!(b, "  br label %{done}");
    ir!(b, "{slow}:");
    let refilled = b.tmp();
    if align > 8 {
        e.call_rt(
            b,
            Some(refilled),
            RtFn::ArenaRefillAligned,
            &[a_ptr, &n, &align],
        );
    } else {
        e.call_rt(b, Some(refilled), RtFn::ArenaRefill, &[a_ptr, &n]);
    }
    ir!(b, "  store ptr {refilled}, ptr {dst}, align {}", dst.align);
    ir!(b, "  br label %{done}");
    ir!(b, "{done}:");
}

/// Inserts a result into a return aggregate at `index`; one in memory (`None`) has no slot.
fn insert_result(
    b: &mut Body<'_>,
    rty: RetTy<'_>,
    agg: Tmp,
    vv: Option<Val<'_>>,
    index: usize,
) -> Tmp {
    let (Some(vv), Some(vt)) = (vv, rty.value) else {
        return agg;
    };
    let t = b.tmp();
    ir!(b, "  {t} = insertvalue {rty} {agg}, {vt} {vv}, {index}");
    t
}

fn zero_val(ty: MirTy) -> &'static str {
    match ty {
        MirTy::Unit | MirTy::Bool | MirTy::Int | MirTy::Fixed(_) => "0",
        MirTy::Float(_) => "0.0",
        MirTy::Str | MirTy::Ptr => "null",
        MirTy::Arena
        | MirTy::Pool
        | MirTy::Struct(_)
        | MirTy::Bytes(_)
        | MirTy::Simd(..)
        | MirTy::Mask(..) => "zeroinitializer",
    }
}

/// Writes `bytes` as the body of an LLVM `c"…"` string: printable ASCII as is, else `\XX`.
fn write_llvm_bytes(out: &mut String, bytes: &[u8]) {
    for &b in bytes {
        if (0x20..0x7f).contains(&b) && b != b'"' && b != b'\\' {
            out.push(b as char);
        } else {
            let _ = write!(out, "\\{b:02X}");
        }
    }
}

/// A call of `name`, returning `ret`, with the written argument list `args`; `dst` names the
/// result.
fn write_call(out: &mut impl fmt::Write, dst: Option<Tmp>, ret: RtTy, name: &str, args: &str) {
    match dst {
        Some(r) => ir!(out, "  {r} = call {ret} @{name}({args})"),
        None => ir!(out, "  call {ret} @{name}({args})"),
    }
}

/// Appends `, ` to a non-empty argument list.
fn arg_sep(args: &mut String) {
    if !args.is_empty() {
        args.push_str(", ");
    }
}

/// Per local of `f`, no step function, the local whose `alloca` holds it. A block's temporaries
/// (`visit::block_temps`) live inside their block alone, so the `k`-th temporary of a type in
/// one block shares a slot with the `k`-th of that type in every other: at `-O0`, where LLVM
/// colours no stack slots, a function's frame is then what its largest block needs, not the sum.
fn share_slots(f: &MirFn) -> Vec<u32> {
    let mut slot: Vec<u32> = (0..f.locals.len() as u32).collect();
    let mut by_block: Vec<Vec<u32>> = vec![Vec::new(); f.blocks.len()];
    for (l, t) in visit::block_temps(f).into_iter().enumerate() {
        if let Some(b) = t {
            by_block[b as usize].push(l as u32);
        }
    }
    let mut first: FxMap<(MirTy, usize), u32> = FxMap::default();
    let mut count: FxMap<MirTy, usize> = FxMap::default();
    for ls in by_block {
        count.clear();
        for l in ls {
            let ty = f.locals[l as usize];
            let k = count.entry(ty).or_insert(0);
            slot[l as usize] = *first.entry((ty, *k)).or_insert(l);
            *k += 1;
        }
    }
    slot
}

struct Emitter<'a> {
    prog: &'a MirProgram,
    fn_attrs: &'static str,
    fn_index: FxMap<&'a str, usize>,
    /// The linked externs (`MirProgram::foreign`) by what calls name them.
    foreign: HashMap<&'a str, &'a ForeignDecl>,
    layouts: &'a Layouts,
    /// Each `@.str.N` global's `N`, by contents, and the contents by `N`.
    strings: FxMap<&'a str, usize>,
    string_list: Vec<&'a str>,
    /// The same for the `@.bytes.N` globals (byte strings, `ConstData` of bytes alone).
    bytes: FxMap<&'a [u8], usize>,
    byte_list: Vec<&'a [u8]>,
    /// The `@.data.N` globals (every other `ConstData`) by contents, and each one's definition
    /// by `N`.
    data: HashMap<&'a ConstData, usize>,
    data_list: Vec<String>,
    intrinsics: BTreeSet<Intrinsic>,
    /// The runtime functions `RtCall`s name, declared once from their `rt.c` signatures.
    runtime: BTreeSet<RtFn>,
    /// The inline helpers `IrCall`s name, defined once.
    helpers: BTreeSet<IrFn>,
    has_branch_weights: bool,
    /// Whether a `select` carries `!unpredictable !2`.
    has_unpredictable: bool,
    /// `Relaxed` accesses take their acquire or release form (`strong_relaxed`).
    strong_relaxed: bool,
    /// The module's debug metadata, when the IR carries source locations.
    meta: Option<Meta<'a>>,
    /// What the target has: the features an instance's `"target-features"` adds to it and the
    /// `Cpu` queries that fold (systems.md §18.4).
    isa: Isa,
    /// What the function being emitted has that an instruction is chosen by: the target's
    /// [`Isa`] and the CPU features the function is compiled with (`Isa::with_cpu_features`).
    fn_isa: Isa,
    /// C `main` calls `weir_rt_confine` after `weir_rt_init` (`weir build --confine`).
    confine: bool,
    /// C `main` starts the runtime with `weir_rt_init_sealed` (`BuildOpts::sealed`).
    sealed: bool,
    library: Option<Library<'a>>,
    /// Some `Rvalue::CpuHas` reads `@weir_rt_cpu`, the word of features the runtime filled.
    cpu_word: bool,
    /// Some function is compiled with a feature the target lacks, so every vector argument and
    /// result crosses in memory (`abi_pass`).
    vec_mem: bool,
    /// The build's `--target-feature`s (`+avx2`, `-fma`), which a `"target-features"`
    /// attribute restates (`attrs_of`).
    target_features: Vec<String>,
    /// A call's argument list as it is written; empty between calls.
    args: String,
    /// A direct call's arguments as passed, by parameter, for the callee's result claims
    /// (`emit_result_claims`); empty between calls.
    arg_vals: Vec<Val<'a>>,
    /// What the IR does with the checker's claims (`claims.rs`).
    claim_mode: ClaimMode,
    /// The site of each claim tested under `ClaimMode::Checked`, its `@.claim.N` global.
    claim_sites: Vec<String>,
}

impl<'a> Emitter<'a> {
    /// `ord` as emitted: `strong` (the access's acquire or release form) for a `Relaxed` one
    /// when `strong_relaxed`.
    fn ord(&self, ord: AtomicOrd, strong: AtomicOrd) -> AtomicOrd {
        if self.strong_relaxed && ord == AtomicOrd::Relaxed {
            strong
        } else {
            ord
        }
    }

    fn ir(&self, ty: MirTy) -> IrTy<'a> {
        IrTy(ty, self.layouts)
    }

    fn pass(&self, ty: MirTy) -> Pass {
        self.layouts.pass(ty)
    }

    /// The CPU features `f` is compiled with beyond the build's target (`MirFn::features`).
    fn extra_features(&self, f: &MirFn) -> u8 {
        // Even unreachable x86 dispatch arms must select legal instructions at -O0 on arm64.
        if self.isa.neon || cfg!(target_arch = "aarch64") {
            return 0;
        }
        f.features & !self.isa.cpu_features()
    }

    /// `f`'s function attributes: the module's, and `"target-features"` naming each feature it
    /// is compiled with beyond the target, after the build's own `--target-feature`s, which the
    /// attribute replaces for the function (LLVM reads a function's attribute instead of the
    /// target's feature string). A feature is its x86-64 level's whole set, what the runtime
    /// tests before it answers yes (rt.c `cpu_detect`), so an instance given the tokens of a
    /// level is compiled as `--target-cpu` at that level compiles it.
    fn attrs_of(&self, f: &MirFn) -> std::borrow::Cow<'static, str> {
        let extra = self.extra_features(f);
        if extra == 0 {
            return self.fn_attrs.into();
        }
        let mut list: Vec<&str> = self.target_features.iter().map(String::as_str).collect();
        for c in CpuFeature::ALL.into_iter().filter(|c| extra & c.bit() != 0) {
            list.push(match c {
                CpuFeature::Sse42 => "+sse4.2,+popcnt",
                CpuFeature::Avx2 => "+avx2,+fma,+f16c,+movbe",
                CpuFeature::Bmi2 => "+bmi,+bmi2,+lzcnt",
                CpuFeature::Avx512 => "+avx512f,+avx512cd,+avx512bw,+avx512dq,+avx512vl",
            });
        }
        format!(
            "{} \"target-features\"=\"{}\"",
            self.fn_attrs,
            list.join(",")
        )
        .into()
    }

    /// How a value of type `ty` crosses a call of a Weir function. LLVM passes a vector in the
    /// registers the callee's own features choose (`<4 x i64>` in one `ymm` with AVX, two
    /// `xmm` without), so a call between instances compiled with different features would
    /// disagree on where it is (rust-lang/rust#116558): where the program has such an instance,
    /// every value holding a vector crosses in memory, whichever instance calls which. So does a
    /// value aligned `PAGE_ALIGN`: a result the registers cannot hold gets a stack slot of
    /// LLVM's own in the caller, aligned as its type.
    fn abi_pass(&self, ty: MirTy) -> Pass {
        if self.vec_mem && self.layouts.holds_vector(ty) || self.layouts.page_aligned(ty) {
            Pass::Mem
        } else {
            self.pass(ty)
        }
    }

    /// The type of a function's result of type `ty` and shape `shape` (`RetTy`).
    fn ret_ty(&self, ty: MirTy, shape: FnShape) -> RetTy<'a> {
        RetTy {
            value: (self.abi_pass(ty) != Pass::Mem).then(|| self.ir(ty)),
            shape,
        }
    }

    fn intern_str(&mut self, s: &'a str) -> Val<'a> {
        let id = *self.strings.entry(s).or_insert_with(|| {
            self.string_list.push(s);
            self.string_list.len() - 1
        });
        Val::Str {
            id,
            len: s.len() + 1,
        }
    }

    /// The `N` of the read-only global `@.bytes.N` holding `bytes`, one per distinct contents.
    fn intern_bytes(&mut self, bytes: &'a [u8]) -> usize {
        *self.bytes.entry(bytes).or_insert_with(|| {
            self.byte_list.push(bytes);
            self.byte_list.len() - 1
        })
    }

    /// The `N` of the read-only global `@.data.N` holding `d`, one per distinct contents: a
    /// packed struct of its bytes, each address word a `ptr` to the global it names, interned
    /// here so that it is defined with the others.
    fn intern_data(&mut self, d: &'a ConstData) -> usize {
        if let Some(&id) = self.data.get(d) {
            return id;
        }
        let (mut tys, mut vals) = (Vec::new(), Vec::new());
        let raw = |tys: &mut Vec<String>, vals: &mut Vec<String>, b: &[u8]| {
            if !b.is_empty() {
                let ty = format!("[{} x i8]", b.len());
                let mut v = format!("{ty} c\"");
                write_llvm_bytes(&mut v, b);
                v.push('"');
                tys.push(ty);
                vals.push(v);
            }
        };
        let mut at = 0;
        for (off, r) in &d.relocs {
            raw(&mut tys, &mut vals, &d.bytes[at..*off]);
            let target = match r {
                Reloc::Str(s) => self.intern_str(s).to_string(),
                Reloc::Bytes(b) => format!("@.bytes.{}", self.intern_bytes(b)),
            };
            tys.push("ptr".to_string());
            vals.push(format!("ptr {target}"));
            at = off + 8;
        }
        raw(&mut tys, &mut vals, &d.bytes[at..]);
        let id = self.data_list.len();
        self.data_list.push(format!(
            "@.data.{id} = private unnamed_addr constant <{{ {} }}> <{{ {} }}>, align {}",
            tys.join(", "),
            vals.join(", "),
            d.align
        ));
        self.data.insert(d, id);
        id
    }

    /// The address of the one read-only global that holds `d`, whether a use copies it
    /// (`Rvalue::ConstData`) or borrows it (`Operand::Static`): `@.bytes.N` for bytes alone,
    /// aligned to 1, else `@.data.N`, which keeps the value's alignment.
    fn const_global(&mut self, d: &'a ConstData) -> Val<'a> {
        match d.relocs.is_empty() && d.align <= 1 {
            true => Val::Bytes(self.intern_bytes(&d.bytes)),
            false => Val::Data(self.intern_data(d)),
        }
    }

    fn emit_fn(&mut self, b: &mut Body<'a>) {
        let f = b.f;
        self.fn_isa = self.isa.with_cpu_features(self.extra_features(f));
        if f.step.is_none() {
            for p in &f.params {
                let i = p.local.0 as usize;
                let t = f.locals[i];
                b.byval[i] = self.abi_pass(t) == Pass::Mem && !self.layouts.page_aligned(t);
            }
        }
        let ret = self.ret_ty(f.ret, f.shape);
        let inline_ret = ret.value.is_none();
        if f.step.is_some() {
            let _ = write!(b, "define internal {} @{}(", Stepped(ret), f.name);
        } else {
            let rr = self.result_range(f);
            let export = f.roles.has(FnRoles::EXPORT);
            let ext = match program::c_ext(f.ret) {
                _ if f.roles.has(FnRoles::PAR_BRANCH) => " signext",
                Some("signext") if export => " signext",
                Some(_) if export => " zeroext",
                _ => "",
            };
            let linkage = if export { "" } else { " internal" };
            let _ = write!(b, "define{linkage}{ext}{rr} {ret} @{}(", f.name);
        }
        // The hidden out-pointer a result in memory is written through comes first: a caller
        // passes its destination's address and the callee moves the result there.
        let mut sep = if inline_ret {
            let _ = b.write_str("ptr %out");
            ", "
        } else {
            ""
        };
        if f.step.is_some() {
            let _ = write!(b, "{sep}ptr %frame, i8 %cancel");
        } else {
            for (k, p) in f.params.iter().enumerate() {
                let i = p.local.0;
                let t = f.locals[i as usize];
                let ty = self.ir(t);
                let _ = b.write_str(sep);
                sep = ", ";
                let noalias = match p.alias {
                    Alias::May => "",
                    Alias::Unique => " noalias",
                    Alias::Frozen => " noalias readonly",
                };
                let range = self.param_range(f, k);
                match self.abi_pass(t) {
                    // Passed `byval` with its alignment, a bare `Bytes` 16 as its `alloca`
                    // (`byval_align`): the caller hands over the address of its moved-out place
                    // and LLVM makes the callee's copy, so no whole-value load or store appears.
                    Pass::Mem => {
                        let align = self.byval_align(t);
                        let _ = write!(b, "ptr byval({ty}) align {align} %arg.{i}");
                    }
                    // A view crosses as its two words, so its address can be `noalias`.
                    Pass::Pair => {
                        _ = write!(b, "ptr{noalias} %arg.{i}.ptr, i64{range} %arg.{i}.len")
                    }
                    Pass::Reg => _ = write!(b, "{ty}{range}{noalias} %arg.{i}"),
                }
            }
        }
        let inline = match f.inline {
            Inline::Hint => " inlinehint",
            Inline::Always => " alwaysinline",
            Inline::Never => " noinline",
            Inline::Cold => " cold noinline",
            Inline::Auto => "",
        };
        let entry_loc = self.meta.as_mut().map(|meta| {
            let first = (f.blocks.iter().flat_map(|bb| &bb.stmts)).find_map(|s| match s {
                Stmt::Loc(span) => Some(*span),
                _ => None,
            });
            let sub = meta.subprogram(&f.name, first);
            b.sub = Some(sub);
            meta.entry(sub)
        });
        match b.sub {
            Some(sub) => ir!(b, ") {}{inline} !dbg !{} {{", self.attrs_of(f), sub.id),
            None => ir!(b, ") {}{inline} {{", self.attrs_of(f)),
        }
        if let Some(loc) = entry_loc {
            b.locate(loc);
        }
        ir!(b, "entry:");
        match &f.step {
            None => {
                // A local no statement names (a merged block's temporary, a folded check's
                // unwind) gets no slot: at `-O0` each slot is frame the function keeps.
                let mut named = vec![false; f.locals.len()];
                for p in &f.params {
                    named[p.local.0 as usize] = true;
                }
                for bb in &f.blocks {
                    let mut note = |l: crate::native::mir::LocalId, _| named[l.0 as usize] = true;
                    for s in &bb.stmts {
                        visit::visit_stmt(s, &mut note);
                    }
                    visit::visit_term(&bb.term, &mut note);
                }
                b.slot = share_slots(f);
                for (i, l) in f.locals.iter().enumerate() {
                    if !named[i] || b.slot[i] != i as u32 {
                        continue;
                    }
                    if b.byval[i] {
                        // The `byval` copy of an inline parameter is the local's own storage.
                        ir!(
                            b,
                            "  %loc.{i} = getelementptr inbounds i8, ptr %arg.{i}, i64 0"
                        );
                    } else {
                        self.emit_alloca(&mut b.text, format_args!("%loc.{i}"), *l);
                    }
                }
                for p in &f.params {
                    let i = p.local.0;
                    let t = f.locals[i as usize];
                    let ty = self.ir(t);
                    match self.abi_pass(t) {
                        Pass::Mem if b.byval[i as usize] => continue,
                        Pass::Mem => {
                            let n = self.layouts.type_layout(t).0;
                            self.intrinsics.insert(Intrinsic::MemCpy);
                            ir!(
                                b,
                                "  call void @{}(ptr %loc.{i}, ptr %arg.{i}, i64 {n}, i1 false)",
                                Intrinsic::MemCpy
                            );
                            continue;
                        }
                        Pass::Pair => {
                            let a = format!("%arg.{i}");
                            let mut at = format!("{a}.ptr");
                            if f.roles.has(FnRoles::EXPORT) {
                                // C says "no elements" by a null pointer, which is no borrow.
                                ir!(b, "  {a}.no = icmp eq ptr {at}, null");
                                ir!(
                                    b,
                                    "  {a}.at = select i1 {a}.no, ptr inttoptr (i64 {PAGE_ALIGN} to ptr), ptr {at}"
                                );
                                at = format!("{a}.at");
                            }
                            ir!(b, "  {a}.half = insertvalue {ty} poison, ptr {at}, 0");
                            ir!(b, "  {a} = insertvalue {ty} {a}.half, i64 {a}.len, 1");
                        }
                        Pass::Reg => {}
                    }
                    let align = self.loc(b, i).align;
                    ir!(b, "  store {ty} %arg.{i}, ptr %loc.{i}, align {align}");
                }
                self.emit_entry_claims(b);
                ir!(b, "  br label %bb0");
            }
            Some(st) => {
                let fty = self.ir(MirTy::Struct(st.frame));
                for (i, l) in f.locals.iter().enumerate() {
                    match st.field_of[i] {
                        Some(k) => ir!(
                            b,
                            "  %loc.{i} = getelementptr inbounds {fty}, ptr %frame, i32 0, i32 {k}"
                        ),
                        None => self.emit_alloca(&mut b.text, format_args!("%loc.{i}"), *l),
                    }
                }
                let cancel = self.loc(b, st.cancel.0);
                // A linked start (`mir::STEP_START`) begins at `bb0` without the state, which
                // it did not store; the cancel flag is the argument's low bit.
                ir!(b, "  %cancel.bit = and i8 %cancel, 1");
                ir!(
                    b,
                    "  store i8 %cancel.bit, ptr {cancel}, align {}",
                    cancel.align
                );
                ir!(b, "  %start = icmp eq i8 %cancel, {STEP_START}");
                if let ([r], true) = (&st.resumes[..], st.stateless) {
                    b.states.insert(*r, 1);
                    ir!(b, "  br i1 %start, label %bb0, label %{r}");
                } else {
                    ir!(b, "  br i1 %start, label %bb0, label %dispatch");
                    ir!(b, "dispatch:");
                    ir!(
                        b,
                        "  %state = load i32, ptr %frame, align {}",
                        self.state_align(st.frame)
                    );
                    let _ = write!(
                        b,
                        "  switch i32 %state, label %bad_state [ i32 0, label %bb0"
                    );
                    for (k, r) in st.resumes.iter().enumerate() {
                        let _ = write!(b, " i32 {}, label %{r}", k + 1);
                        b.states.insert(*r, k + 1);
                    }
                    if st.direct.is_some() {
                        let _ = write!(b, " i32 {DONE}, label %done");
                    }
                    ir!(b, " ]");
                    ir!(b, "bad_state:");
                    ir!(b, "  unreachable");
                }
            }
        }
        for (bi, block) in f.blocks.iter().enumerate() {
            ir!(b, "bb{bi}:");
            if let Some(loc) = entry_loc {
                b.locate(loc);
            }
            for stmt in &block.stmts {
                self.emit_stmt(b, stmt);
            }
            self.emit_term(b, &block.term);
        }
        let direct = f
            .step
            .as_ref()
            .and_then(|st| Some((st.frame, st.direct.as_ref()?)));
        if let Some((frame, d)) = direct {
            ir!(b, "done:");
            if let Some(loc) = entry_loc {
                b.locate(loc);
            }
            let r = self.emit_kept_result(b, frame, d, ret);
            ir!(b, "  ret {} {r}", Stepped(ret));
        }
        ir!(b, "}}");
        if let Some((frame, d)) = direct {
            self.emit_direct_step(b, frame, d, ret);
        }
    }

    /// The types of the fields of a step function's inner result `ret` in its order (exit
    /// code, unwind, value: `Direct::result`).
    fn result_tys(&self, ret: RetTy<'a>) -> Vec<IrTy<'a>> {
        let mut tys = Vec::new();
        if ret.shape == FnShape::WithBody {
            tys.push(self.ir(MirTy::Int));
        }
        tys.push(self.ir(MirTy::Ptr));
        tys.push(ret.value.expect("a direct step's result is in registers"));
        tys
    }

    /// The result a direct step kept in the frame (`Direct::result`), as the step returns it.
    fn emit_kept_result(
        &mut self,
        b: &mut Body<'a>,
        frame: LayoutId,
        d: &Direct,
        ret: RetTy<'a>,
    ) -> Tmp {
        let fty = self.ir(MirTy::Struct(frame));
        let base = self.layouts[frame].align;
        let mut agg: Option<Tmp> = None;
        for (j, (&k, ty)) in d.result.iter().zip(self.result_tys(ret)).enumerate() {
            let (g, v, w) = (b.tmp(), b.tmp(), b.tmp());
            let ga = self.field_align(base, frame, k, self.layouts[frame].fields()[k]);
            ir!(
                b,
                "  {g} = getelementptr inbounds {fty}, ptr %frame, i32 0, i32 {k}"
            );
            ir!(b, "  {v} = load {ty}, ptr {g}, align {ga}");
            match agg {
                None => ir!(b, "  {w} = insertvalue {ret} undef, {ty} {v}, {j}"),
                Some(a) => ir!(b, "  {w} = insertvalue {ret} {a}, {ty} {v}, {j}"),
            }
            agg = Some(w);
        }
        let w = b.tmp();
        let a = agg.expect("a result has fields");
        ir!(
            b,
            "  {w} = insertvalue {} {{ i8 0, {ret} undef }}, {ret} {a}, 1",
            Stepped(ret)
        );
        w
    }

    /// `<f>.direct(frame, cancel) -> i8`: steps `f`'s frame; once it ends, keeps its result in
    /// the frame, marks it `DONE` and continues its parent through the parent's direct step, if
    /// it has one (`mir::Direct`). Answers whether the chain is still suspended. With debug
    /// locations it is an artificial subprogram at `f`'s line, so `f` inlined into it keeps its
    /// lines.
    fn emit_direct_step(&mut self, b: &mut Body<'a>, frame: LayoutId, d: &Direct, ret: RetTy<'a>) {
        let f = b.f;
        let sub = (self.meta.as_mut().zip(b.sub))
            .map(|(meta, of)| meta.wrapper(&format!("{}.direct", f.name), of, false));
        let fty = self.ir(MirTy::Struct(frame));
        let base = self.layouts[frame].align;
        let stepped = Stepped(ret);
        let attrs = self.attrs_of(f);
        match sub {
            Some(sub) => ir!(
                b,
                "define internal i8 @{}.direct(ptr %frame, i8 %cancel) {attrs} !dbg !{} {{",
                f.name,
                sub.id
            ),
            None => ir!(
                b,
                "define internal i8 @{}.direct(ptr %frame, i8 %cancel) {attrs} {{",
                f.name
            ),
        }
        if let Some((meta, sub)) = self.meta.as_mut().zip(sub) {
            b.locate(meta.entry(sub));
        }
        let ptr_align = |k: usize| self.field_align(base, frame, k, MirTy::Ptr);
        ir!(b, "entry:");
        ir!(
            b,
            "  %r = call {stepped} @{}(ptr %frame, i8 %cancel)",
            f.name
        );
        ir!(b, "  %s = extractvalue {stepped} %r, 0");
        ir!(b, "  %z = icmp ne i8 %s, 0");
        ir!(b, "  br i1 %z, label %held, label %ended");
        ir!(b, "held:");
        ir!(b, "  ret i8 1");
        ir!(b, "ended:");
        ir!(b, "  %v = extractvalue {stepped} %r, 1");
        for (j, (&k, ty)) in d.result.iter().zip(self.result_tys(ret)).enumerate() {
            let ga = self.field_align(base, frame, k, self.layouts[frame].fields()[k]);
            ir!(b, "  %e.{j} = extractvalue {ret} %v, {j}");
            ir!(
                b,
                "  %g.{j} = getelementptr inbounds {fty}, ptr %frame, i32 0, i32 {k}"
            );
            ir!(b, "  store {ty} %e.{j}, ptr %g.{j}, align {ga}");
        }
        ir!(
            b,
            "  store i32 {DONE}, ptr %frame, align {}",
            self.state_align(frame)
        );
        ir!(
            b,
            "  %pg = getelementptr inbounds {fty}, ptr %frame, i32 0, i32 {}",
            d.parent
        );
        ir!(b, "  %p = load ptr, ptr %pg, align {}", ptr_align(d.parent));
        ir!(b, "  %top = icmp eq ptr %p, null");
        ir!(b, "  br i1 %top, label %stop, label %up");
        ir!(b, "stop:");
        ir!(b, "  ret i8 0");
        ir!(b, "up:");
        ir!(
            b,
            "  %sg = getelementptr inbounds {fty}, ptr %frame, i32 0, i32 {}",
            d.parent_step
        );
        ir!(
            b,
            "  %ps = load ptr, ptr %sg, align {}",
            ptr_align(d.parent_step)
        );
        ir!(b, "  %t = musttail call i8 %ps(ptr %p, i8 %cancel)");
        ir!(b, "  ret i8 %t");
        ir!(b, "}}");
    }

    fn align_of(&self, ty: MirTy) -> usize {
        self.layouts.type_layout(ty).1
    }

    /// The alignment of field `idx` of struct `s`, at an address aligned `base`, as `fty`.
    fn field_align(&self, base: usize, s: LayoutId, idx: usize, fty: MirTy) -> usize {
        (base.min(offset_align(self.layouts[s].offsets()[idx]))).min(self.align_of(fty))
    }

    /// The alignment of a frame's state, its leading `i32`.
    fn state_align(&self, frame: LayoutId) -> usize {
        self.layouts[frame].align.min(4)
    }

    /// Stack storage `name` for a `ty`, aligned `alloca_align`: from `PAGE_ALIGN` a 16-aligned
    /// `alloca` with room to round its address up in.
    fn emit_alloca(&mut self, out: &mut Located, name: impl fmt::Display, ty: MirTy) {
        let align = self.alloca_align(ty);
        if align < PAGE_ALIGN {
            ir!(out, "  {name} = alloca {}, align {align}", self.ir(ty));
            return;
        }
        let (size, room) = (self.layouts.type_layout(ty).0, align - 16);
        self.intrinsics.insert(Intrinsic::PtrMask);
        ir!(
            out,
            "  {name}.low = alloca [{} x i8], align 16",
            size + room
        );
        ir!(
            out,
            "  {name}.up = getelementptr inbounds i8, ptr {name}.low, i64 {room}"
        );
        ir!(
            out,
            "  {name} = call align {align} ptr @{}(ptr {name}.up, i64 -{align})",
            Intrinsic::PtrMask
        );
    }

    /// A local's `alloca` alignment: its type's, at least `ALLOCA_MIN_ALIGN`; a `Bytes[n]`
    /// local's `BYTES_ALIGN`.
    fn alloca_align(&self, ty: MirTy) -> usize {
        match ty {
            MirTy::Bytes(_) => BYTES_ALIGN,
            _ => self.align_of(ty).max(ALLOCA_MIN_ALIGN),
        }
    }

    /// A `byval` parameter's alignment, which its callee's copy has and its caller's source
    /// must have (`bytes_args_in_locals` passes only whole locals): a `Bytes[n]`'s
    /// `BYTES_ALIGN`, as its `alloca`; a struct holding one, its own; from `PAGE_ALIGN` 16, the
    /// callee copying it into storage aligned by hand.
    fn byval_align(&self, ty: MirTy) -> usize {
        match ty {
            MirTy::Bytes(_) => BYTES_ALIGN,
            _ => match self.align_of(ty) {
                PAGE_ALIGN.. => 16,
                align => align,
            },
        }
    }

    /// The alignment of local `l`'s storage: its `alloca`, `byval` copy or frame field. A frame
    /// is aligned to its layout wherever it is (decision 3872: `HeapAllocFrame`, an arena frame's
    /// `ArenaAlloc`, a call area, a `par` block, a body frame's `alloca`).
    fn storage_align(&self, b: &Body<'a>, l: u32) -> usize {
        let (f, i) = (b.f, l as usize);
        match &f.step {
            Some(st) => match st.field_of[i] {
                Some(k) => {
                    let frame = &self.layouts[st.frame];
                    frame.align.min(offset_align(frame.offsets()[k]))
                }
                None => self.alloca_align(f.locals[i]),
            },
            None if b.byval[i] => self.byval_align(f.locals[i]),
            None => self.alloca_align(f.locals[i]),
        }
    }

    /// Local `l`'s address, accessed whole.
    fn loc(&self, b: &Body<'a>, l: u32) -> Addr<'a> {
        let align = (self.storage_align(b, l)).min(self.align_of(b.f.locals[l as usize]));
        Addr {
            ptr: Val::Loc(b.slot[l as usize]),
            align,
        }
    }

    /// `place`'s address. Its alignment is the least of its storage's, of the alignment each
    /// projection's byte offset keeps, and of the place type's own.
    fn emit_place_addr(&self, b: &mut Body<'a>, place: &Place) -> Addr<'a> {
        let mut cur_ptr = Val::Loc(b.slot[place.local.0 as usize]);
        let mut cur = b.f.locals[place.local.0 as usize];
        let mut align = self.storage_align(b, place.local.0);
        for elem in &place.proj {
            let MirTy::Struct(s) = cur else {
                let PlaceElem::Deref(pointee) = *elem else {
                    panic!("a projection of a `{cur:?}` place in `{}`", b.f.name)
                };
                let loaded = b.tmp();
                ir!(b, "  {loaded} = load ptr, ptr {cur_ptr}, align {align}");
                cur_ptr = loaded.into();
                // Every pointer names storage aligned to its pointee's type (decision 3873:
                // allocations, locals, frames, fields, enum payloads).
                align = self.align_of(pointee);
                cur = pointee;
                continue;
            };
            match *elem {
                PlaceElem::Deref(_) => panic!("a dereference of a struct place"),
                PlaceElem::Field(idx, fty) => {
                    let (gep, sty) = (b.tmp(), self.ir(cur));
                    ir!(
                        b,
                        "  {gep} = getelementptr inbounds {sty}, ptr {cur_ptr}, i32 0, i32 {idx}"
                    );
                    cur_ptr = gep.into();
                    align = self.field_align(align, s, idx, fty);
                    cur = fty;
                }
                // The tag is at the enum's offset 0.
                PlaceElem::EnumTag(tag) => cur = tag.int.into(),
                PlaceElem::EnumPayload(off, fty) => {
                    // The payload starts at the tag padded to the payload's alignment
                    // (`layout::enum_layout`), whatever `align(N)` raised the enum to.
                    let at = self.layouts[s].payload_offset() + off;
                    if at != 0 {
                        let gep = b.tmp();
                        ir!(
                            b,
                            "  {gep} = getelementptr inbounds i8, ptr {cur_ptr}, i64 {at}"
                        );
                        cur_ptr = gep.into();
                    }
                    align = align.min(offset_align(at));
                    cur = fty;
                }
            }
        }
        Addr {
            ptr: cur_ptr,
            align: align.min(self.align_of(place.ty)),
        }
    }

    /// Moves `n` bytes from `src` to `dst` with `llvm.memmove`, which is safe when they overlap.
    fn emit_block_move(&mut self, b: &mut Body<'a>, dst: &Val<'a>, src: &Val<'a>, n: impl Display) {
        self.emit_aligned_move(b, (dst, src), n, 1, Intrinsic::MemMove);
    }

    /// `n` bytes from `src` to `dst` by `mv` (`llvm.memmove`, or `llvm.memcpy` for ranges known
    /// disjoint), both pointers claimed aligned to `align` bytes.
    fn emit_aligned_move(
        &mut self,
        b: &mut Body<'a>,
        (dst, src): (&Val<'a>, &Val<'a>),
        n: impl Display,
        align: usize,
        mv: Intrinsic,
    ) {
        self.intrinsics.insert(mv);
        if align > 1 {
            ir!(
                b,
                "  call void @{mv}(ptr align {align} {dst}, ptr align {align} {src}, i64 {n}, i1 false)"
            );
        } else {
            ir!(
                b,
                "  call void @{mv}(ptr {dst}, ptr {src}, i64 {n}, i1 false)"
            );
        }
    }

    /// The byte size of a value in memory, as an LLVM operand.
    fn copy_size(&self, b: &mut Body<'a>, ty: MirTy) -> Val<'a> {
        match ty {
            MirTy::Bytes(n) => Val::Int(n.into()),
            _ => {
                let size = b.tmp();
                ir!(
                    b,
                    "  {size} = ptrtoint ptr getelementptr ({}, ptr null, i32 1) to i64",
                    self.ir(ty)
                );
                size.into()
            }
        }
    }

    /// Block-moves the value of `op`, which is in memory, to `dst`.
    fn emit_bytes_move(&mut self, b: &mut Body<'a>, dst: &Val<'a>, op: &Operand) {
        let src = self.emit_bytes_addr(b, op);
        let n = self.copy_size(b, op.ty());
        self.emit_block_move(b, dst, &src, n);
    }

    /// The address of an operand in memory: always a place, so it is never loaded.
    fn emit_bytes_addr(&self, b: &mut Body<'a>, op: &Operand) -> Val<'a> {
        match op {
            Operand::Place(p) => self.emit_place_addr(b, p).ptr,
            _ => unreachable!("a value in memory is a place"),
        }
    }

    /// Appends call argument `op` to `self.args`, as `emit_fn` takes it: one in memory goes
    /// `byval`, so the callee takes its own copy; a view as its address and its length. `range`
    /// is the callee's claim on its value or a view's length. Returns that word as passed.
    fn emit_call_arg(&mut self, b: &mut Body<'a>, op: &'a Operand, range: RangeAttr) -> Val<'a> {
        let pass = self.abi_pass(op.ty());
        self.emit_arg_as(b, op, pass, range)
    }

    /// `emit_call_arg` with `op` passed as `pass` says: a C call's as its value's own.
    fn emit_arg_as(
        &mut self,
        b: &mut Body<'a>,
        op: &'a Operand,
        pass: Pass,
        range: RangeAttr,
    ) -> Val<'a> {
        let ty = op.ty();
        let it = self.ir(ty);
        match pass {
            Pass::Mem => {
                let addr = self.emit_bytes_addr(b, op);
                arg_sep(&mut self.args);
                let align = self.byval_align(ty);
                let _ = write!(self.args, "ptr byval({it}) align {align} {addr}");
                addr
            }
            Pass::Pair => {
                let v = self.emit_operand(b, op);
                let (ptr, len) = (b.tmp(), b.tmp());
                ir!(b, "  {ptr} = extractvalue {it} {v}, 0");
                ir!(b, "  {len} = extractvalue {it} {v}, 1");
                arg_sep(&mut self.args);
                let _ = write!(self.args, "ptr {ptr}, i64{range} {len}");
                len.into()
            }
            Pass::Reg => {
                let v = self.emit_operand(b, op);
                arg_sep(&mut self.args);
                let _ = write!(self.args, "{it}{range} {v}");
                v
            }
        }
    }

    fn emit_operand(&mut self, b: &mut Body<'a>, op: &'a Operand) -> Val<'a> {
        match op {
            Operand::Unit => Val::Int(0),
            Operand::Int(n) => Val::Int(i128::from(*n)),
            Operand::Fixed(_, n) => Val::Int(*n),
            Operand::Float(ft, bits) => Val::Float(llvm_float_bits(*ft, *bits)),
            Operand::Bool(v) => Val::Int(i128::from(*v)),
            Operand::Str(st) => self.intern_str(st),
            Operand::NullPtr => Val::Lit("null"),
            Operand::FnAddr(func) => Val::Fn(func),
            Operand::RtAddr(rt) => {
                self.runtime.insert(*rt);
                Val::Fn(rt.name())
            }
            Operand::Bytes(bytes) => Val::Bytes(self.intern_bytes(bytes)),
            Operand::Static(d) => self.const_global(d),
            Operand::Symbol(s) => Val::Fn(s),
            Operand::Addr(p) => self.emit_place_addr(b, p).ptr,
            Operand::Place(p) => {
                assert_ne!(self.pass(p.ty), Pass::Mem, "a value in memory loaded whole");
                let addr = self.emit_place_addr(b, p);
                let r = b.tmp();
                let (ty, align) = (self.ir(p.ty), addr.align);
                match load_range(p) {
                    Some(range) if self.claim_mode == ClaimMode::Checked => {
                        ir!(b, "  {r} = load {ty}, ptr {addr}, align {align}");
                        self.emit_load_claim(b, range, r);
                    }
                    Some(range) => {
                        ir!(
                            b,
                            "  {r} = load {ty}, ptr {addr}, align {align}, !range {range}"
                        );
                    }
                    None => ir!(b, "  {r} = load {ty}, ptr {addr}, align {align}"),
                }
                r.into()
            }
        }
    }

    /// Stores `v : ty` to `dst`.
    fn store(b: &mut Body<'a>, ty: impl Display, v: impl Display, dst: &Addr<'a>) {
        ir!(b, "  store {ty} {v}, ptr {dst}, align {}", dst.align);
    }

    fn emit_stmt(&mut self, b: &mut Body<'a>, stmt: &'a Stmt) {
        match stmt {
            Stmt::Loc(span) => {
                if let (Some(meta), Some(sub)) = (self.meta.as_mut(), b.sub) {
                    let loc = meta.at(sub, *span);
                    b.locate(loc);
                }
            }
            Stmt::Assign(dst, rv) => self.emit_assign(b, dst, rv),
            Stmt::OverflowArith {
                op,
                it,
                lhs,
                rhs,
                val_dst,
                ovf_dst,
            } => {
                let va = self.emit_operand(b, lhs);
                let vb = self.emit_operand(b, rhs);
                let (val, ovf) = self.emit_overflow(b, 0, *op, *it, &va, &vb);
                let ovf_i8 = b.tmp();
                ir!(b, "  {ovf_i8} = zext i1 {ovf} to i8");
                let val_addr = self.emit_place_addr(b, val_dst);
                let ovf_addr = self.emit_place_addr(b, ovf_dst);
                Self::store(b, llvm_int_ty(*it), val, &val_addr);
                Self::store(b, "i8", ovf_i8, &ovf_addr);
            }
            Stmt::DivRem {
                is_rem,
                it,
                lhs,
                rhs,
                dst,
            } => {
                let va = self.emit_operand(b, lhs);
                let vb = self.emit_operand(b, rhs);
                let lty = llvm_int_ty(*it);
                let inst = match (it.signed(), is_rem) {
                    (true, false) => "sdiv",
                    (false, false) => "udiv",
                    (true, true) => "srem",
                    (false, true) => "urem",
                };
                let r = b.tmp();
                let dst_addr = self.emit_place_addr(b, dst);
                ir!(b, "  {r} = {inst} {lty} {va}, {vb}");
                Self::store(b, lty, r, &dst_addr);
            }
            Stmt::Bitwise {
                op,
                it,
                lhs,
                rhs,
                dst,
            } => {
                let va = self.emit_operand(b, lhs);
                let vb = self.emit_operand(b, rhs);
                let lty = llvm_int_ty(*it);
                let inst = match op {
                    BitOp::And => "and",
                    BitOp::Or => "or",
                    BitOp::Xor => "xor",
                    BitOp::Shl => "shl",
                    BitOp::Shr if it.signed() => "ashr",
                    BitOp::Shr => "lshr",
                };
                let r = b.tmp();
                let dst_addr = self.emit_place_addr(b, dst);
                ir!(b, "  {r} = {inst} {lty} {va}, {vb}");
                Self::store(b, lty, r, &dst_addr);
            }
            Stmt::TryFromCheck {
                src,
                dst,
                arg,
                ok_dst,
                val_dst,
            } => {
                let vx = self.emit_operand(b, arg);
                let (ok_i1, conv_val) = self.emit_try(b, 0, *src, *dst, vx);
                let ok_i8 = b.tmp();
                ir!(b, "  {ok_i8} = zext i1 {ok_i1} to i8");
                let ok_addr = self.emit_place_addr(b, ok_dst);
                let val_addr = self.emit_place_addr(b, val_dst);
                Self::store(b, "i8", ok_i8, &ok_addr);
                Self::store(b, llvm_num_ty(*dst), conv_val, &val_addr);
            }
            Stmt::PoolCheck {
                pool,
                handle,
                ok_dst,
                ptr_dst,
            } => {
                let pv = self.emit_operand(b, pool);
                let hv = self.emit_operand(b, handle);
                let ok_addr = self.emit_place_addr(b, ok_dst);
                let ptr_addr = self.emit_place_addr(b, ptr_dst);
                self.emit_pool_check(b, pv, hv, &ok_addr, &ptr_addr);
            }
            Stmt::PoolFree {
                pool,
                handle,
                ok_dst,
                ptr_dst,
            } => {
                let pv = self.emit_operand(b, pool);
                let hv = self.emit_operand(b, handle);
                let ok_addr = self.emit_place_addr(b, ok_dst);
                let ptr_addr = self.emit_place_addr(b, ptr_dst);
                let r = b.tmp();
                let ok_i1 = b.tmp();
                let ok_i8 = b.tmp();
                self.call_rt(b, Some(r), RtFn::PoolFree, &[&pv, &hv]);
                ir!(b, "  {ok_i1} = icmp ne ptr {r}, null");
                ir!(b, "  {ok_i8} = zext i1 {ok_i1} to i8");
                Self::store(b, "i8", ok_i8, &ok_addr);
                Self::store(b, "ptr", r, &ptr_addr);
            }
            Stmt::AtomicMemLoad { ty, ptr, ord, dst } => {
                let pv = self.emit_operand(b, ptr);
                let dst_addr = self.emit_place_addr(b, dst);
                let lty = self.ir(*ty);
                let r = b.tmp();
                ir!(
                    b,
                    "  {r} = load atomic {lty}, ptr {pv} {}, align {}",
                    llvm_ord(self.ord(*ord, AtomicOrd::Acquire)),
                    atomic_align(ty)
                );
                Self::store(b, lty, r, &dst_addr);
            }
            Stmt::AtomicMemStore { ty, ptr, val, ord } => {
                let pv = self.emit_operand(b, ptr);
                let vv = self.emit_operand(b, val);
                ir!(
                    b,
                    "  store atomic {} {vv}, ptr {pv} {}, align {}",
                    self.ir(*ty),
                    llvm_ord(self.ord(*ord, AtomicOrd::Release)),
                    atomic_align(ty)
                );
            }
            Stmt::AtomicRmw {
                op,
                ty,
                ptr,
                val,
                ord,
                dst,
            } => {
                let pv = self.emit_operand(b, ptr);
                let vv = self.emit_operand(b, val);
                let dst_addr = self.emit_place_addr(b, dst);
                let lty = self.ir(*ty);
                let op = match op {
                    AtomicRmwOp::Xchg => "xchg",
                    AtomicRmwOp::Add => "add",
                    AtomicRmwOp::Sub => "sub",
                    AtomicRmwOp::And => "and",
                    AtomicRmwOp::Or => "or",
                    AtomicRmwOp::Xor => "xor",
                    AtomicRmwOp::Max => "max",
                    AtomicRmwOp::Min => "min",
                    AtomicRmwOp::UMax => "umax",
                    AtomicRmwOp::UMin => "umin",
                };
                let r = b.tmp();
                ir!(
                    b,
                    "  {r} = atomicrmw {op} ptr {pv}, {lty} {vv} {}, align {}",
                    llvm_ord(self.ord(*ord, AtomicOrd::AcqRel)),
                    atomic_align(ty)
                );
                Self::store(b, lty, r, &dst_addr);
            }
            Stmt::AtomicCmpXchg {
                ty,
                ptr,
                expected,
                new,
                succ,
                fail,
                strength,
                val_dst,
                ok_dst,
            } => {
                let pv = self.emit_operand(b, ptr);
                let ev = self.emit_operand(b, expected);
                let nv = self.emit_operand(b, new);
                let val_addr = self.emit_place_addr(b, val_dst);
                let ok_addr = self.emit_place_addr(b, ok_dst);
                let lty = self.ir(*ty);
                let pair = b.tmp();
                let old_v = b.tmp();
                let ok_i1 = b.tmp();
                let ok_i8 = b.tmp();
                let weak = match strength {
                    CasStrength::Strong => "",
                    CasStrength::Weak => " weak",
                };
                ir!(
                    b,
                    "  {pair} = cmpxchg{weak} ptr {pv}, {lty} {ev}, {lty} {nv} {} {}, align {}",
                    llvm_ord(self.ord(*succ, AtomicOrd::AcqRel)),
                    llvm_ord(self.ord(*fail, AtomicOrd::Acquire)),
                    atomic_align(ty)
                );
                ir!(b, "  {old_v} = extractvalue {{ {lty}, i1 }} {pair}, 0");
                ir!(b, "  {ok_i1} = extractvalue {{ {lty}, i1 }} {pair}, 1");
                ir!(b, "  {ok_i8} = zext i1 {ok_i1} to i8");
                Self::store(b, lty, old_v, &val_addr);
                Self::store(b, "i8", ok_i8, &ok_addr);
            }
            Stmt::FrameChunk { .. } => unreachable!("the frame pass resolves frame chunk marks"),
            Stmt::SpinHint => {
                // What Rust's `spin_loop` emits: x86's `pause`, AArch64's `isb sy`; nothing
                // elsewhere. `weir build` targets its own host (`native::flags`).
                if cfg!(any(target_arch = "x86", target_arch = "x86_64")) {
                    ir!(b, "  call void asm sideeffect \"pause\", \"\"()");
                } else if cfg!(target_arch = "aarch64") {
                    ir!(b, "  call void asm sideeffect \"isb sy\", \"\"()");
                }
            }
            Stmt::Prefetch { ptr, write } => {
                let p = self.emit_operand(b, ptr);
                let pf = Intrinsic::Prefetch;
                self.intrinsics.insert(pf);
                let rw = u8::from(*write);
                ir!(b, "  call void @{pf}(ptr {p}, i32 {rw}, i32 3, i32 1)");
            }
            Stmt::Fence { ord, single_thread } => {
                let scope = if *single_thread {
                    " syncscope(\"singlethread\")"
                } else {
                    ""
                };
                ir!(b, "  fence{scope} {}", llvm_ord(*ord));
            }
            Stmt::PtrStore { ptr, val } => {
                let vp = self.emit_operand(b, ptr);
                let ty = val.ty();
                if self.pass(ty) == Pass::Mem {
                    self.emit_bytes_move(b, &vp, val);
                } else {
                    let vv = self.emit_operand(b, val);
                    ir!(b, "  store {} {vv}, ptr {vp}, align 1", self.ir(ty));
                }
            }
            Stmt::SimdStore { ptr, val } => {
                let vp = self.emit_operand(b, ptr);
                let ty = val.ty();
                let MirTy::Simd(_, lane) = ty else {
                    unreachable!("`simd_store` stores a vector")
                };
                let align = lane.bytes();
                let vv = self.emit_operand(b, val);
                ir!(b, "  store {} {vv}, ptr {vp}, align {align}", self.ir(ty));
            }
            Stmt::MemMove {
                dst,
                src,
                len,
                elem,
                disjoint,
            } => {
                let vd = self.emit_operand(b, dst);
                let vs = self.emit_operand(b, src);
                let vl = self.emit_operand(b, len);
                let align = elem.map_or(1, |t| self.align_of(t));
                let mv = if *disjoint {
                    Intrinsic::MemCpy
                } else {
                    Intrinsic::MemMove
                };
                self.emit_aligned_move(b, (&vd, &vs), vl, align, mv);
            }
            Stmt::Call {
                dst,
                callee,
                ret,
                args,
            } => self.emit_call(b, dst, callee, *ret, args),
            Stmt::StepStart {
                func,
                frame,
                args,
                linked,
            } => {
                let prog = self.prog;
                let callee = &prog.fns[self.fn_index[func.as_str()]];
                let st = callee.step.as_ref().expect("a started function steps");
                let fty = self.ir(MirTy::Struct(st.frame));
                let frame_align = self.layouts[st.frame].align;
                let fp = self.emit_operand(b, frame);
                // The header's `state` and `slot` (mir.rs `HEADER`): a fresh frame holds no
                // completion, which a drive reads `slot` for. A linked frame's first step starts
                // at `bb0` whatever its state (`STEP_START`), and no drive reads its `slot`.
                if !*linked {
                    ir!(
                        b,
                        "  store i64 0, ptr {fp}, align {}",
                        self.state_align(st.frame)
                    );
                }
                if let Some(d) = &st.direct {
                    // The caller is the frame's parent when it only passes the frame's
                    // suspensions on and can be continued directly itself.
                    let parent = (b.f.step.as_ref())
                        .filter(|s| *linked && s.direct.is_some())
                        .map(|_| (Val::Lit("%frame"), format!("@{}.direct", b.f.name)));
                    let (p, ps) = parent.unwrap_or((Val::Lit("null"), "null".into()));
                    for (k, v) in [(d.parent, p.to_string()), (d.parent_step, ps)] {
                        let g = b.tmp();
                        let ga = self.field_align(frame_align, st.frame, k, MirTy::Ptr);
                        ir!(
                            b,
                            "  {g} = getelementptr inbounds {fty}, ptr {fp}, i32 0, i32 {k}"
                        );
                        ir!(b, "  store ptr {v}, ptr {g}, align {ga}");
                    }
                }
                for (p, a) in callee.params.iter().zip(args) {
                    let k = st.field_of[p.local.0 as usize].expect("parameters live in the frame");
                    let g = b.tmp();
                    ir!(
                        b,
                        "  {g} = getelementptr inbounds {fty}, ptr {fp}, i32 0, i32 {k}"
                    );
                    let ty = a.ty();
                    if self.pass(ty) == Pass::Mem {
                        self.emit_bytes_move(b, &Val::from(g), a);
                    } else {
                        let v = self.emit_operand(b, a);
                        let ga = self.field_align(frame_align, st.frame, k, ty);
                        ir!(b, "  store {} {v}, ptr {g}, align {ga}", self.ir(ty));
                    }
                }
            }
            Stmt::StepCall {
                susp,
                dst,
                code,
                unw,
                func,
                frame,
                cancel,
                via,
            } => {
                let prog = self.prog;
                let callee = &prog.fns[self.fn_index[func.as_str()]];
                let inner = self.ret_ty(callee.ret, callee.shape);
                let inline = inner.value.is_none();
                let fp = self.emit_operand(b, frame);
                let cv = self.emit_operand(b, cancel);
                let target = match via {
                    Some(p) => self.emit_operand(b, p),
                    None => Val::Fn(func),
                };
                let dst_addr = self.emit_place_addr(b, dst);
                let r = b.tmp();
                let sv = b.tmp();
                let iv = b.tmp();
                let outer = Stepped(inner);
                if inline {
                    let out = &dst_addr.ptr;
                    ir!(
                        b,
                        "  {r} = call {outer} {target}(ptr {out}, ptr {fp}, i8 {cv})"
                    );
                } else {
                    ir!(b, "  {r} = call {outer} {target}(ptr {fp}, i8 {cv})");
                }
                ir!(b, "  {sv} = extractvalue {outer} {r}, 0");
                ir!(b, "  {iv} = extractvalue {outer} {r}, 1");
                let sl = self.loc(b, susp.0);
                Self::store(b, "i8", sv, &sl);
                let base = match code {
                    Some(c) => {
                        let cvv = b.tmp();
                        ir!(b, "  {cvv} = extractvalue {inner} {iv}, 0");
                        let cl = self.loc(b, c.0);
                        Self::store(b, "i64", cvv, &cl);
                        1
                    }
                    None => 0,
                };
                let u = b.tmp();
                ir!(b, "  {u} = extractvalue {inner} {iv}, {base}");
                let ul = self.loc(b, unw.0);
                Self::store(b, "ptr", u, &ul);
                if let Some(rt) = inner.value {
                    let v = b.tmp();
                    ir!(b, "  {v} = extractvalue {inner} {iv}, {}", base + 1);
                    Self::store(b, rt, v, &dst_addr);
                }
            }
            Stmt::RtCall { dst, func, args } => {
                self.runtime.insert(*func);
                self.emit_call_stmt(b, func.name(), func.sig(), dst.as_ref(), args);
            }
            Stmt::IrCall { dst, func, args } => {
                // A helper calling the runtime on its slow path needs that entry declared.
                match func {
                    IrFn::Comm => _ = self.runtime.insert(RtFn::Comm),
                    IrFn::Inner | IrFn::InnerStep | IrFn::Direct => {}
                }
                self.helpers.insert(*func);
                self.emit_call_stmt(b, func.name(), func.sig(), dst.as_ref(), args);
            }
        }
    }

    /// A call statement of runtime entry or helper `name`, of signature `(ret, params)`, its
    /// result stored to `dst`.
    fn emit_call_stmt(
        &mut self,
        b: &mut Body<'a>,
        name: &str,
        (ret, params): (RtTy, &[RtTy]),
        dst: Option<&'a Place>,
        args: &'a [Operand],
    ) {
        debug_assert!(
            args.len() == params.len()
                && (args.iter().zip(params)).all(|(a, p)| p.ir() == self.ir(a.ty()).to_string()),
            "`{name}` called with ({args:?}), declared ({params:?})"
        );
        debug_assert_eq!(
            dst.map_or("void".into(), |d| self.ir(d.ty).to_string()),
            ret.ir()
        );
        let mut call_args = std::mem::take(&mut self.args);
        for a in args {
            let v = self.emit_operand(b, a);
            arg_sep(&mut call_args);
            let _ = write!(call_args, "{} {v}", self.ir(a.ty()));
        }
        let r = dst.map(|_| b.tmp());
        write_call(b, r, ret, name, &call_args);
        if let (Some(d), Some(r)) = (dst, r) {
            let addr = self.emit_place_addr(b, d);
            Self::store(b, ret, r, &addr);
        }
        call_args.clear();
        self.args = call_args;
    }

    /// Whether `dst` is the pointer of an enum that is told null by it (`Tag::Null`): one written
    /// is not, which LLVM would otherwise have to test at each item an iterator of borrows answers.
    fn tells(&self, b: &Body<'a>, dst: &Place) -> bool {
        matches!(
            (b.f.locals[dst.local.0 as usize], &dst.proj[..]),
            (MirTy::Struct(e), [PlaceElem::EnumPayload(..)])
                if matches!(self.layouts[e].kind, LayoutKind::Enum { tag: Tag::Null { .. }, .. })
        )
    }

    fn emit_assign(&mut self, b: &mut Body<'a>, dst: &Place, rv: &'a Rvalue) {
        let dst_addr = self.emit_place_addr(b, dst);
        let dst_ty = self.ir(dst.ty);
        match rv {
            Rvalue::Use(op @ Operand::Place(_)) if self.pass(dst.ty) == Pass::Mem => {
                let src = self.emit_bytes_addr(b, op);
                let n = self.copy_size(b, dst.ty);
                self.emit_block_move(b, &dst_addr.ptr, &src, n);
            }
            // The pointer of the variant that has one is what tells it from the other.
            Rvalue::Use(op @ Operand::Place(p)) if self.tells(b, dst) => {
                let from = self.emit_place_addr(b, p);
                let v = b.tmp();
                ir!(
                    b,
                    "  {v} = load ptr, ptr {}, align {}, !nonnull !{{}}, !noundef !{{}}",
                    from.ptr,
                    from.align
                );
                Self::store(b, dst_ty, v, &dst_addr);
            }
            Rvalue::Use(op) => {
                let v = self.emit_operand(b, op);
                Self::store(b, dst_ty, v, &dst_addr);
            }
            Rvalue::AddrOf(p) => {
                let p_addr = self.emit_place_addr(b, p);
                Self::store(b, "ptr", p_addr, &dst_addr);
            }
            Rvalue::Proved(op, x, y) => {
                let tx = x.ty();
                let vx = self.emit_operand(b, x);
                let vy = self.emit_operand(b, y);
                let flag = match &dst.ty {
                    MirTy::Fixed(it) if !it.signed() => "nuw",
                    _ => "nsw",
                };
                let r = b.tmp();
                ir!(
                    b,
                    "  {r} = {} {flag} {} {vx}, {vy}",
                    overflow_name(*op),
                    self.ir(tx)
                );
                Self::store(b, self.ir(tx), r, &dst_addr);
            }
            Rvalue::Binary(op, x, y) => {
                let tx = x.ty();
                let vx = self.emit_operand(b, x);
                let vy = self.emit_operand(b, y);
                let signed = match tx {
                    MirTy::Fixed(it) => it.signed(),
                    _ => true,
                };
                // Floats compare ordered: every comparison with a NaN is false.
                let float = matches!(tx, MirTy::Float(_));
                enum Inst {
                    Wrap(&'static str),
                    Cmp(&'static str),
                }
                let pick = |s: &'static str, u: &'static str, o: &'static str| match () {
                    () if float => o,
                    () if signed => s,
                    () => u,
                };
                let inst = match op {
                    BinOp::WrapAdd => Inst::Wrap("add"),
                    BinOp::WrapSub => Inst::Wrap("sub"),
                    BinOp::WrapMul => Inst::Wrap("mul"),
                    BinOp::Lt => Inst::Cmp(pick("slt", "ult", "olt")),
                    BinOp::Gt => Inst::Cmp(pick("sgt", "ugt", "ogt")),
                    BinOp::Le => Inst::Cmp(pick("sle", "ule", "ole")),
                    BinOp::Ge => Inst::Cmp(pick("sge", "uge", "oge")),
                    BinOp::Eq => Inst::Cmp(pick("eq", "eq", "oeq")),
                };
                let r = b.tmp();
                match inst {
                    Inst::Wrap(inst) => {
                        ir!(b, "  {r} = {inst} {} {vx}, {vy}", self.ir(tx));
                        Self::store(b, self.ir(tx), r, &dst_addr);
                    }
                    Inst::Cmp(pred) => {
                        let cmp = b.tmp();
                        let cmp_inst = if float { "fcmp" } else { "icmp" };
                        ir!(b, "  {cmp} = {cmp_inst} {pred} {} {vx}, {vy}", self.ir(tx));
                        ir!(b, "  {r} = zext i1 {cmp} to i8");
                        Self::store(b, "i8", r, &dst_addr);
                    }
                }
            }
            Rvalue::SaturatingArith(op, it, x, y) => {
                let vx = self.emit_operand(b, x);
                let vy = self.emit_operand(b, y);
                let r = self.emit_saturating(b, 0, *op, *it, &vx, &vy);
                Self::store(b, dst_ty, r, &dst_addr);
            }
            Rvalue::Bits(op, it, xs) => {
                let vs: Vec<Val<'a>> = xs.iter().map(|x| self.emit_operand(b, x)).collect();
                let r = self.emit_bits(b, 0, *op, *it, &vs);
                Self::store(b, dst_ty, r, &dst_addr);
            }
            Rvalue::SelectUnpredictable(c, x, y) => {
                let vc = self.emit_operand(b, c);
                let vx = self.emit_operand(b, x);
                let vy = self.emit_operand(b, y);
                let (c1, r) = (b.tmp(), b.tmp());
                ir!(b, "  {c1} = icmp ne i8 {vc}, 0");
                self.has_unpredictable = true;
                ir!(
                    b,
                    "  {r} = select i1 {c1}, {dst_ty} {vx}, {dst_ty} {vy}, !unpredictable !2"
                );
                Self::store(b, dst_ty, r, &dst_addr);
            }
            Rvalue::Convert(kind, src, dst_n, x) => {
                let vx = self.emit_operand(b, x);
                let r = self.emit_convert(b, 0, *kind, *src, *dst_n, vx);
                Self::store(b, dst_ty, r, &dst_addr);
            }
            Rvalue::Float(op, ft, xs) => {
                let vs: Vec<Val<'a>> = xs.iter().map(|x| self.emit_operand(b, x)).collect();
                let (mut r, _) = self.emit_float_op(b, 0, *op, *ft, &vs);
                if *op == FloatOp::IsNan {
                    let wide = b.tmp();
                    ir!(b, "  {wide} = zext i1 {r} to i8");
                    r = wide;
                }
                Self::store(b, dst_ty, r, &dst_addr);
            }
            Rvalue::Simd { op, n, lane, args } => {
                self.emit_simd(b, *op, (*n, *lane), args, &dst.ty, &dst_addr);
            }
            Rvalue::Aggregate(fields) => {
                let MirTy::Struct(s) = dst.ty else {
                    panic!("an aggregate of a `{:?}`", dst.ty)
                };
                if self.pass(dst.ty) != Pass::Mem {
                    if fields.is_empty() {
                        Self::store(b, dst_ty, "zeroinitializer", &dst_addr);
                        return;
                    }
                    let mut cur = Val::Lit("undef");
                    for (i, op) in fields.iter().enumerate() {
                        let fv = self.emit_operand(b, op);
                        let next = b.tmp();
                        let ft = self.ir(op.ty());
                        ir!(b, "  {next} = insertvalue {dst_ty} {cur}, {ft} {fv}, {i}");
                        cur = next.into();
                    }
                    Self::store(b, dst_ty, cur, &dst_addr);
                    return;
                }
                // Fields in registers are read before any store, and those in memory are
                // block-moved into their slots, so no whole array is loaded or inserted.
                let mut scalars = Vec::new();
                for (i, op) in fields.iter().enumerate() {
                    if self.pass(op.ty()) != Pass::Mem {
                        scalars.push((i, self.emit_operand(b, op)));
                    }
                }
                let gep = format!("getelementptr inbounds {dst_ty}, ptr {dst_addr}, i32 0, i32");
                for (i, op) in fields.iter().enumerate() {
                    if self.pass(op.ty()) == Pass::Mem {
                        let g = b.tmp();
                        ir!(b, "  {g} = {gep} {i}");
                        self.emit_bytes_move(b, &Val::from(g), op);
                    }
                }
                for (i, v) in scalars {
                    let g = b.tmp();
                    ir!(b, "  {g} = {gep} {i}");
                    let ty = fields[i].ty();
                    let a = self.field_align(dst_addr.align, s, i, ty);
                    ir!(b, "  store {} {v}, ptr {g}, align {a}", self.ir(ty));
                }
            }
            Rvalue::ZeroInit(t) if self.pass(*t) == Pass::Mem => {
                let n = self.copy_size(b, *t);
                let set = Intrinsic::MemSet;
                self.intrinsics.insert(set);
                ir!(
                    b,
                    "  call void @{set}(ptr {}, i8 0, i64 {n}, i1 false)",
                    dst_addr.ptr
                );
            }
            Rvalue::ZeroInit(t) => Self::store(b, self.ir(*t), zero_val(*t), &dst_addr),
            Rvalue::ConstData(d) => {
                let src = self.const_global(d);
                let cpy = Intrinsic::MemCpy;
                self.intrinsics.insert(cpy);
                ir!(
                    b,
                    "  call void @{cpy}(ptr {}, ptr {src}, i64 {}, i1 false)",
                    dst_addr.ptr,
                    d.bytes.len()
                );
            }
            Rvalue::Closure { func, env } => {
                let ev = self.emit_operand(b, env);
                let t1 = b.tmp();
                let t2 = b.tmp();
                let cty = self.ir(MirTy::Struct(LayoutId::CLOSURE));
                ir!(b, "  {t1} = insertvalue {cty} undef, ptr @{func}, 0");
                ir!(b, "  {t2} = insertvalue {cty} {t1}, ptr {ev}, 1");
                Self::store(b, cty, t2, &dst_addr);
            }
            Rvalue::HeapAlloc { size, align } => {
                let r = b.tmp();
                self.call_rt(b, Some(r), RtFn::HeapAlloc, &[size, align]);
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::PoolAlloc { pool, size, align } => {
                let pv = self.emit_operand(b, pool);
                let r = b.tmp();
                self.call_rt(b, Some(r), RtFn::PoolAlloc, &[&pv, size, align]);
                Self::store(b, "i64", r, &dst_addr);
            }
            // The mark bits live below the pointee's alignment; `llvm.ptrmask` clears them and
            // keeps the pointer's provenance, so a tagged pointer is still derived from it.
            Rvalue::PtrTag { ptr, tag, align } => {
                let pv = self.emit_operand(b, ptr);
                let tv = self.emit_operand(b, tag);
                let mask = !((*align as u64).max(1) - 1) as i64;
                let (m, r) = (b.tmp(), b.tmp());
                self.intrinsics.insert(Intrinsic::PtrMask);
                ir!(
                    b,
                    "  {m} = call ptr @{}(ptr {pv}, i64 {mask})",
                    Intrinsic::PtrMask
                );
                ir!(b, "  {r} = getelementptr i8, ptr {m}, i64 {tv}");
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::PtrTagOf(p, align) => {
                let pv = self.emit_operand(b, p);
                let low = (*align as u64).max(1) - 1;
                let (a, r) = (b.tmp(), b.tmp());
                ir!(b, "  {a} = ptrtoint ptr {pv} to i64");
                ir!(b, "  {r} = and i64 {a}, {low}");
                Self::store(b, "i64", r, &dst_addr);
            }
            Rvalue::PtrFromAddr(a) => {
                let av = self.emit_operand(b, a);
                let r = b.tmp();
                ir!(b, "  {r} = inttoptr i64 {av} to ptr");
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::PtrAddr(p) => {
                let pv = self.emit_operand(b, p);
                let r = b.tmp();
                ir!(b, "  {r} = ptrtoint ptr {pv} to i64");
                Self::store(b, "i64", r, &dst_addr);
            }
            Rvalue::CpuHas(f) if self.fn_isa.cpu_features() & f.bit() != 0 => {
                // The build's target has it, so the binary requires it anyway (systems.md
                // §18.4 "Builds for a target with the feature"), or the function is compiled
                // with it, so it runs only past a test that answered yes.
                Self::store(b, "i8", 1, &dst_addr);
            }
            Rvalue::CpuHas(f) => {
                self.cpu_word = true;
                let (w, m, c, r) = (b.tmp(), b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {w} = load i64, ptr @weir_rt_cpu, align 8");
                ir!(b, "  {m} = and i64 {w}, {}", f.bit());
                ir!(b, "  {c} = icmp ne i64 {m}, 0");
                ir!(b, "  {r} = zext i1 {c} to i8");
                Self::store(b, "i8", r, &dst_addr);
            }
            Rvalue::IsaLevelIs { features, level } => {
                let bits = self.isa.cpu_features() | features;
                let at = crate::prelude::IsaLevel::of(|f| bits & f.bit() != 0) == *level;
                Self::store(b, "i8", u8::from(at), &dst_addr);
            }
            Rvalue::PtrIsNull(p, align) => {
                let pv = self.emit_operand(b, p);
                let mask = !((*align as u64).max(1) - 1) as i64;
                let (m, c, r) = (b.tmp(), b.tmp(), b.tmp());
                self.intrinsics.insert(Intrinsic::PtrMask);
                ir!(
                    b,
                    "  {m} = call ptr @{}(ptr {pv}, i64 {mask})",
                    Intrinsic::PtrMask
                );
                ir!(b, "  {c} = icmp eq ptr {m}, null");
                ir!(b, "  {r} = zext i1 {c} to i8");
                Self::store(b, "i8", r, &dst_addr);
            }
            Rvalue::PtrAlignOffset(p, align) => {
                let pv = self.emit_operand(b, p);
                let av = self.emit_operand(b, align);
                let (addr, nz, a, rem, gap, pad) =
                    (b.tmp(), b.tmp(), b.tmp(), b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {addr} = ptrtoint ptr {pv} to i64");
                ir!(b, "  {nz} = icmp eq i64 {av}, 0");
                ir!(b, "  {a} = select i1 {nz}, i64 1, i64 {av}");
                ir!(b, "  {rem} = urem i64 {addr}, {a}");
                ir!(b, "  {gap} = sub i64 {a}, {rem}");
                ir!(b, "  {pad} = urem i64 {gap}, {a}");
                Self::store(b, "i64", pad, &dst_addr);
            }
            Rvalue::ArenaAlloc { size: 0, align, .. } => emit_zero_block(b, *align, &dst_addr),
            Rvalue::ArenaAlloc { arena, size, align } => {
                let a_ptr = self.emit_operand(b, arena);
                let n = size.next_multiple_of(8);
                emit_arena_bump(self, b, &a_ptr, n, *align, &dst_addr);
            }
            Rvalue::ArenaAllocBytes {
                arena,
                bytes,
                align,
            } => {
                let a_ptr = self.emit_operand(b, arena);
                let n = self.emit_operand(b, bytes);
                let Operand::Fixed(_, align) = align else {
                    // An alignment known only at run time: rt.c rounds and pads.
                    let av = self.emit_operand(b, align);
                    let r = b.tmp();
                    self.call_rt(b, Some(r), RtFn::ArenaAllocAligned, &[&a_ptr, &n, &av]);
                    Self::store(b, "ptr", r, &dst_addr);
                    return;
                };
                // No bytes are the zero block, as the static `ArenaAlloc`'s are; any other count
                // is rounded up to a multiple of 8, which is at least 8, and a count past
                // `PTRDIFF_MAX` goes to the refill unrounded, where it fails, since rounding it
                // would wrap to a small block (decision 554).
                let align = *align as usize;
                let zero = b.tmp();
                let (empty, bump, done) = (
                    b.label("arena.zero"),
                    b.label("arena.bump"),
                    b.label("arena.done"),
                );
                ir!(b, "  {zero} = icmp eq i64 {n}, 0");
                ir!(b, "  br i1 {zero}, label %{empty}, label %{bump}");
                ir!(b, "{empty}:");
                emit_zero_block(b, align, &dst_addr);
                ir!(b, "  br label %{done}");
                ir!(b, "{bump}:");
                let padded = b.tmp();
                let rounded = b.tmp();
                let huge = b.tmp();
                let size = b.tmp();
                ir!(b, "  {padded} = add i64 {n}, 7");
                ir!(b, "  {rounded} = and i64 {padded}, -8");
                ir!(b, "  {huge} = icmp slt i64 {n}, 0");
                ir!(b, "  {size} = select i1 {huge}, i64 {n}, i64 {rounded}");
                emit_arena_bump(self, b, &a_ptr, size, align, &dst_addr);
                ir!(b, "  br label %{done}");
                ir!(b, "{done}:");
            }
            Rvalue::HeapAllocBytes { bytes, align } => {
                let n = self.emit_operand(b, bytes);
                let av = self.emit_operand(b, align);
                let r = b.tmp();
                self.call_rt(b, Some(r), RtFn::HeapAlloc, &[&n, &av]);
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::HeapAllocFrame(func) => {
                let callee = &self.prog.fns[self.fn_index[func.as_str()]];
                let frame = MirTy::Struct(callee.step.as_ref().expect("a frame steps").frame);
                let r = b.tmp();
                let size = self.ir(frame);
                let size =
                    format_args!("ptrtoint (ptr getelementptr ({size}, ptr null, i32 1) to i64)");
                let align = self.align_of(frame);
                self.call_rt(b, Some(r), RtFn::FrameAlloc, &[&size, &align]);
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::ChunkFrame { backing, env, .. } => {
                let (fv, ev) = (self.emit_operand(b, backing), self.emit_operand(b, env));
                let (size, align) = crate::layout::FRAME_CHUNK;
                let r = b.tmp();
                self.call_rt(b, Some(r), RtFn::FrameChunk, &[&fv, &ev, &size, &align]);
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::FrameSize(_) | Rvalue::FrameAlign(_) | Rvalue::Noted { .. } => {
                unreachable!("the frame pass resolves frame sizes, alignments and notes")
            }
            Rvalue::PtrAdd(base, idx) => {
                let vb = self.emit_operand(b, base);
                let vi = self.emit_operand(b, idx);
                let r = b.tmp();
                ir!(
                    b,
                    "  {r} = getelementptr inbounds i8, ptr {vb}, {} {vi}",
                    self.ir(idx.ty())
                );
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::SizeOf { ty, count } => {
                // The product saturates at `u64::MAX`: an overflowed byte count is then a size
                // past `PTRDIFF_MAX`, which every allocator fails (decision 554).
                let vc = self.emit_operand(b, count);
                let intr = Intrinsic::Overflow {
                    sign: 'u',
                    op: "mul",
                    ty: "i64",
                    n: 0,
                };
                self.intrinsics.insert(intr);
                let pair = b.tmp();
                let prod = b.tmp();
                let ovf = b.tmp();
                let r = b.tmp();
                ir!(
                    b,
                    "  {pair} = call {{ i64, i1 }} @{intr}(i64 {vc}, i64 ptrtoint (ptr getelementptr ({}, ptr null, i32 1) to i64))",
                    self.ir(*ty)
                );
                ir!(b, "  {prod} = extractvalue {{ i64, i1 }} {pair}, 0");
                ir!(b, "  {ovf} = extractvalue {{ i64, i1 }} {pair}, 1");
                ir!(b, "  {r} = select i1 {ovf}, i64 -1, i64 {prod}");
                Self::store(b, "i64", r, &dst_addr);
            }
            Rvalue::PtrIndex {
                ty,
                ptr,
                index,
                inbounds,
            } => {
                let vp = self.emit_operand(b, ptr);
                let vi = self.emit_operand(b, index);
                let r = b.tmp();
                let inb = if *inbounds { "inbounds " } else { "" };
                ir!(
                    b,
                    "  {r} = getelementptr {inb}{}, ptr {vp}, i64 {vi}",
                    self.ir(*ty)
                );
                Self::store(b, "ptr", r, &dst_addr);
            }
            Rvalue::PtrLoad(t, p) => {
                let vp = self.emit_operand(b, p);
                let r = b.tmp();
                ir!(b, "  {r} = load {}, ptr {vp}, align 1", self.ir(*t));
                Self::store(b, self.ir(*t), r, &dst_addr);
            }
        }
    }

    /// A pool handle check inline: the slot the handle's high word names is in range and holds
    /// the handle's generation, unquarantined and live; `ok` and the object's address result.
    fn emit_pool_check(
        &mut self,
        b: &mut Body<'a>,
        pv: Val<'a>,
        hv: Val<'a>,
        ok_addr: &Addr<'a>,
        ptr_addr: &Addr<'a>,
    ) {
        let h_shr = b.tmp();
        let slot = b.tmp();
        let h_gen = b.tmp();
        let len_ptr = b.tmp();
        let len = b.tmp();
        let in_bounds = b.tmp();
        let idx = b.label("pool.idx");
        let stale = b.label("pool.stale");
        let done = b.label("pool.done");
        ir!(b, "  {h_shr} = lshr i64 {hv}, 32");
        ir!(b, "  {slot} = trunc i64 {h_shr} to i32");
        ir!(b, "  {h_gen} = trunc i64 {hv} to i32");
        ir!(
            b,
            "  {len_ptr} = getelementptr inbounds %WeirPool, ptr {pv}, i32 0, i32 1"
        );
        ir!(b, "  {len} = load i32, ptr {len_ptr}, align 4");
        ir!(b, "  {in_bounds} = icmp ult i32 {slot}, {len}");
        self.has_branch_weights = true;
        ir!(
            b,
            "  br i1 {in_bounds}, label %{idx}, label %{stale}, !prof !1"
        );
        ir!(b, "{idx}:");
        let slots_ptr_addr = b.tmp();
        let slots_base = b.tmp();
        let slot_i64 = b.tmp();
        let entry_ptr = b.tmp();
        let gen_ptr = b.tmp();
        let q_ptr = b.tmp();
        let obj_ptr_addr = b.tmp();
        let s_gen = b.tmp();
        let s_q = b.tmp();
        let s_ptr = b.tmp();
        let gen_eq = b.tmp();
        let not_q = b.tmp();
        let non_null = b.tmp();
        let ok1 = b.tmp();
        let ok2 = b.tmp();
        let ok_i8 = b.tmp();
        ir!(
            b,
            "  {slots_ptr_addr} = getelementptr inbounds %WeirPool, ptr {pv}, i32 0, i32 0"
        );
        ir!(
            b,
            "  {slots_base} = load ptr, ptr {slots_ptr_addr}, align 8"
        );
        ir!(b, "  {slot_i64} = zext i32 {slot} to i64");
        ir!(
            b,
            "  {entry_ptr} = getelementptr inbounds %WeirPoolSlot, ptr {slots_base}, i64 {slot_i64}"
        );
        ir!(
            b,
            "  {gen_ptr} = getelementptr inbounds %WeirPoolSlot, ptr {entry_ptr}, i32 0, i32 0"
        );
        ir!(
            b,
            "  {q_ptr} = getelementptr inbounds %WeirPoolSlot, ptr {entry_ptr}, i32 0, i32 1"
        );
        ir!(
            b,
            "  {obj_ptr_addr} = getelementptr inbounds %WeirPoolSlot, ptr {entry_ptr}, i32 0, i32 2"
        );
        ir!(b, "  {s_gen} = load i32, ptr {gen_ptr}, align 4");
        ir!(b, "  {s_q} = load i32, ptr {q_ptr}, align 4");
        ir!(b, "  {s_ptr} = load ptr, ptr {obj_ptr_addr}, align 8");
        ir!(b, "  {gen_eq} = icmp eq i32 {s_gen}, {h_gen}");
        ir!(b, "  {not_q} = icmp eq i32 {s_q}, 0");
        ir!(b, "  {non_null} = icmp ne ptr {s_ptr}, null");
        ir!(b, "  {ok1} = and i1 {gen_eq}, {not_q}");
        ir!(b, "  {ok2} = and i1 {ok1}, {non_null}");
        ir!(b, "  {ok_i8} = zext i1 {ok2} to i8");
        Self::store(b, "i8", ok_i8, ok_addr);
        Self::store(b, "ptr", s_ptr, ptr_addr);
        ir!(b, "  br label %{done}");
        ir!(b, "{stale}:");
        Self::store(b, "i8", 0, ok_addr);
        Self::store(b, "ptr", "null", ptr_addr);
        ir!(b, "  br label %{done}");
        ir!(b, "{done}:");
    }

    fn emit_call(
        &mut self,
        b: &mut Body<'a>,
        dst: &Place,
        callee: &'a Callee,
        ret: RetShape,
        args: &'a [Operand],
    ) {
        if let Callee::Fn(sym) = callee
            && let Some(&f) = self.foreign.get(sym.as_str())
        {
            self.emit_c_call(b, dst, f, args);
            return;
        }
        let rty = self.ret_ty(dst.ty, ret.shape());
        let inline = rty.value.is_none();
        let (target, env) = match callee {
            Callee::Fn(func) => (Val::Fn(func), None),
            Callee::Closure(closure) => {
                let cv = self.emit_operand(b, closure);
                let fn_ptr = b.tmp();
                let env_ptr = b.tmp();
                let cty = self.ir(MirTy::Struct(LayoutId::CLOSURE));
                ir!(b, "  {fn_ptr} = extractvalue {cty} {cv}, 0");
                ir!(b, "  {env_ptr} = extractvalue {cty} {cv}, 1");
                (fn_ptr.into(), Some(env_ptr))
            }
        };
        let dst_addr = self.emit_place_addr(b, dst);
        debug_assert!(self.args.is_empty());
        if inline {
            let _ = write!(self.args, "ptr {}", dst_addr.ptr);
        }
        if let Some(e) = env {
            arg_sep(&mut self.args);
            let _ = write!(self.args, "ptr {e}");
        }
        // A Weir function's claims on its arguments and result (`claims.rs`).
        let g = match callee {
            Callee::Fn(func) => self.fn_index.get(func.as_str()).map(|&i| &self.prog.fns[i]),
            Callee::Closure(_) => None,
        };
        let mut vals = std::mem::take(&mut self.arg_vals);
        for (k, a) in args.iter().enumerate() {
            let range = g.map_or(RangeAttr::NONE, |g| self.param_range(g, k));
            vals.push(self.emit_call_arg(b, a, range));
        }
        let call_args = std::mem::take(&mut self.args);
        let (code, unw) = match ret {
            RetShape::Plain => (None, None),
            RetShape::Fallible { unw } => (None, Some(unw)),
            RetShape::WithBody { code, unw } => (Some(code), Some(unw)),
        };
        let r = b.tmp();
        let code = code.map(|l| (l, b.tmp()));
        let unw = unw.map(|l| (l, b.tmp()));
        let rr = match (g, ret) {
            (Some(g), RetShape::Plain) => self.result_range(g),
            _ => RangeAttr::NONE,
        };
        ir!(b, "  {r} = call{rr} {rty} {target}({call_args})");
        if let (Some(g), RetShape::Plain, false) = (g, ret, inline) {
            self.emit_result_claims(b, g, &r.into(), &vals);
        }
        vals.clear();
        self.arg_vals = vals;
        self.args = call_args;
        self.args.clear();
        if let Some((_, c)) = code {
            ir!(b, "  {c} = extractvalue {rty} {r}, 0");
        }
        if let Some((_, u)) = unw {
            ir!(
                b,
                "  {u} = extractvalue {rty} {r}, {}",
                usize::from(code.is_some())
            );
        }
        if let Some((l, c)) = code {
            let la = self.loc(b, l.0);
            Self::store(b, "i64", c, &la);
        }
        if let Some((l, u)) = unw {
            let la = self.loc(b, l.0);
            Self::store(b, "ptr", u, &la);
        }
        if !inline {
            match unw {
                None => Self::store(b, rty, r, &dst_addr),
                Some(_) => {
                    let v = b.tmp();
                    ir!(
                        b,
                        "  {v} = extractvalue {rty} {r}, {}",
                        1 + usize::from(code.is_some())
                    );
                    Self::store(b, self.ir(dst.ty), v, &dst_addr);
                }
            }
        }
    }

    /// A call of the C symbol a linked extern links (W-Link): a `void` result is `()`, and an
    /// `Option` of a pointer crosses as the pointer, null for `None`.
    fn emit_c_call(
        &mut self,
        b: &mut Body<'a>,
        dst: &Place,
        f: &'a ForeignDecl,
        args: &'a [Operand],
    ) {
        let dst_addr = self.emit_place_addr(b, dst);
        debug_assert!(self.args.is_empty());
        // Through a pointer, the first argument is what is called and no argument of it.
        let (through, args, params) = match (&f.sym, args) {
            (None, [p, rest @ ..]) => (Some(self.emit_operand(b, p)), rest, &f.params[1..]),
            _ => (None, args, &f.params[..]),
        };
        for (a, &pass) in args.iter().zip(params) {
            let CPass::Nullable(id) = pass else {
                let pass = self.pass(a.ty());
                self.emit_arg_as(b, a, pass, RangeAttr::NONE);
                continue;
            };
            let n = self.nullable_layout(id);
            let (ety, m) = (self.ir(MirTy::Struct(id)), n.member);
            let v = self.emit_operand(b, a);
            let (w, p) = (b.tmp(), b.tmp());
            ir!(b, "  {w} = extractvalue {ety} {v}, {m}, 0");
            ir!(b, "  {p} = inttoptr i64 {w} to ptr");
            let c = match n.tag {
                // A null niche's pointer is null for `None` already.
                None => p,
                Some(t) => {
                    let (tag, is_some, c) = (b.tmp(), b.tmp(), b.tmp());
                    ir!(b, "  {tag} = extractvalue {ety} {v}, 0");
                    ir!(b, "  {is_some} = icmp eq {} {tag}, {}", t.ty, t.some);
                    ir!(b, "  {c} = select i1 {is_some}, ptr {p}, ptr null");
                    c
                }
            };
            arg_sep(&mut self.args);
            let _ = write!(self.args, "ptr {c}");
        }
        let call_args = std::mem::take(&mut self.args);
        let target = through.unwrap_or_else(|| Val::Fn(f.sym.as_deref().unwrap_or_default()));
        match f.ret {
            CPass::Plain(MirTy::Unit) => {
                ir!(b, "  call void {target}({call_args})");
                Self::store(b, "i8", 0, &dst_addr);
            }
            // A C `bool` is 0 or 1 by the ABI; one that is not still leaves a Weir `Bool` that is.
            CPass::Plain(MirTy::Bool) => {
                let (r, nz, v) = (b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {r} = call i8 {target}({call_args})");
                ir!(b, "  {nz} = icmp ne i8 {r}, 0");
                ir!(b, "  {v} = zext i1 {nz} to i8");
                Self::store(b, "i8", v, &dst_addr);
            }
            CPass::Plain(t) => {
                let (r, ty) = (b.tmp(), self.ir(t));
                ir!(b, "  {r} = call {ty} {target}({call_args})");
                Self::store(b, ty, r, &dst_addr);
            }
            CPass::Nullable(id) => {
                let n = self.nullable_layout(id);
                let (ety, m) = (self.ir(MirTy::Struct(id)), n.member);
                let (p, w, v) = (b.tmp(), b.tmp(), b.tmp());
                ir!(b, "  {p} = call ptr {target}({call_args})");
                ir!(b, "  {w} = ptrtoint ptr {p} to i64");
                let v0: Val<'a> = match n.tag {
                    None => Val::Lit("zeroinitializer"),
                    Some(t) => {
                        let (null, tag, v0) = (b.tmp(), b.tmp(), b.tmp());
                        ir!(b, "  {null} = icmp eq ptr {p}, null");
                        let ty = t.ty;
                        ir!(
                            b,
                            "  {tag} = select i1 {null}, {ty} {}, {ty} {}",
                            t.none,
                            t.some
                        );
                        ir!(
                            b,
                            "  {v0} = insertvalue {ety} zeroinitializer, {ty} {tag}, 0"
                        );
                        v0.into()
                    }
                };
                ir!(b, "  {v} = insertvalue {ety} {v0}, i64 {w}, {m}, 0");
                Self::store(b, ety, v, &dst_addr);
            }
        }
        self.args = call_args;
        self.args.clear();
    }

    /// An `Option` of a pointer as its enum layout holds it.
    fn nullable_layout(&self, id: LayoutId) -> Nullable {
        let row = &self.layouts[id];
        let &LayoutKind::Enum {
            tag,
            payload_align,
            ref variants,
            ..
        } = &row.kind
        else {
            unreachable!("an `Option` is laid out as an enum")
        };
        debug_assert_eq!(payload_align, 8, "a pointer payload is word-aligned");
        let find = |name: &str| variants.iter().find(|v| v.name == name);
        let (Some(none), Some(some)) = (find("None"), find("Some")) else {
            unreachable!("`Option` has `None` and `Some`")
        };
        let member = past_tag(tag);
        let tag = match tag {
            Tag::Stored(s) => Some(NullableTag {
                ty: llvm_int_ty(s.int.int_ty()),
                none: row.tag_case(none),
                some: row.tag_case(some),
            }),
            Tag::Null { .. } => None,
            Tag::Implied => unreachable!("`Option` has two variants"),
        };
        Nullable { tag, member }
    }

    fn emit_term(&mut self, b: &mut Body<'a>, term: &'a Terminator) {
        let f = b.f;
        match term {
            Terminator::Goto(bb) => ir!(b, "  br label %{bb}"),
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
                hint,
            } => {
                let cty = cond.ty();
                let cv = self.emit_operand(b, cond);
                let t = b.tmp();
                match cty {
                    MirTy::Str | MirTy::Ptr => ir!(b, "  {t} = icmp ne ptr {cv}, null"),
                    ty => ir!(b, "  {t} = icmp ne {} {cv}, 0", self.ir(ty)),
                }
                let meta = match hint {
                    BranchHint::None => "",
                    BranchHint::ThenCold => {
                        self.has_branch_weights = true;
                        ", !prof !0"
                    }
                    BranchHint::ElseCold => {
                        self.has_branch_weights = true;
                        ", !prof !1"
                    }
                };
                ir!(b, "  br i1 {t}, label %{then_bb}, label %{else_bb}{meta}");
            }
            Terminator::Switch {
                discr,
                targets,
                otherwise,
            } => {
                let dt = discr.ty();
                let dv = self.emit_operand(b, discr);
                let _ = write!(b, "  switch {} {dv}, label %{otherwise} [", self.ir(dt));
                for (val, bb) in targets {
                    let _ = write!(b, " {} {val}, label %{bb}", self.ir(dt));
                }
                ir!(b, " ]");
            }
            Terminator::Return {
                exit_code: None,
                unw: None,
                val,
            } => {
                let rty = self.ret_ty(f.ret, FnShape::Plain);
                let vv = self.emit_result(b, val.as_ref());
                if let Some(v) = &vv {
                    self.emit_return_claims(b, v);
                }
                let vv = vv.unwrap_or(Val::Lit("zeroinitializer"));
                ir!(b, "  ret {rty} {vv}");
            }
            Terminator::Return {
                exit_code: None,
                unw: Some(u),
                val,
            } => {
                let uv = self.emit_operand(b, u);
                let rty = self.ret_ty(f.ret, FnShape::Fallible);
                let vv = self.emit_result(b, val.as_ref());
                let t1 = b.tmp();
                ir!(b, "  {t1} = insertvalue {rty} undef, ptr {uv}, 0");
                let t2 = insert_result(b, rty, t1, vv, 1);
                Self::emit_ret(b, rty, t2);
            }
            Terminator::Return {
                exit_code: Some(c),
                unw: Some(u),
                val,
            } => {
                let cv = self.emit_operand(b, c);
                let uv = self.emit_operand(b, u);
                let rty = self.ret_ty(f.ret, FnShape::WithBody);
                let vv = self.emit_result(b, val.as_ref());
                let t1 = b.tmp();
                let t2 = b.tmp();
                ir!(b, "  {t1} = insertvalue {rty} undef, i64 {cv}, 0");
                ir!(b, "  {t2} = insertvalue {rty} {t1}, ptr {uv}, 1");
                let t3 = insert_result(b, rty, t2, vv, 2);
                Self::emit_ret(b, rty, t3);
            }
            Terminator::Return {
                exit_code: Some(_),
                unw: None,
                ..
            } => unreachable!("a `with` body function's return carries its unwind"),
            Terminator::Halt(m) => self.emit_exit(b, RtFn::Halt, m),
            Terminator::Fatal { msg, at } => {
                let (mv, av) = (self.emit_operand(b, msg), self.emit_operand(b, at));
                self.call_rt(b, None, RtFn::Fatal, &[&mv, &av]);
                ir!(b, "  unreachable");
            }
            Terminator::FatalBounds { index, len, at } => {
                let iv = self.emit_operand(b, index);
                let nv = self.emit_operand(b, len);
                let av = self.emit_operand(b, at);
                self.call_rt(b, None, RtFn::FatalBounds, &[&iv, &nv, &av]);
                ir!(b, "  unreachable");
            }
            Terminator::FatalDetail { msg, ptr, len, at } => {
                let mv = self.emit_operand(b, msg);
                let pv = self.emit_operand(b, ptr);
                let nv = self.emit_operand(b, len);
                let av = self.emit_operand(b, at);
                self.call_rt(b, None, RtFn::FatalDetail, &[&mv, &pv, &nv, &av]);
                ir!(b, "  unreachable");
            }
            Terminator::Unwind(m) => self.emit_exit(b, RtFn::Unwind, m),
            Terminator::Unreachable => ir!(b, "  unreachable"),
            Terminator::Suspend { resume } => {
                let st = f.step.as_ref().expect("`suspend` in a step function");
                let k = *b.states.get(resume).expect("a resume");
                // A suspension that does not only pass on its callee's notes the frame it
                // starts at, which a drive resumes directly (`mir::Direct`).
                if st.notes && !st.forwards[k - 1] {
                    match st.direct {
                        Some(_) => {
                            ir!(b, "  store ptr %frame, ptr @{INNER_FRAME}, align 8");
                            ir!(
                                b,
                                "  store ptr @{}.direct, ptr @{INNER_STEP}, align 8",
                                f.name
                            );
                        }
                        None => ir!(b, "  store ptr null, ptr @{INNER_FRAME}, align 8"),
                    }
                }
                if !st.stateless {
                    ir!(
                        b,
                        "  store i32 {k}, ptr %frame, align {}",
                        self.state_align(st.frame)
                    );
                }
                let inner = self.ret_ty(f.ret, f.shape);
                ir!(b, "  ret {} {{ i8 1, {inner} undef }}", Stepped(inner));
            }
        }
    }

    /// A call of the `noreturn` runtime exit `rt` with message `m`.
    fn emit_exit(&mut self, b: &mut Body<'a>, rt: RtFn, m: &'a Operand) {
        let mv = self.emit_operand(b, m);
        self.call_rt(b, None, rt, &[&mv]);
        ir!(b, "  unreachable");
    }

    /// A call of `func` with `args`, each typed by its `rt.c` parameter (`RtFn::sig`); `dst`
    /// names the result.
    fn call_rt(
        &mut self,
        out: &mut impl fmt::Write,
        dst: Option<Tmp>,
        func: RtFn,
        args: &[&dyn Display],
    ) {
        let (ret, params) = func.sig();
        debug_assert_eq!(args.len(), params.len(), "`{}`'s arguments", func.name());
        let mut call_args = std::mem::take(&mut self.args);
        for (a, p) in args.iter().zip(params) {
            arg_sep(&mut call_args);
            let _ = write!(call_args, "{p} {a}");
        }
        self.runtime.insert(func);
        write_call(out, dst, ret, func.name(), &call_args);
        call_args.clear();
        self.args = call_args;
    }

    /// `ret` of a plain result `val : rty`; a step function wraps it with `suspended = 0`.
    fn emit_ret(b: &mut Body<'a>, rty: RetTy<'_>, val: Tmp) {
        if b.f.step.is_some() {
            let w = b.tmp();
            ir!(
                b,
                "  {w} = insertvalue {} {{ i8 0, {rty} undef }}, {rty} {val}, 1",
                Stepped(rty)
            );
            ir!(b, "  ret {} {w}", Stepped(rty));
        } else {
            ir!(b, "  ret {rty} {val}");
        }
    }

    /// The value a `Return` puts in its aggregate, or `None` for a `Bytes[n]`: that is block-moved
    /// through the out-pointer instead, and the aggregate has no slot for it. A return with no
    /// value (an unwind or a structured exit) puts a zero there and writes nothing to `%out`.
    fn emit_result(&mut self, b: &mut Body<'a>, val: Option<&'a Operand>) -> Option<Val<'a>> {
        let f = b.f;
        let inline = self.abi_pass(f.ret) == Pass::Mem;
        match val {
            Some(val) if inline => {
                let src = self.emit_bytes_addr(b, val);
                let n = self.copy_size(b, f.ret);
                self.emit_block_move(b, &Val::Lit("%out"), &src, n);
                None
            }
            None if inline => None,
            Some(val) => Some(self.emit_operand(b, val)),
            None => Some(Val::Lit(zero_val(f.ret))),
        }
    }
}

#[cfg(test)]
mod tests;
