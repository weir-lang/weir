//! The built-in methods (surface.md §10): the method names that spell a Core W built-in on a
//! receiver of a built-in type, by receiver type. Registration checks a `#[builtin]` method
//! against them (`builtin_methods`, S-Builtin) and a body's lowering dispatches on them
//! (`BodyLowerer::builtin_method`).

use crate::surface::lower::ity::ITy;
use crate::syntax::{
    AtomicOp, Builtin, BytesOp, ConvertOp, FloatOp, GenOp, IntTy, SimdOp, TyClass,
};

/// The built-ins a method call `x.m(…)` spells with `x` itself first (surface.md §10), by
/// method name: what `receiver_builtin` dispatches on and `builtin_methods` lists.
const RECEIVER_BUILTINS: [(&str, Builtin); 9] = [
    ("unwrap", Builtin::Unwrap),
    ("expect", Builtin::Expect),
    ("wrap", Builtin::Convert(ConvertOp::Wrap)),
    ("sat", Builtin::Convert(ConvertOp::Sat)),
    ("nearest", Builtin::Convert(ConvertOp::Nearest)),
    ("alloc_ref", Builtin::AllocRef),
    ("leak_ref", Builtin::LeakRef),
    ("gen_new", Builtin::Gen(GenOp::New)),
    ("free_node", Builtin::Gen(GenOp::Free)),
];

/// The built-in of `RECEIVER_BUILTINS` a method call `x.m(…)` spells, when the type of `x`
/// through every `&`, `base`, is one the built-in takes or is still open: an `Option` for
/// `unwrap` and `expect`, a number or a `char` for the conversions (which Core W judges: a
/// `char` takes none of them, R-Convert), an owner for the region built-ins.
/// On any other type `m` is that type's own method.
pub fn receiver_builtin(method: &str, base: &ITy) -> Option<Builtin> {
    let &(_, b) = RECEIVER_BUILTINS.iter().find(|(m, _)| *m == method)?;
    let takes = match b {
        Builtin::Unwrap | Builtin::Expect => matches!(base, ITy::Named(n, ..) if n == "Option"),
        Builtin::Convert(_) => {
            matches!(
                base,
                ITy::Int | ITy::Fixed(_) | ITy::Float(_) | ITy::Char | ITy::Simd(..)
            )
        }
        _ => matches!(base, ITy::Owner(..)),
    };
    (takes || matches!(base, ITy::Var(_) | ITy::Error | ITy::Never)).then_some(b)
}

/// The integer built-in a method call `x.m(…)` spells with its receiver first (surface.md §10),
/// by the built-in's own name: one typed over the fixed-width integers or the unsigned ones
/// (`Sig::t`), or a `checked_*` or `saturating_*` one, typed over `Int` too (decision 4305).
pub fn int_method(method: &str) -> Option<Builtin> {
    Builtin::from_name(method).filter(|&b| is_int_method(b))
}

/// Whether `b` is an integer method built-in (`int_method`).
fn is_int_method(b: Builtin) -> bool {
    b.spec()
        .sig
        .is_some_and(|s| matches!(s.t, TyClass::Fixed | TyClass::Unsigned))
        || int_receiver_method(b)
}

/// Whether integer method built-in `b` also takes an `Int` receiver: `checked_*` and
/// `saturating_*` (decision 4305).
pub fn int_receiver_method(b: Builtin) -> bool {
    matches!(
        b,
        Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem
            | Builtin::SaturatingAdd
            | Builtin::SaturatingSub
            | Builtin::SaturatingMul
    )
}

/// The float built-ins a method call on an `f32` or `f64` spells, with the receiver first
/// (systems.md §1.7).
const FLOAT_METHODS: [(&str, FloatOp); 11] = [
    ("abs", FloatOp::Abs),
    ("sqrt", FloatOp::Sqrt),
    ("floor", FloatOp::Floor),
    ("ceil", FloatOp::Ceil),
    ("trunc", FloatOp::Trunc),
    ("round", FloatOp::Round),
    ("mul_add", FloatOp::MulAdd),
    ("min", FloatOp::Min),
    ("max", FloatOp::Max),
    ("is_nan", FloatOp::IsNan),
    ("to_bits", FloatOp::ToBits),
];

pub fn float_method(method: &str) -> Option<FloatOp> {
    (FLOAT_METHODS.iter())
        .find(|(m, _)| *m == method)
        .map(|&(_, op)| op)
}

/// The byte built-ins a method of a `Str` (`true`) or of a byte view or byte array (`false`)
/// spells, with the receiver first. A byte view's `len` is its field and `copy_from_slice`
/// is `copy_bytes` (`lower_array_method`), as every slice's are; `get` is `std::slice`'s.
pub const BYTE_VIEW_METHODS: [(&str, bool, BytesOp); 7] = [
    ("len", true, BytesOp::StrLen),
    ("byte", true, BytesOp::StrByte),
    ("as_bytes", true, BytesOp::StrBytes),
    ("set", false, BytesOp::Put),
    ("put_str", false, BytesOp::PutStr),
    ("put_bytes", false, BytesOp::PutBytes),
    ("align_offset", false, BytesOp::AlignOffset),
];

/// The method of an `Atomic` (or a borrow of one) for atomic op `op`, with `&x` first
/// (`into_inner` takes `x` itself): the op's name without its `atomic_` prefix; `atomic(v)`
/// makes one and is no method.
fn atomic_method_name(op: AtomicOp) -> Option<&'static str> {
    (op != AtomicOp::New).then(|| op.name().strip_prefix("atomic_").unwrap_or(op.name()))
}

pub fn atomic_method(method: &str) -> Option<Builtin> {
    (AtomicOp::ALL.iter().copied())
        .find(|&op| atomic_method_name(op) == Some(method))
        .map(Builtin::Atomic)
}

/// The vector built-in each method spells on a `Simd` receiver (`true`: a `Mask` one), with the
/// receiver first: what `vector_method` dispatches on and `builtin_methods` lists.
const VECTOR_METHODS: [(bool, &str, SimdOp); 26] = [
    (false, "lane", SimdOp::Lane),
    (false, "with_lane", SimdOp::WithLane),
    (false, "simd_eq", SimdOp::Eq),
    (false, "simd_lt", SimdOp::Lt),
    (false, "simd_le", SimdOp::Le),
    (false, "simd_gt", SimdOp::Gt),
    (false, "simd_ge", SimdOp::Ge),
    (false, "reduce_add", SimdOp::ReduceAdd),
    (false, "reduce_wrapping_add", SimdOp::ReduceAdd),
    (false, "reduce_min", SimdOp::ReduceMin),
    (false, "reduce_max", SimdOp::ReduceMax),
    (false, "reduce_and", SimdOp::ReduceAnd),
    (false, "reduce_or", SimdOp::ReduceOr),
    (false, "reduce_xor", SimdOp::ReduceXor),
    (false, "reverse", SimdOp::Reverse),
    (false, "lookup16", SimdOp::Lookup16),
    (false, "madd", SimdOp::Madd),
    (false, "saturating_madd", SimdOp::SaturatingMadd),
    (false, "to_array", SimdOp::ToArray),
    (false, "bitcast", SimdOp::Bitcast),
    (true, "select", SimdOp::Select),
    (true, "any", SimdOp::Any),
    (true, "all", SimdOp::All),
    (true, "to_bits", SimdOp::Bits),
    (true, "first_set", SimdOp::First),
    (true, "count", SimdOp::Count),
];

/// The vector built-in method `m` spells on a `Simd` receiver (`mask`: a `Mask` one).
pub fn vector_method(m: &str, mask: bool) -> Option<SimdOp> {
    (VECTOR_METHODS.iter())
        .find(|&&(k, name, _)| k == mask && name == m)
        .map(|&(_, _, op)| op)
}

/// The comparison by which `max` or `min` picks the lanes of an integer vector's result
/// (`lower_lane_pick`); a float vector's are the float methods'.
pub fn lane_pick(m: &str) -> Option<SimdOp> {
    match m {
        "max" => Some(SimdOp::Gt),
        "min" => Some(SimdOp::Lt),
        _ => None,
    }
}

/// The built-in methods the surface finds on a receiver of the type named `head` (`Int`,
/// `u8`…`isize`, `f32`, `f64`, `char`, `Simd`, `Mask`, `Option`, `Arena`, `Tracked`, `Pool`,
/// `Str`, `[u8]`, `Atomic`, `Mutex`), from the tables `builtin_method` dispatches on: what a
/// `#[builtin]` method of an `impl` of `head` may declare (surface.md §3 "Built-in
/// declarations"). A name is listed where the surface finds it; Core W may still refuse the
/// receiver (`carryless_mul` on a signed integer, `gen_new` on an arena).
pub fn builtin_methods(head: &str) -> Vec<&'static str> {
    let receiver = |pick: fn(Builtin) -> bool| {
        (RECEIVER_BUILTINS.iter())
            .filter(move |&&(_, b)| pick(b))
            .map(|&(m, _)| m)
    };
    let convert = || receiver(|b| matches!(b, Builtin::Convert(_)));
    let ints = |all: bool| {
        (Builtin::all())
            .filter(move |&b| is_int_method(b) && (all || int_receiver_method(b)))
            .map(Builtin::name)
    };
    let floats = || FLOAT_METHODS.iter().map(|&(m, _)| m);
    let view = |on_str: bool| {
        (BYTE_VIEW_METHODS.iter())
            .filter(move |&&(_, s, _)| s == on_str)
            .map(|&(m, _, _)| m)
    };
    let vector = |mask: bool| {
        (VECTOR_METHODS.iter())
            .filter(move |&&(k, _, _)| k == mask)
            .map(|&(_, m, _)| m)
    };
    match head {
        "Int" => ints(false).chain(convert()).collect(),
        "f32" | "f64" => floats().chain(convert()).collect(),
        "Simd" => (vector(false)
            .chain(ints(true))
            .chain(floats())
            .chain(convert()))
        .collect(),
        "Mask" => vector(true).collect(),
        "Option" => receiver(|b| matches!(b, Builtin::Unwrap | Builtin::Expect)).collect(),
        "Arena" | "Tracked" | "Pool" => {
            receiver(|b| matches!(b, Builtin::AllocRef | Builtin::LeakRef | Builtin::Gen(_)))
                .collect()
        }
        "Str" => view(true).collect(),
        "[u8]" => view(false).collect(),
        "Atomic" => AtomicOp::ALL
            .iter()
            .filter_map(|&op| atomic_method_name(op))
            .collect(),
        "Mutex" => vec!["with_lock"],
        _ if IntTy::from_name(head).is_some() => ints(true).chain(convert()).collect(),
        _ => Vec::new(),
    }
}
