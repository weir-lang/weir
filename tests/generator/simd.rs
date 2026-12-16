//! Vectors (`Simd[n] T`, `Mask[n] T`; systems.md §18): vector-typed expressions at several
//! shapes over splats, `simd_with_lane` at literal lanes, lane-wise wrapping, saturating,
//! bitwise, bit-counting, byte-swapping, rotating, carry-less multiplying and float built-ins,
//! `simd_select` on comparison and `fis_nan` masks, `simd_reverse`, `simd_lookup16` in one table
//! or a table per 16 lanes, `simd_madd` of `i16` lanes into `i32` ones and
//! `simd_saturating_madd` of `u8` by `i8` lanes into `i16` ones, the round trip through
//! `simd_to_array` and `simd_from_array`, `simd_bitcast` from another lane type of the same
//! size, and lane-wise conversions between shapes of one lane count; vectors as
//! locals, `VS` fields, `VE` payloads, generic type arguments (`gen_id`, `Wrap`, `Pair`,
//! `Option`, `Result`), effect op parameters and results (`Vx`), helper parameters and results,
//! closure parameters and `match` arms; back to scalars by lanes at literal and proved indices
//! (a dominating `k < n`, or `mask_first`'s lane), reductions and the mask queries (`mask_count`
//! among them); scalar lanes from the bit built-ins and `select_unpredictable`; trapping
//! `add[p]` … `shr[p]` under a catching or the root's `Panic` (a shift by one amount or one per
//! lane), and `shl_proved`/`shr_proved` by one literal amount; `simd_load`/`simd_store` over
//! `Buf` views, proved under a dominating length condition (in place, in a counted loop, in
//! a helper over a `Slice` parameter) or `[p]`. Sloppy: the vector rejections of W-Type,
//! R-EntryFact, R-OverflowFact, R-PanicSite and R-Convert. Core W only, as floats are.

use super::float::{BINARY, UNARY};
use super::*;

/// A lane type: a fixed-width integer or a float.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Lane {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
}

const LANES: [Lane; 10] = [
    Lane::I8,
    Lane::U8,
    Lane::I16,
    Lane::U16,
    Lane::I32,
    Lane::U32,
    Lane::I64,
    Lane::U64,
    Lane::F32,
    Lane::F64,
];

impl Lane {
    fn name(self) -> &'static str {
        match self {
            Lane::I8 => "i8",
            Lane::U8 => "u8",
            Lane::I16 => "i16",
            Lane::U16 => "u16",
            Lane::I32 => "i32",
            Lane::U32 => "u32",
            Lane::I64 => "i64",
            Lane::U64 => "u64",
            Lane::F32 => "f32",
            Lane::F64 => "f64",
        }
    }

    fn bytes(self) -> u32 {
        match self {
            Lane::I8 | Lane::U8 => 1,
            Lane::I16 | Lane::U16 => 2,
            Lane::I32 | Lane::U32 | Lane::F32 => 4,
            Lane::I64 | Lane::U64 | Lane::F64 => 8,
        }
    }

    fn float(self) -> Option<Fl> {
        match self {
            Lane::F32 => Some(Fl::F32),
            Lane::F64 => Some(Fl::F64),
            _ => None,
        }
    }

    fn unsigned(self) -> bool {
        matches!(self, Lane::U8 | Lane::U16 | Lane::U32 | Lane::U64)
    }

    /// Literal digits of an integer lane: small values, and values near the narrow types'
    /// maxima that wrap, saturate or trap when added.
    fn lits(self) -> &'static [&'static str] {
        if self.unsigned() {
            &["0", "1", "2", "3", "7", "100", "127", "200", "255"]
        } else {
            &["0", "1", "2", "3", "7", "100", "127"]
        }
    }

    /// `from<self, d>` is lossless (R-Convert clause 2).
    fn widens_to(self, d: Lane) -> bool {
        match (self.float(), d.float()) {
            (None, None) => {
                (self.unsigned() == d.unsigned() && self.bytes() <= d.bytes())
                    || (self.unsigned() && !d.unsigned() && self.bytes() < d.bytes())
            }
            (None, Some(Fl::F32)) => self.bytes() <= 2,
            (None, Some(Fl::F64)) => self.bytes() <= 4,
            (Some(a), Some(b)) => a == b || (a == Fl::F32 && b == Fl::F64),
            (Some(_), None) => false,
        }
    }

    /// The lane-wise conversions from `self` to `d` that return a `d` (not `try_from`).
    fn convs(self, d: Lane) -> Vec<&'static str> {
        let mut v = Vec::new();
        if self.widens_to(d) {
            v.push("from");
        }
        if self.float().is_none() && d.float().is_none() {
            v.push("wrap");
        }
        if d.float().is_none() {
            v.push("sat");
        } else {
            v.push("nearest");
        }
        v
    }
}

impl std::fmt::Display for Lane {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// A vector type `Simd[n] lane` (`n` a power of two, at most 64 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Shape {
    lane: Lane,
    n: u32,
}

impl std::fmt::Display for Shape {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Simd[{}] {}", self.n, self.lane)
    }
}

impl Shape {
    /// Its `Mask` type.
    fn mask(self) -> String {
        format!("Mask[{}] {}", self.n, self.lane)
    }

    fn with_lane(self, lane: Lane) -> Shape {
        Shape { lane, n: self.n }
    }
}

const fn sh(lane: Lane, n: u32) -> Shape {
    Shape { lane, n }
}

/// The shapes vector code is drawn at, the first four twice as often.
const SHAPES: &[Shape] = &[
    sh(Lane::I32, 4),
    sh(Lane::U8, 16),
    sh(Lane::F64, 2),
    sh(Lane::U16, 8),
    sh(Lane::F32, 4),
    sh(Lane::I8, 8),
    sh(Lane::U32, 4),
    sh(Lane::I64, 2),
    sh(Lane::F32, 8),
    sh(Lane::U8, 64),
    sh(Lane::I16, 2),
    sh(Lane::U64, 1),
    sh(Lane::F64, 4),
    sh(Lane::I32, 16),
    sh(Lane::U8, 4),
];

/// `VS`'s fields and their shapes.
const VS_FIELDS: [(&str, Shape); 3] = [
    ("a", sh(Lane::I32, 4)),
    ("b", sh(Lane::U8, 16)),
    ("f", sh(Lane::F64, 2)),
];

/// The shape of `Vx.mix`'s vector.
const VX: Shape = sh(Lane::I32, 4);

/// Lane-wise (and scalar) integer built-ins of two operands; `carryless_mul`, last, takes
/// unsigned lanes only (`int_binary`).
const INT_BINARY: &[&str] = &[
    "+%",
    "-%",
    "*%",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "bit_and",
    "bit_or",
    "bit_xor",
    "rotate_left",
    "rotate_right",
    "carryless_mul",
];

/// `INT_BINARY`'s built-ins at lane type `l`.
fn int_binary(l: Lane) -> &'static [&'static str] {
    if l.unsigned() {
        INT_BINARY
    } else {
        &INT_BINARY[..INT_BINARY.len() - 1]
    }
}
/// Lane-wise (and scalar) integer built-ins of one operand.
const INT_UNARY: &[&str] = &[
    "bit_not",
    "count_ones",
    "leading_zeros",
    "trailing_zeros",
    "swap_bytes",
];
const CMPS: &[&str] = &["simd_eq", "simd_lt", "simd_le", "simd_gt", "simd_ge"];
const INT_REDUCE: &[&str] = &["add", "min", "max", "and", "or", "xor"];
const FLOAT_REDUCE: &[&str] = &["add", "min", "max"];

/// The names a helper or closure body may read in place of the generator's locals.
#[derive(Default)]
pub(super) struct Closed {
    vecs: Vec<(String, Shape)>,
    lanes: Vec<(String, Lane)>,
}

/// An `Int` of at most 8 bits from `code`, a value of lane type `l`.
fn small(l: Lane, code: &str) -> String {
    if l == Lane::I8 {
        format!("from<i8, Int>({code})")
    } else {
        format!("from<i8, Int>(sat<{l}, i8>({code}))")
    }
}

impl<S: Source> Gen<S> {
    /// An `Int` read of vector local `n` of shape `s`: its first lane, kept small.
    pub(super) fn vec_read(&self, s: Shape, n: &str) -> String {
        small(s.lane, &format!("simd_lane({n}, 0usize)"))
    }

    fn shape(&mut self) -> Shape {
        if self.chance(0.5) {
            self.rng.pick(&SHAPES[..4])
        } else {
            self.rng.pick(SHAPES)
        }
    }

    /// A shape with an integer lane.
    fn int_shape(&mut self) -> Shape {
        let s = self.shape();
        if s.lane.float().is_none() {
            s
        } else {
            sh(Lane::I32, 4)
        }
    }

    /// A shape with lane `l` (2, 4 or 8 lanes: at most 64 bytes for every lane type).
    fn shape_of(&mut self, l: Lane) -> Shape {
        sh(l, self.rng.pick(&[2, 4, 8]))
    }

    fn lane_lit(&mut self, l: Lane) -> String {
        match l.float() {
            Some(f) => self.float_lit(f, false),
            None => format!("{}{l}", self.rng.pick(l.lits())),
        }
    }

    /// A scalar of lane type `l`.
    fn lane_expr(&mut self, l: Lane, d: u32, cl: Option<&Closed>) -> Val {
        if let Some(c) = cl {
            let names: Vec<&str> = (c.lanes.iter())
                .filter(|(_, m)| *m == l)
                .map(|(n, _)| n.as_str())
                .collect();
            if !names.is_empty() && self.chance(0.6) {
                return Val::int(self.rng.pick(&names));
            }
            return Val::int(self.lane_lit(l));
        }
        if let Some(f) = l.float() {
            return self.float_expr(f, d, false);
        }
        let sub = d.saturating_sub(1);
        match self.rng.below(if d == 0 { 2 } else { 7 }) {
            0 => Val::int(self.lane_lit(l)),
            1 => {
                let a = self.simple_int();
                Val::int(format!("sat<Int, {l}>({})", a.code)).calling(a.calls)
            }
            2 => {
                let a = self.int(sub);
                Val::int(format!("wrap<Int, {l}>({})", a.code)).calling(a.calls)
            }
            3 => {
                let s = self.shape_of(l);
                let v = self.vec_expr(s, sub);
                let k = self.rng.below(s.n as usize);
                Val::int(format!("simd_lane({}, {k}usize)", v.code)).calling(v.calls)
            }
            4 => {
                let s = self.shape_of(l);
                let v = self.vec_expr(s, sub);
                let op = self.rng.pick(INT_REDUCE);
                Val::int(format!("simd_reduce_{op}({})", v.code)).calling(v.calls)
            }
            5 => self.lane_bits(l, sub),
            _ => {
                // Both operands evaluated, one kept (decision 3884).
                let c = self.cond();
                let a = self.lane_expr(l, sub, None);
                let b = self.lane_expr(l, sub, None);
                Val::int(format!(
                    "select_unpredictable({}, {}, {})",
                    c.code, a.code, b.code
                ))
                .calling(c.calls || a.calls || b.calls)
            }
        }
    }

    /// A bit built-in (decision 3882) at integer lane type `l`, of operands at depth `d`.
    fn lane_bits(&mut self, l: Lane, d: u32) -> Val {
        let a = self.lane_expr(l, d, None);
        if self.chance(0.3) {
            let n = self.lane_expr(l, d, None);
            let ops: &[&str] = if l.unsigned() {
                &["rotate_left", "rotate_right", "carryless_mul"]
            } else {
                &["rotate_left", "rotate_right"]
            };
            let op = self.rng.pick(ops);
            Val::int(format!("{op}({}, {})", a.code, n.code)).calling(a.calls || n.calls)
        } else {
            let op = self.rng.pick(&INT_UNARY[1..]);
            Val::int(format!("{op}({})", a.code)).calling(a.calls)
        }
    }

    /// An `Int` from a bit built-in at a fixed-width type `Int` holds exactly.
    pub(super) fn bits_int(&mut self, d: u32) -> Val {
        let l = self.rng.pick(&[
            Lane::I8,
            Lane::U8,
            Lane::I16,
            Lane::U16,
            Lane::I32,
            Lane::U32,
        ]);
        let v = self.lane_bits(l, d.saturating_sub(1));
        Val::int(format!("from<{l}, Int>({})", v.code)).calling(v.calls)
    }

    /// An expression of shape `s` over the generator's locals.
    pub(super) fn vec_expr(&mut self, s: Shape, d: u32) -> Val {
        self.vexpr(s, d, None)
    }

    /// An expression of shape `s`; under `cl` it reads only `cl`'s names (a helper's or
    /// closure's body).
    fn vexpr(&mut self, s: Shape, d: u32, cl: Option<&Closed>) -> Val {
        let n = if d == 0 { 3 } else { 14 };
        for _ in 0..4 {
            let choice = self.rng.below(n);
            if let Some(v) = self.vec_alt(s, d, cl, choice) {
                return v;
            }
        }
        self.splat(s, 0, cl)
    }

    fn splat(&mut self, s: Shape, d: u32, cl: Option<&Closed>) -> Val {
        let x = self.lane_expr(s.lane, d, cl);
        Val::int(format!("simd_splat<{s}>({})", x.code)).calling(x.calls)
    }

    fn vec_alt(&mut self, s: Shape, d: u32, cl: Option<&Closed>, choice: usize) -> Option<Val> {
        let sub = d.saturating_sub(1);
        let fl = s.lane.float();
        Some(match choice {
            0 => self.splat(s, sub, cl),
            1 => match cl {
                Some(c) => {
                    let names: Vec<&str> = (c.vecs.iter())
                        .filter(|(_, t)| *t == s)
                        .map(|(n, _)| n.as_str())
                        .collect();
                    if names.is_empty() {
                        return None;
                    }
                    Val::int(self.rng.pick(&names))
                }
                None => {
                    let x = self.pick_ty(Ty::Vec(s))?;
                    Val::int(self.use_var(x))
                }
            },
            2 => {
                let a = self.vexpr(s, sub, cl);
                let k = self.rng.below(s.n as usize);
                let x = self.lane_expr(s.lane, sub, cl);
                Val::int(format!("simd_with_lane({}, {k}usize, {})", a.code, x.code))
                    .calling(a.calls || x.calls)
            }
            3 | 4 => {
                let a = self.vexpr(s, sub, cl);
                let b = self.vexpr(s, sub, cl);
                let code = match fl {
                    Some(_) => format!("{}({}, {})", self.rng.pick(BINARY), a.code, b.code),
                    None => match self.rng.pick(int_binary(s.lane)) {
                        op @ ("+%" | "-%" | "*%") => format!("({} {op} {})", a.code, b.code),
                        op => format!("{op}({}, {})", a.code, b.code),
                    },
                };
                Val::int(code).calling(a.calls || b.calls)
            }
            5 => {
                let a = self.vexpr(s, sub, cl);
                // A proved shift by one literal amount within the lane's width.
                if fl.is_none() && self.chance(0.3) {
                    let op = self.rng.pick(&["shl_proved", "shr_proved"]);
                    let k = self.rng.below(s.lane.bytes() as usize * 8);
                    let l = s.lane;
                    return Some(Val::int(format!("{op}({}, {k}{l})", a.code)).calling(a.calls));
                }
                let op = if fl.is_some() {
                    self.rng.pick(UNARY)
                } else {
                    self.rng.pick(INT_UNARY)
                };
                Val::int(format!("{op}({})", a.code)).calling(a.calls)
            }
            6 => {
                let m = self.mask_expr(s, sub, cl);
                let a = self.vexpr(s, sub, cl);
                let b = self.vexpr(s, sub, cl);
                Val::int(format!("simd_select({}, {}, {})", m.code, a.code, b.code))
                    .calling(m.calls || a.calls || b.calls)
            }
            7 => {
                // Pairs of narrower lanes multiplied and added into one lane: `i16` pairs into
                // `i32`, a `u8` pair by an `i8` pair into `i16`.
                let pairs = match s.lane {
                    Lane::I32 => Some((Lane::I16, Lane::I16, "simd_madd")),
                    Lane::I16 => Some((Lane::U8, Lane::I8, "simd_saturating_madd")),
                    _ => None,
                };
                if let Some((x, y, op)) = pairs
                    && self.chance(0.3)
                {
                    let a = self.vexpr(sh(x, 2 * s.n), sub, cl);
                    let b = self.vexpr(sh(y, 2 * s.n), sub, cl);
                    let code = format!("{op}({}, {})", a.code, b.code);
                    return Some(Val::int(code).calling(a.calls || b.calls));
                }
                let a = self.vexpr(s, sub, cl);
                // A byte vector of 16 lanes or more looked up in a 16-byte table or in one of
                // its own lane count (a table per 16 lanes); any vector through an array and
                // back.
                if s.lane == Lane::U8 && s.n >= 16 && self.chance(0.3) {
                    let lanes = if self.chance(0.5) { 16 } else { s.n };
                    let t = self.vexpr(sh(Lane::U8, lanes), sub, cl);
                    return Some(
                        Val::int(format!("simd_lookup16({}, {})", a.code, t.code))
                            .calling(a.calls || t.calls),
                    );
                }
                if self.chance(0.2) {
                    let code = format!("simd_from_array(simd_to_array({}))", a.code);
                    return Some(Val::int(code).calling(a.calls));
                }
                Val::int(format!("simd_reverse({})", a.code)).calling(a.calls)
            }
            8 => {
                // The same bytes read at another lane type (`simd_bitcast`).
                let size = s.lane.bytes() * s.n;
                if self.chance(0.25) {
                    let fits: Vec<Lane> = (LANES.iter().copied())
                        .filter(|a| a.bytes() <= size)
                        .collect();
                    let a = self.rng.pick(&fits);
                    let src = sh(a, size / a.bytes());
                    let v = self.vexpr(src, sub, cl);
                    return Some(
                        Val::int(format!("simd_bitcast<{s}>({})", v.code)).calling(v.calls),
                    );
                }
                let froms: Vec<Lane> = (LANES.iter().copied())
                    .filter(|&a| a != s.lane && a.bytes() * s.n <= 64)
                    .collect();
                let a = self.rng.pick(&froms);
                let conv = self.rng.pick(&a.convs(s.lane));
                let src = s.with_lane(a);
                let v = self.vexpr(src, sub, cl);
                Val::int(format!("{conv}<{src}, {s}>({})", v.code)).calling(v.calls)
            }
            9 if fl.is_some() => {
                let a = self.vexpr(s, sub, cl);
                let b = self.vexpr(s, sub, cl);
                let c = self.vexpr(s, sub, cl);
                Val::int(format!("fmul_add({}, {}, {})", a.code, b.code, c.code))
                    .calling(a.calls || b.calls || c.calls)
            }
            9 => {
                let a = self.vexpr(s, sub, cl);
                let x = self.lane_expr(s.lane, sub, cl);
                Val::int(format!("bit_xor({}, simd_splat<{s}>({}))", a.code, x.code))
                    .calling(a.calls || x.calls)
            }
            _ if cl.is_some() => return None,
            10 => {
                let c = self.cond();
                let a = self.vec_expr(s, sub);
                let b = self.vec_expr(s, sub);
                Val::int(format!(
                    "if {} {{ {} }} else {{ {} }}",
                    c.code, a.code, b.code
                ))
                .calling(c.calls || a.calls || b.calls)
            }
            11 => {
                self.need("gen_id");
                let a = self.vec_expr(s, sub);
                Val::int(format!("gen_id<{s}>({})", a.code)).calling(a.calls)
            }
            12 => {
                let (f, _) = VS_FIELDS.iter().find(|(_, t)| *t == s)?;
                let x = self.pick_ty(Ty::VS)?;
                Val::int(format!("{}.{f}", self.use_var(x)))
            }
            _ => {
                // A trapping lane-wise sum on the root's (or a visible) `Panic`, of small
                // lanes unless sloppy enough to overflow.
                if fl.is_some() || !self.chance(0.5) {
                    return None;
                }
                let p = self.cap(CapK::Panic)?;
                let op = self.rng.pick(&["add", "sub", "mul"]);
                let a = self.vec_expr(s, sub);
                let b = if self.chance(0.8) {
                    let k = if s.lane.unsigned() && op == "sub" {
                        "0"
                    } else {
                        "1"
                    };
                    format!("simd_splat<{s}>({k}{})", s.lane)
                } else {
                    self.vec_expr(s, sub).code
                };
                Val::int(format!("{op}[{p}]({}, {b})", a.code)).calling(true)
            }
        })
    }

    /// A `Mask` of shape `s`: a lane comparison, or `fis_nan` of a float vector.
    fn mask_expr(&mut self, s: Shape, d: u32, cl: Option<&Closed>) -> Val {
        let a = self.vexpr(s, d, cl);
        if s.lane.float().is_some() && self.chance(0.2) {
            return Val::int(format!("fis_nan({})", a.code)).calling(a.calls);
        }
        let b = self.vexpr(s, d, cl);
        let op = self.rng.pick(CMPS);
        Val::int(format!("{op}({}, {})", a.code, b.code)).calling(a.calls || b.calls)
    }

    /// `simd_reduce_*` of a vector of shape `s`.
    fn reduce(&mut self, s: Shape, v: &str) -> String {
        let op = if s.lane.float().is_some() {
            self.rng.pick(FLOAT_REDUCE)
        } else {
            self.rng.pick(INT_REDUCE)
        };
        format!("simd_reduce_{op}({v})")
    }

    /// An `Int` from vectors, kept small: a reduction, a lane at a literal or proved index,
    /// or a mask query.
    pub(super) fn vec_int(&mut self, d: u32) -> Val {
        let s = self.shape();
        let sub = d.saturating_sub(1);
        match self.rng.below(7) {
            0 => {
                let v = self.vec_expr(s, sub);
                let r = self.reduce(s, &v.code);
                Val::int(small(s.lane, &r)).calling(v.calls)
            }
            1 => {
                let v = self.vec_expr(s, sub);
                let k = self.rng.below(s.n as usize);
                Val::int(small(s.lane, &format!("simd_lane({}, {k}usize)", v.code)))
                    .calling(v.calls)
            }
            2 => {
                let m = self.mask_expr(s, sub, None);
                let q = self.rng.pick(&["mask_any", "mask_all"]);
                Val::int(format!("if {q}({}) {{ 1 }} else {{ 0 }}", m.code)).calling(m.calls)
            }
            3 => {
                let m = self.mask_expr(s, sub, None);
                Val::int(format!(
                    "from<u8, Int>(wrap<u64, u8>(mask_bits({})))",
                    m.code
                ))
                .calling(m.calls)
            }
            4 => {
                let m = self.mask_expr(s, sub, None);
                Val::int(format!("wrap<usize, Int>(mask_count({}))", m.code)).calling(m.calls)
            }
            5 => {
                let m = self.mask_expr(s, sub, None);
                let y = self.fresh("vk");
                Val::int(format!(
                    "match mask_first({}) {{ Some({y}) => sat<usize, Int>({y}), None => 0 }}",
                    m.code
                ))
                .calling(m.calls)
            }
            _ => {
                // A lane at an index a dominating comparison proves in range.
                let v = self.vec_expr(s, sub);
                let i = self.simple_int();
                let k = self.fresh("vk");
                let x = self.fresh("vx");
                let n = s.n;
                Val::int(format!(
                    "{{ let {x} = {}; let {k} = sat<Int, usize>({}); if {k} < {n}usize {{ {} }} else {{ 0 }} }}",
                    v.code,
                    i.code,
                    small(s.lane, &format!("simd_lane({x}, {k})"))
                ))
                .calling(v.calls || i.calls)
            }
        }
    }

    /// A `VS` value: a copy of a local, or a literal.
    pub(super) fn vs_value(&mut self, d: u32) -> Val {
        self.need("VS");
        if self.chance(0.3)
            && let Some(x) = self.pick_ty(Ty::VS)
        {
            return Val::int(self.use_var(x));
        }
        let mut calls = false;
        let mut fields = Vec::new();
        for (f, s) in VS_FIELDS {
            let v = self.vec_expr(s, d);
            calls |= v.calls;
            fields.push(format!("{f}: {}", v.code));
        }
        Val::int(format!("VS {{ {} }}", fields.join(", "))).calling(calls)
    }

    /// `let` of a vector local, annotated or not.
    fn let_vec(&mut self, out: &mut Vec<String>, s: Shape, v: Val, ann: bool) -> usize {
        let v = self.guarded(v);
        let name = self.let_name("v");
        let ann = if ann { format!(": {s}") } else { String::new() };
        out.push(format!("let {name}{ann} = {};", v.code));
        self.declare(name, Ty::Vec(s), Deps::new())
    }

    /// One vector statement; sloppy, a vector rejection (`simd_ill`).
    pub(super) fn simd_stmt(&mut self, out: &mut Vec<String>) {
        if self.chance(self.sloppy) {
            return self.simd_ill(out);
        }
        let d = 2;
        match self.rng.below(16) {
            0..=2 => {
                let s = self.shape();
                let ann = self.chance(0.4);
                let v = self.vec_expr(s, d);
                self.let_vec(out, s, v, ann);
            }
            3 => self.vs_stmt(out, d),
            4 => self.vec_helper(out, d),
            5 => self.vec_closure(out, d),
            6 => self.vec_match(out, d),
            7 => self.vec_trap(out, d),
            8 | 9 => self.vec_mem(out, d),
            10 => self.vec_loop(out),
            11 => {
                let v = self.vec_int(d);
                let v = self.guarded(v);
                self.let_val(out, Ty::Int, v, 0.0);
            }
            12 => self.vec_generic(out, d),
            13 => self.vec_effect(out, d),
            14 => self.vec_lane_proved(out, d),
            _ => self.vec_mask_flow(out, d),
        }
    }

    /// A `VS` local: built, a field written, read back as a vector or by `vs_sum`.
    fn vs_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let v = self.vs_value(d - 1);
        let v = self.guarded(v);
        let p = self.let_name("vp");
        out.push(format!("let {p} = {};", v.code));
        if self.chance(0.4) {
            let (f, s) = self.rng.pick(&VS_FIELDS);
            let x = self.vec_expr(s, d - 1);
            out.push(format!("{p}.{f} = {};", self.guarded(x).code));
        }
        let id = self.declare(p, Ty::VS, Deps::new());
        if self.chance(0.5) {
            self.need("vs_sum");
            let n = self.use_var(id);
            self.let_val(out, Ty::Int, Val::int(format!("vs_sum(&{n})")), 0.0);
        } else {
            let (f, s) = self.rng.pick(&VS_FIELDS);
            let n = self.use_var(id);
            let x = self.vec_expr(s, d - 1);
            let v = Val::int(format!(
                "simd_select({}({n}.{f}, {}), {n}.{f}, {})",
                self.rng.pick(CMPS),
                x.code,
                x.code
            ))
            .calling(x.calls);
            self.let_vec(out, s, v, false);
        }
    }

    /// A helper taking and returning vectors, called with the generator's vectors.
    fn vec_helper(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.shape();
        let l = s.lane;
        let h = self.fresh("vh");
        let cl = Closed {
            vecs: vec![("v".into(), s), ("w".into(), s)],
            lanes: vec![("x".into(), l)],
        };
        let body = self.vexpr(s, 2, Some(&cl));
        let (ret, tail) = if self.chance(0.3) {
            ("Int".to_string(), small(l, &self.reduce(s, &body.code)))
        } else {
            (s.to_string(), body.code)
        };
        self.items.push(format!(
            "fn {h}(v: {s}, w: {s}, x: {l}) -> {ret} {{ {tail} }}"
        ));
        let a = self.vec_expr(s, d - 1);
        let b = self.vec_expr(s, d - 1);
        let x = self.lane_expr(l, d - 1, None);
        let v = Val::int(format!("{h}({}, {}, {})", a.code, b.code, x.code)).calling(true);
        if ret == "Int" {
            let v = self.guarded(v);
            self.let_val(out, Ty::Int, v, 0.0);
        } else {
            self.let_vec(out, s, v, false);
        }
    }

    /// A closure over a vector parameter, a lane parameter and copies of vector locals.
    fn vec_closure(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.shape();
        let l = s.lane;
        let (c, a, b) = (self.fresh("vc"), self.fresh("va"), self.fresh("vb"));
        let mut cl = Closed {
            vecs: vec![(a.clone(), s)],
            lanes: vec![(b.clone(), l)],
        };
        if let Some(x) = self.pick_ty(Ty::Vec(s)) {
            let n = self.use_var(x);
            cl.vecs.push((n, s));
        }
        let body = self.vexpr(s, 2, Some(&cl));
        out.push(format!(
            "let {c} = |{a}: {s}, {b}: {l}| -> {s} {{ {} }};",
            body.code
        ));
        let x = self.vec_expr(s, d - 1);
        let y = self.lane_expr(l, d - 1, None);
        let v = Val::int(format!("{c}({}, {})", x.code, y.code)).calling(true);
        self.let_vec(out, s, v, false);
    }

    /// Vectors out of `match` arms: a lane-wise `try_from`'s `Option`, `mask_first`'s lane
    /// as a proved index, `VE` payloads.
    fn vec_match(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(3) {
            0 => {
                let s = self.shape();
                let froms: Vec<Lane> = (LANES.iter().copied())
                    .filter(|&a| a.bytes() * s.n <= 64)
                    .filter(|&a| a.float().is_none() || s.lane.float().is_none())
                    .collect();
                let src = s.with_lane(self.rng.pick(&froms));
                let v = self.vec_expr(src, d - 1);
                let v = self.guarded(v);
                let (o, z) = (self.fresh("vo"), self.fresh("vz"));
                out.push(format!("let {o} = try_from<{src}, {s}>({});", v.code));
                let dflt = self.splat(s, 0, None);
                let v = Val::int(format!(
                    "match {o} {{ Some({z}) => {z}, None => {} }}",
                    dflt.code
                ));
                self.let_vec(out, s, v, true);
            }
            1 => {
                let s = self.shape();
                let a = self.vec_expr(s, d - 1);
                let a = self.guarded(a);
                let x = self.let_name("vx");
                out.push(format!("let {x} = {};", a.code));
                let id = self.declare(x.clone(), Ty::Vec(s), Deps::new());
                let m = self.mask_expr(s, d - 1, None);
                let y = self.lane_expr(s.lane, d - 1, None);
                let k = self.fresh("vk");
                let n = s.n;
                let x = self.use_var(id);
                let v = Val::int(format!(
                    "match mask_first({}) {{ Some({k}) => if {k} < {n}usize {{ simd_with_lane({x}, {k}, {}) }} else {{ {x} }}, None => simd_reverse({x}) }}",
                    m.code, y.code
                ))
                .calling(m.calls || y.calls);
                self.let_vec(out, s, v, false);
            }
            _ => {
                self.need("VE");
                let e = self.fresh("ve");
                let (vi, vf) = (sh(Lane::I32, 4), sh(Lane::F32, 4));
                let init = match self.rng.below(3) {
                    0 => format!("VInt({})", self.vec_expr(vi, d - 1).code),
                    1 => format!("VFl({})", self.vec_expr(vf, d - 1).code),
                    _ => "VNone".to_string(),
                };
                out.push(format!("let {e} = {init};"));
                let (y, z) = (self.fresh("vy"), self.fresh("vz"));
                if self.chance(0.6) {
                    let v = format!(
                        "match {e} {{ VInt({y}) => nearest<{vi}, {vf}>({y}), VFl({z}) => {z}, VNone => simd_splat<{vf}>(0.5) }}"
                    );
                    let ann = self.chance(0.5);
                    self.let_vec(out, vf, Val::int(v), ann);
                } else {
                    self.bind_int(
                        out,
                        "vm",
                        format!(
                            "match &{e} {{ VInt({y}) => {}, VFl({z}) => if mask_any(fis_nan(*{z})) {{ 1 }} else {{ 2 }}, VNone => 0 }}",
                            small(Lane::I32, &format!("simd_reduce_max(*{y})"))
                        ),
                    );
                }
            }
        }
    }

    /// Trapping lane-wise arithmetic and shifts, under a catching `Panic` handler or the
    /// root's.
    fn vec_trap(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.int_shape();
        let l = s.lane;
        let op = self.rng.pick(&["add", "sub", "mul", "shl", "shr"]);
        let a = self.vec_expr(s, d - 1);
        let b = if matches!(op, "shl" | "shr") {
            // Amounts within `0..bits`, or one past it: one for every lane, or one per lane.
            let bits = l.bytes() * 8;
            let k = self.rng.pick(&[0, 1, 3, bits - 1, bits]);
            if self.chance(0.4) {
                format!("{k}{l}")
            } else {
                let mut v = format!("simd_splat<{s}>({k}{l})");
                if self.chance(0.4) {
                    let j = self.rng.below(s.n as usize);
                    let k = self.rng.pick(&[2, bits + 1]);
                    v = format!("simd_with_lane({v}, {j}usize, {k}{l})");
                }
                v
            }
        } else {
            self.vec_expr(s, d - 1).code
        };
        let g = self.guard();
        if self.chance(0.6) {
            let h = self.fresh("CatchV");
            let p = self.fresh("p");
            self.catch_panic(&h, "vtrap", &format!("simd_splat<{s}>(0{l})"));
            let v = Val::int(format!(
                "with {p} = {h} {{ {op}[{p}]({}, {b}) }}{g}",
                a.code
            ));
            self.let_vec(out, s, v, false);
        } else {
            let Some(pn) = self.cap(CapK::Panic) else {
                return;
            };
            // Not to halt every run: shifts by in-range amounts only.
            let b = match op {
                "shl" | "shr" if self.chance(0.5) => format!("1{l}"),
                "shl" | "shr" => format!("simd_splat<{s}>(1{l})"),
                _ => b,
            };
            let v = Val::int(format!("{op}[{pn}]({}, {b}){g}", a.code));
            self.let_vec(out, s, v, false);
        }
    }

    /// `simd_load`/`simd_store` over a view of a `Buf` of lanes: proved by a dominating
    /// length condition (in place, in a counted loop, or in a helper over a `Slice`
    /// parameter), or `[p]` on a catching or the root's `Panic`.
    fn vec_mem(&mut self, out: &mut Vec<String>, d: u32) {
        if self.chance(0.3) {
            return self.vec_window(out, d);
        }
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            let s = self.shape();
            let v = self.vec_expr(s, d);
            self.let_vec(out, s, v, false);
            return;
        };
        let s = self.shape();
        let (l, n) = (s.lane, s.n);
        let fill = self.rng.pick(&[n / 2, n, n + 1, 2 * n, 2 * n + 3]);
        let view = self.rng.pick(&[fill, n, fill / 2 + 1]);
        let (b, i, w, v) = (
            self.fresh("vb"),
            self.fresh("i"),
            self.fresh("vw"),
            self.fresh("vl"),
        );
        let elem = match l.float() {
            Some(f) => format!("nearest<Int, {f}>({i})"),
            None => format!("wrap<Int, {l}>({i} *% 37)"),
        };
        out.push(format!("let {b} = buf_with_capacity<{l}>[{al}]({n}usize);"));
        out.push(format!(
            "for {i} in 0..{fill} {{ buf_push<{l}>[{al}](&mut {b}, {elem}) }};"
        ));
        // The index: a literal, or a local (a fact names locals and literals, not calls).
        let (j, jlet) = if self.chance(0.6) {
            (
                format!("{}usize", self.rng.below(n as usize + 2)),
                String::new(),
            )
        } else {
            let jn = self.fresh("vj");
            let i = self.simple_int().code;
            (jn.clone(), format!("let {jn} = sat<Int, usize>({i}); "))
        };
        let cl = Closed {
            vecs: vec![(v.clone(), s)],
            lanes: Vec::new(),
        };
        let red = small(l, &self.reduce(s, &v));
        let fits = format!("{n}usize <= {w}.len");
        let body = match self.rng.below(5) {
            0 | 1 => {
                // Proved: `j <= len - n` under `n <= len`.
                let upd = self.vexpr(s, 1, Some(&cl)).code;
                format!(
                    "let {w} = buf_slice_mut<{l}>(&mut {b}, 0usize, {view}usize); if {fits} {{ if {j} <= sub_proved({w}.len, {n}usize) {{ let {v} = simd_load<{s}>(&*{w}, {j}); simd_store(&mut *{w}, {j}, {upd}); {red} }} else {{ 0 }} }} else {{ 0 }}"
                )
            }
            2 => {
                // A counted loop whose condition proves each load.
                let (acc, k) = (self.fresh("vacc"), self.fresh("k"));
                let add = match l.float() {
                    Some(_) => format!("fadd({acc}, simd_load<{s}>({w}, {k}))"),
                    None => format!("{acc} +% simd_load<{s}>({w}, {k})"),
                };
                let zero = self.lane_lit(l);
                let red = small(l, &self.reduce(s, &acc));
                format!(
                    "let {w} = buf_slice<{l}>(&{b}, 0usize, {view}usize); if {fits} {{ let {acc} = simd_splat<{s}>({zero}); let {k} = 0usize; loop {{ if {k} <= sub_proved({w}.len, {n}usize) {{ {acc} = {add}; {k} = {k} +% {n}usize }} else {{ break }} }}; {red} }} else {{ 0 }}"
                )
            }
            3 => {
                // A helper over a `Slice` parameter proves its own load (and store).
                let h = self.fresh("vsl");
                let (mt, view_fn, arg) = if self.chance(0.5) {
                    ("&mut ", "buf_slice_mut", format!("&mut {b}"))
                } else {
                    ("&", "buf_slice", format!("&{b}"))
                };
                let store = if mt == "&mut " {
                    let upd = self.vexpr(s, 1, Some(&cl)).code;
                    format!("simd_store(&mut *s, i, {upd}); ")
                } else {
                    String::new()
                };
                let src = if mt == "&mut " { "&*s" } else { "s" };
                self.items.push(format!(
                    "fn {h}(s: {mt}Slice {l}, i: usize) -> Int {{ if {n}usize <= s.len {{ if i <= sub_proved(s.len, {n}usize) {{ let {v} = simd_load<{s}>({src}, i); {store}{red} }} else {{ 0 }} }} else {{ 0 }} }}"
                ));
                format!("let {w} = {view_fn}<{l}>({arg}, 0usize, {view}usize); {h}({w}, {j})")
            }
            _ => {
                // `[p]`: panics past the view's end.
                let upd = self.vexpr(s, 1, Some(&cl)).code;
                let ops = |p: &str| {
                    format!(
                        "let {v} = simd_load<{s}>[{p}](&*{w}, {j}); simd_store[{p}](&mut *{w}, {j}, {upd}); {red}"
                    )
                };
                let inner = match self.cap(CapK::Panic) {
                    Some(pn) if self.chance(0.3) => ops(&pn),
                    _ => {
                        let h = self.fresh("CatchL");
                        let p = self.fresh("p");
                        self.catch_panic(&h, "vload", "0");
                        format!("with {p} = {h} {{ {} }}", ops(&p))
                    }
                };
                format!("let {w} = buf_slice_mut<{l}>(&mut {b}, 0usize, {view}usize); {inner}")
            }
        };
        let code = format!("if {view}usize <= {b}.len {{ {jlet}{body} }} else {{ 0 }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
        out.push(format!("destroy[{fr}] {b};"));
    }

    /// `store_le`/`store_be` of a vector into a `Array[k] u8` and `load_le`/`load_be` of it back,
    /// each order drawn (systems.md §18.7): proved at a constant offset inside the bytes, or
    /// `[p]` on a catching `Panic` at one that may pass the end.
    fn vec_window(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.shape();
        let size = s.n * s.lane.bytes();
        let k = self.rng.pick(&[size, size + 3, 2 * size]);
        let proved = self.chance(0.5);
        let past = if proved { 1 } else { 3 };
        let j = format!("{}usize", self.rng.below((k - size) as usize + past));
        let (c, v) = (self.fresh("wb"), self.fresh("wl"));
        let x = self.vec_expr(s, d - 1);
        let x = self.guarded(x).code;
        let red = small(s.lane, &self.reduce(s, &v));
        let (so, lo) = (self.rng.pick(&["le", "be"]), self.rng.pick(&["le", "be"]));
        out.push(format!("let {c}: Array[{k}] u8 = array_repeat(0u8, {k});"));
        let ops = |p: &str| {
            format!(
                "store_{so}{p}(array_view_mut(&mut {c}), {j}, {x}); let {v} = load_{lo}<{s}>{p}(array_view(&{c}), {j}); {red}"
            )
        };
        let code = if proved {
            format!("{{ {} }}", ops(""))
        } else {
            let h = self.fresh("CatchW");
            let p = self.fresh("p");
            self.catch_panic(&h, "vwindow", "0");
            format!("with {p} = {h} {{ {} }}", ops(&format!("[{p}]")))
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// An accumulator vector over a counted loop.
    fn vec_loop(&mut self, out: &mut Vec<String>) {
        let s = self.shape();
        let l = s.lane;
        let acc = self.fresh("vs");
        let i = self.fresh("i");
        let x = self.lane_lit(l);
        let k = 1 + self.rng.below(4);
        let lane = match l.float() {
            Some(f) => format!("nearest<Int, {f}>({i})"),
            None => format!("wrap<Int, {l}>({i})"),
        };
        let step = format!("simd_splat<{s}>({lane})");
        let upd = match l.float() {
            Some(_) => format!("{}({acc}, {step})", self.rng.pick(BINARY)),
            None => match self.rng.pick(int_binary(l)) {
                op @ ("+%" | "-%" | "*%") => format!("{acc} {op} {step}"),
                op => format!("{op}({acc}, {step})"),
            },
        };
        out.push(format!("let {acc}: {s} = simd_splat<{s}>({x});"));
        out.push(format!("for {i} in 0..{k} {{ {acc} = {upd} }};"));
        self.declare(acc, Ty::Vec(s), Deps::new());
    }

    /// Generic structs, functions and enums at vector type arguments.
    fn vec_generic(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.shape();
        let l = s.lane;
        let a = self.vec_expr(s, d - 1);
        let a = self.guarded(a);
        match self.rng.below(3) {
            0 => {
                self.need("Wrap");
                self.need("gen_id");
                let w = self.fresh("vw");
                out.push(format!(
                    "let {w} = Wrap<{s}> {{ v: gen_id<{s}>({}) }};",
                    a.code
                ));
                self.let_vec(out, s, Val::int(format!("{w}.v")), false);
            }
            1 => {
                self.need("Pair");
                let x = self.lane_expr(l, d - 1, None);
                let x = self.guarded(x);
                let q = self.fresh("vq");
                out.push(format!(
                    "let {q} = Pair<{s}, {l}> {{ a: {}, b: {} }};",
                    a.code, x.code
                ));
                let k = self.rng.below(s.n as usize);
                let v = Val::int(format!("simd_with_lane({q}.a, {k}usize, {q}.b)"));
                self.let_vec(out, s, v, false);
            }
            _ => {
                let o = self.fresh("vo");
                let y = self.fresh("vy");
                let dflt = self.splat(s, 0, None).code;
                let v = if self.chance(0.5) {
                    let init = if self.chance(0.75) {
                        format!("Some<{s}>({})", a.code)
                    } else {
                        format!("None<{s}>")
                    };
                    out.push(format!("let {o} = {init};"));
                    format!("match {o} {{ Some({y}) => {y}, None => {dflt} }}")
                } else {
                    let init = if self.chance(0.7) {
                        format!("Ok<{s}, Str>({})", a.code)
                    } else {
                        format!("Err<{s}, Str>(\"e\")")
                    };
                    out.push(format!("let {o} = {init};"));
                    format!("match {o} {{ Ok({y}) => {y}, Err(_) => {dflt} }}")
                };
                self.let_vec(out, s, Val::int(v), true);
            }
        }
    }

    /// A vector op parameter and result (`Vx.mix`).
    fn vec_effect(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("VxH");
        let a = self.vec_expr(VX, d - 1);
        let k = self.lane_expr(VX.lane, d - 1, None);
        let m = self.fresh("vm");
        let g = self.guard();
        let v = Val::int(format!(
            "with {m} = VxH {{ {m}.mix({}, {}) }}{g}",
            a.code, k.code
        ));
        self.let_vec(out, VX, v, false);
    }

    /// `simd_lane`/`simd_with_lane` at a `usize` local a dominating `k < n` proves in range.
    fn vec_lane_proved(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.shape();
        let a = self.vec_expr(s, d - 1);
        let a = self.guarded(a);
        let x = self.let_name("vx");
        out.push(format!("let {x} = {};", a.code));
        let id = self.declare(x, Ty::Vec(s), Deps::new());
        let i = self.int(d - 1);
        let i = self.guarded(i);
        let k = self.fresh("vk");
        out.push(format!("let {k} = sat<Int, usize>({});", i.code));
        let x = self.use_var(id);
        let n = s.n;
        if self.chance(0.5) {
            let y = self.lane_expr(s.lane, d - 1, None);
            let v = Val::int(format!(
                "if {k} < {n}usize {{ simd_with_lane({x}, {k}, {}) }} else {{ {x} }}",
                y.code
            ))
            .calling(y.calls);
            self.let_vec(out, s, v, false);
        } else {
            let lane = small(s.lane, &format!("simd_lane({x}, {k})"));
            self.bind_int(
                out,
                "vl",
                format!("if {k} < {n}usize {{ {lane} }} else {{ 0 }}"),
            );
        }
    }

    /// Masks as locals: compared, combined by `simd_select`, queried.
    fn vec_mask_flow(&mut self, out: &mut Vec<String>, d: u32) {
        let s = self.shape();
        let m = self.mask_expr(s, d - 1, None);
        let m = self.guarded(m);
        let mn = self.fresh("vmask");
        let ann = if self.chance(0.4) {
            format!(": {}", s.mask())
        } else {
            String::new()
        };
        out.push(format!("let {mn}{ann} = {};", m.code));
        let a = self.vec_expr(s, d - 1);
        let b = self.vec_expr(s, d - 1);
        let v = Val::int(format!("simd_select({mn}, {}, {})", a.code, b.code))
            .calling(a.calls || b.calls);
        self.let_vec(out, s, v, false);
        let q = match self.rng.below(5) {
            0 => format!("if mask_any({mn}) {{ 1 }} else {{ 0 }}"),
            1 => format!("if mask_all({mn}) {{ 1 }} else {{ 2 }}"),
            2 => format!("from<u8, Int>(wrap<u64, u8>(mask_bits({mn})))"),
            3 => format!("wrap<usize, Int>(mask_count({mn}))"),
            _ => {
                let y = self.fresh("vk");
                format!("match mask_first({mn}) {{ Some({y}) => sat<usize, Int>({y}), None => 0 }}")
            }
        };
        self.bind_int(out, "vq", q);
    }

    /// A vector rejection: W-Type (a lane count not a power of two or over 64 bytes, a
    /// comparison operator, `div`, `checked_*`, a float built-in on integer lanes or a bitwise
    /// reduction on float lanes, a select on another shape's mask, mixed shapes, a lane of
    /// another type, a bit built-in on `Int` or float lanes, a rotation by another lane type,
    /// `mask_count` of a vector, `carryless_mul` of signed lanes, `simd_lookup16` of `i32`
    /// lanes, `simd_madd` of `i32` lanes, `simd_from_array` of three elements, a proved shift by
    /// a vector, `simd_bitcast` to another size), R-EntryFact (a lane index past the last, a
    /// load no fact proves),
    /// R-OverflowFact (a proved shift by the lane width), R-PanicSite (a trapping built-in
    /// without `[p]`) or R-Convert (a lossy `from`, or lane counts that differ).
    fn simd_ill(&mut self, out: &mut Vec<String>) {
        let x = self.fresh("vz");
        let v = "simd_splat<Simd[4] i32>(1i32)";
        let e = match self.rng.below(26) {
            0 => format!("let {x} = simd_lane({v}, 4usize);"),
            1 => format!("let {x} = simd_splat<Simd[3] i32>(1i32);"),
            2 => format!("let {x}: Simd[16] f64 = simd_splat<Simd[16] f64>(1.0);"),
            3 => format!("let {x} = if {v} < {v} {{ 1 }} else {{ 0 }};"),
            4 => match self.cap(CapK::Panic) {
                Some(pn) => format!("let {x} = div[{pn}]({v}, {v});"),
                None => format!("let {x} = rem({v}, {v});"),
            },
            5 => format!(
                "let {x} = simd_select(simd_eq(simd_splat<Simd[2] f64>(1.0), simd_splat<Simd[2] f64>(1.0)), {v}, {v});"
            ),
            6 => format!("let {x} = add({v}, {v});"),
            7 => format!("let {x} = from<Simd[4] i32, Simd[4] i16>({v});"),
            8 => {
                format!("let {x} = from<Simd[4] i16, Simd[8] i32>(simd_splat<Simd[4] i16>(1i16));")
            }
            9 => format!("let {x} = checked_add({v}, {v});"),
            10 => format!("let {x} = fsqrt({v});"),
            11 => format!("let {x} = {v} +% simd_splat<Simd[8] i32>(1i32);"),
            12 => format!("let {x} = simd_with_lane({v}, 0usize, 1u8);"),
            13 => format!("let {x} = simd_reduce_and(simd_splat<Simd[2] f64>(1.0));"),
            14 => {
                let op = self.rng.pick(&INT_UNARY[1..]);
                let a = self.simple_int().code;
                format!("let {x} = {op}({a});")
            }
            15 => format!("let {x} = count_ones(simd_splat<Simd[2] f64>(1.0));"),
            16 => format!("let {x} = rotate_left({v}, simd_splat<Simd[4] u32>(1u32));"),
            17 => format!("let {x} = mask_count({v});"),
            18 => format!("let {x} = carryless_mul({v}, {v});"),
            19 => format!("let {x} = simd_lookup16({v}, simd_splat<Simd[16] u8>(1u8));"),
            20 => format!("let {x} = simd_from_array([1u8, 2u8, 3u8]);"),
            21 => format!("let {x} = shr_proved({v}, 32i32);"),
            22 => format!("let {x} = shl_proved({v}, {v});"),
            23 => format!("let {x} = simd_bitcast<Simd[2] i32>({v});"),
            24 => format!("let {x} = simd_madd({v}, {v});"),
            _ => match self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) {
                Some((al, fr)) => {
                    let (b, w) = (self.fresh("vb"), self.fresh("vw"));
                    format!(
                        "let {b} = buf_with_capacity<i32>[{al}](4usize); let {x} = {{ let {w} = buf_slice_mut<i32>(&mut {b}, 0usize, 0usize); simd_reduce_add(simd_load<Simd[4] i32>(&*{w}, 0usize)) }}; destroy[{fr}] {b};"
                    )
                }
                None => format!("let {x} = {v} == {v};"),
            },
        };
        out.push(e);
    }
}
