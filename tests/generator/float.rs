//! Floats (`f32`, `f64`; systems.md §1.7): float-typed expressions over literals, float locals,
//! `FP` fields, `const`s and conversions from integers and the other float type, with every
//! float built-in; comparisons and `fis_nan` where a `Bool` is wanted; integers back out of
//! floats by `sat`, `try_from` and `fto_bits`; floats as struct fields (`FP`), enum payloads
//! (`FE`), generic type arguments (`Option`, `Result`, `Wrap`, `Pair`, `gen_id`, `Ord<f64>`),
//! effect op parameters and results, closure parameters and `const` items. Sloppy: the float
//! rejections of R-Convert and W-Type. Core W only: Kernel W has no float (`kernel.rs` never
//! writes one).

use super::*;

/// A float type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Fl {
    F32,
    F64,
}

impl Fl {
    pub(super) fn name(self) -> &'static str {
        match self {
            Fl::F32 => "f32",
            Fl::F64 => "f64",
        }
    }

    /// The unsigned integer type of its bits (`fto_bits`, `ffrom_bits`).
    fn bits(self) -> &'static str {
        match self {
            Fl::F32 => "u32",
            Fl::F64 => "u64",
        }
    }

    /// The `const` type of a value of this float type.
    fn kty(self) -> KTy {
        match self {
            Fl::F32 => KTy::F32,
            Fl::F64 => KTy::F64,
        }
    }

    /// The integer types `from` converts into it exactly (at most 16 bits into `f32`, 32 into
    /// `f64`).
    fn exact_ints(self) -> &'static [&'static str] {
        match self {
            Fl::F32 => &["i8", "u8", "i16", "u16"],
            Fl::F64 => &["i8", "u8", "i16", "u16", "i32", "u32"],
        }
    }
}

impl std::fmt::Display for Fl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// Literal digits both float types hold: decimals no binary float is (`0.1`), an `f32`
/// rounding-once case, `f32::MAX`, values an `f32` flushes to zero or a subnormal.
const LITS: &[&str] = &[
    "0.0",
    "0.1",
    "0.5",
    "1.0",
    "1.5",
    "2.0",
    "7.5",
    "2.5e-3",
    "1e9",
    "1e-300",
    "1e-45",
    "3.4028235e38",
    "16777217.0",
    "1.0000000596046448",
    "0.30000000000000004",
    "123456.789",
];

/// Literal digits only an `f64` holds (an `f32` rounds them to infinity: W-Type).
const F64_LITS: &[&str] = &["1e300", "1.7976931348623157e308", "4.9e-324"];

/// Bits of `1.0`, `-0.0`, NaN, `+inf` and the smallest subnormal.
const F32_BITS: &[&str] = &[
    "1065353216u32",
    "2147483648u32",
    "2143289344u32",
    "2139095040u32",
    "1u32",
];
const F64_BITS: &[&str] = &[
    "4607182418800017408u64",
    "9223372036854775808u64",
    "9221120237041090560u64",
    "9218868437227405312u64",
    "1u64",
];

pub(super) const BINARY: &[&str] = &["fadd", "fsub", "fmul", "fdiv", "frem", "fmin", "fmax"];
pub(super) const UNARY: &[&str] = &[
    "fneg", "fabs", "fsqrt", "ffloor", "fceil", "ftrunc", "fround",
];
const CMPS: &[&str] = &["<", "<=", ">", ">=", "=="];

impl<S: Source> Gen<S> {
    fn fl(&mut self) -> Fl {
        if self.chance(0.4) { Fl::F32 } else { Fl::F64 }
    }

    /// A literal of type `f`: suffixed where the context does not fix the type (`typed`) and an
    /// unsuffixed one would be `f64`, otherwise now and then.
    pub(super) fn float_lit(&mut self, f: Fl, typed: bool) -> String {
        let extra = if f == Fl::F64 { F64_LITS.len() } else { 0 };
        let i = self.rng.below(LITS.len() + extra);
        let digits = LITS
            .get(i)
            .copied()
            .unwrap_or_else(|| F64_LITS[i - LITS.len()]);
        if (!typed && f == Fl::F32) || self.chance(0.2) {
            format!("{digits}{f}")
        } else {
            digits.to_string()
        }
    }

    /// An expression of type `f`. `typed`: the context expects `f`, so an unsuffixed literal
    /// in first position takes it; else the expression types itself.
    pub(super) fn float_expr(&mut self, f: Fl, d: u32, typed: bool) -> Val {
        let n = if d == 0 { 5 } else { 13 };
        for _ in 0..4 {
            let choice = self.rng.below(n);
            if let Some(v) = self.float_alt(f, d, typed, choice) {
                return v;
            }
        }
        Val::int(self.float_lit(f, typed))
    }

    fn float_alt(&mut self, f: Fl, d: u32, typed: bool, choice: usize) -> Option<Val> {
        let sub = d.saturating_sub(1);
        Some(match choice {
            0 => Val::int(self.float_lit(f, typed)),
            1 => {
                let x = self.pick_ty(Ty::Flt(f))?;
                Val::int(self.use_var(x))
            }
            2 => {
                let x = self.pick_ty(Ty::FP)?;
                Val::int(format!("{}.{}", self.use_var(x), fp_field(f)))
            }
            3 => {
                if self.chance(0.25) {
                    let (c, _, _) = self.const_ref(KTy::FP, 1);
                    Val::int(format!("{c}.{}", fp_field(f)))
                } else {
                    Val::int(self.const_ref(f.kty(), 1).0)
                }
            }
            4 => self.float_from_int(f, d),
            5 | 6 => {
                let op = self.rng.pick(BINARY);
                let a = self.float_expr(f, sub, typed);
                let b = self.float_expr(f, sub, true);
                Val::int(format!("{op}({}, {})", a.code, b.code)).calling(a.calls || b.calls)
            }
            7 => {
                let op = self.rng.pick(UNARY);
                let a = self.float_expr(f, sub, typed);
                Val::int(format!("{op}({})", a.code)).calling(a.calls)
            }
            8 => {
                let a = self.float_expr(f, sub, typed);
                let b = self.float_expr(f, sub, true);
                let c = self.float_expr(f, sub, true);
                Val::int(format!("fmul_add({}, {}, {})", a.code, b.code, c.code))
                    .calling(a.calls || b.calls || c.calls)
            }
            9 => {
                let (o, conv) = match f {
                    Fl::F64 => (Fl::F32, "from<f32, f64>"),
                    Fl::F32 => (Fl::F64, "nearest<f64, f32>"),
                };
                let a = self.float_expr(o, sub, true);
                Val::int(format!("{conv}({})", a.code)).calling(a.calls)
            }
            10 => {
                self.need("gen_id");
                let a = self.float_expr(f, sub, true);
                Val::int(format!("gen_id<{f}>({})", a.code)).calling(a.calls)
            }
            12 => {
                // Both operands evaluated, one kept (decision 3884); the first types the second.
                let c = self.cond();
                let a = self.float_expr(f, sub, typed);
                let b = self.float_expr(f, sub, true);
                Val::int(format!(
                    "select_unpredictable({}, {}, {})",
                    c.code, a.code, b.code
                ))
                .calling(c.calls || a.calls || b.calls)
            }
            _ if typed => {
                let c = self.cond();
                let a = self.float_expr(f, sub, true);
                let b = self.float_expr(f, sub, true);
                Val::int(format!(
                    "if {} {{ {} }} else {{ {} }}",
                    c.code, a.code, b.code
                ))
                .calling(c.calls || a.calls || b.calls)
            }
            _ => {
                // `fto_bits` expects no float type: its operand types itself.
                let a = self.float_expr(f, sub, false);
                Val::int(format!("ffrom_bits<{f}>(fto_bits({}))", a.code)).calling(a.calls)
            }
        })
    }

    /// A float of type `f` from an integer: `nearest` from `Int`, `from` an exactly converting
    /// type, or bits.
    fn float_from_int(&mut self, f: Fl, d: u32) -> Val {
        let choice = self.rng.below(4);
        if choice == 2 {
            let bits = self
                .rng
                .pick(if f == Fl::F32 { F32_BITS } else { F64_BITS });
            return Val::int(format!("ffrom_bits<{f}>({bits})"));
        }
        let a = if d == 0 {
            self.simple_int()
        } else {
            self.int(d - 1)
        };
        let code = match choice {
            0 => format!("nearest<Int, {f}>({})", a.code),
            1 => {
                let it = self.rng.pick(f.exact_ints());
                let narrow = self.rng.pick(&["sat", "wrap"]);
                format!("from<{it}, {f}>({narrow}<Int, {it}>({}))", a.code)
            }
            _ => format!("ffrom_bits<{f}>(wrap<Int, {}>({}))", f.bits(), a.code),
        };
        Val::int(code).calling(a.calls)
    }

    /// A parenthesised `Bool` over floats (safe in an `if` condition): an IEEE comparison, or
    /// `fis_nan`.
    pub(super) fn float_bool(&mut self, d: u32) -> Val {
        let f = self.fl();
        if self.chance(0.2) {
            let a = self.float_expr(f, d, false);
            return Val::int(format!("fis_nan({})", a.code)).calling(a.calls);
        }
        // The first operand types the second, never the other way.
        let a = self.float_expr(f, d, false);
        let b = self.float_expr(f, d, true);
        let op = self.rng.pick(CMPS);
        Val::int(format!("({} {op} {})", a.code, b.code)).calling(a.calls || b.calls)
    }

    /// An `Int` from floats, kept small: `sat` into a narrow type, `try_from`, a comparison, a
    /// byte of the bits.
    pub(super) fn float_int(&mut self, d: u32) -> Val {
        let f = self.fl();
        let sub = d.saturating_sub(1);
        match self.rng.below(5) {
            0 | 1 => {
                let it = self.rng.pick(&["i8", "u8", "i16"]);
                let a = self.float_expr(f, sub, true);
                Val::int(format!("from<{it}, Int>(sat<{f}, {it}>({}))", a.code)).calling(a.calls)
            }
            2 => {
                let b = self.float_bool(sub);
                Val::int(format!("if {} {{ 1 }} else {{ 0 }}", b.code)).calling(b.calls)
            }
            3 => {
                let a = self.float_expr(f, sub, true);
                let y = self.fresh("fy");
                Val::int(format!(
                    "match try_from<{f}, u8>({}) {{ Some({y}) => from<u8, Int>({y}), None => 0 }}",
                    a.code
                ))
                .calling(a.calls)
            }
            _ => {
                let a = self.float_expr(f, sub, false);
                Val::int(format!(
                    "from<u8, Int>(wrap<{}, u8>(fto_bits({})))",
                    f.bits(),
                    a.code
                ))
                .calling(a.calls)
            }
        }
    }

    /// An `FP { x: f64, y: f32 }` value: a copy of a local or `const`, or a literal.
    pub(super) fn fp_value(&mut self, d: u32) -> Val {
        self.need("FP");
        if self.chance(0.3)
            && let Some(x) = self.pick_ty(Ty::FP)
        {
            return Val::int(self.use_var(x));
        }
        if self.chance(0.15) {
            return Val::int(self.const_ref(KTy::FP, 1).0);
        }
        let x = self.float_expr(Fl::F64, d, true);
        let y = self.float_expr(Fl::F32, d, true);
        Val::int(format!("FP {{ x: {}, y: {} }}", x.code, y.code)).calling(x.calls || y.calls)
    }

    /// `let` of a float local, annotated (the initialiser then relies on the type) or not.
    fn let_float(&mut self, out: &mut Vec<String>, f: Fl, v: Val, ann: bool) -> usize {
        let v = self.guarded(v);
        let name = self.let_name("f");
        let ann = if ann { format!(": {f}") } else { String::new() };
        out.push(format!("let {name}{ann} = {};", v.code));
        self.declare(name, Ty::Flt(f), Deps::new())
    }

    /// One float statement; sloppy, a float rejection (`float_ill`).
    pub(super) fn float_stmt(&mut self, out: &mut Vec<String>) {
        if self.chance(self.sloppy) {
            return self.float_ill(out);
        }
        let d = 2;
        match self.rng.below(13) {
            0..=2 => {
                let f = self.fl();
                let ann = self.chance(0.5);
                let v = self.float_expr(f, d, ann);
                self.let_float(out, f, v, ann);
            }
            3 => {
                let v = self.fp_value(d - 1);
                let v = self.guarded(v);
                let p = self.let_name("p");
                out.push(format!("let {p} = {};", v.code));
                if self.chance(0.4) {
                    let y = self.float_expr(Fl::F32, d - 1, true);
                    out.push(format!("{p}.y = {};", self.guarded(y).code));
                }
                let id = self.declare(p.clone(), Ty::FP, Deps::new());
                if self.chance(0.5) {
                    self.need("fp_len");
                    let n = self.use_var(id);
                    let v = Val::int(format!("fp_len(&{n})"));
                    self.let_float(out, Fl::F64, v, false);
                }
            }
            4 => self.float_enum(out, d),
            5 => self.float_option(out, d),
            6 => {
                // Generic structs and functions at float type arguments.
                self.need("Wrap");
                self.need("Pair");
                self.need("gen_id");
                let f = self.fl();
                let a = self.float_expr(f, d - 1, true);
                let w = self.fresh("fw");
                out.push(format!(
                    "let {w} = Wrap<{f}> {{ v: gen_id<{f}>({}) }};",
                    self.guarded(a).code
                ));
                let b = self.float_expr(Fl::F32, d - 1, true);
                let q = self.fresh("fq");
                let (at, bt) = (f.name(), Fl::F32.name());
                out.push(format!(
                    "let {q} = Pair<{at}, {bt}> {{ a: {w}.v, b: {} }};",
                    self.guarded(b).code
                ));
                let (g, v) = if self.chance(0.5) {
                    (f, format!("{q}.a"))
                } else {
                    (Fl::F32, format!("{q}.b"))
                };
                self.let_float(out, g, Val::int(v), false);
            }
            7 => {
                // `Ord<f64>`: a generic effect at a float type, `&f64` op parameters.
                self.need("FOrd");
                self.need("gen_ord");
                let a = self.float_expr(Fl::F64, d - 1, false);
                let b = self.float_expr(Fl::F64, d - 1, true);
                let (x, y, o) = (self.fresh("fa"), self.fresh("fb"), self.fresh("ford"));
                out.push(format!("let {x} = {};", self.guarded(a).code));
                out.push(format!("let {y}: f64 = {};", self.guarded(b).code));
                let g = self.guard();
                self.bind_int(
                    out,
                    "fo",
                    format!("with {o} = FOrd {{ gen_ord<f64>[{o}](&{x}, &{y}) }}{g}"),
                );
            }
            8 => {
                // Float op parameters and result.
                self.need("FmH");
                let a = self.float_expr(Fl::F64, d - 1, true);
                let k = self.float_expr(Fl::F32, d - 1, true);
                let m = self.fresh("fm");
                let g = self.guard();
                let v = Val::int(format!(
                    "with {m} = FmH {{ {m}.scale({}, {}) }}{g}",
                    a.code, k.code
                ));
                self.let_float(out, Fl::F64, v, false);
            }
            9 => {
                // A closure over float parameters.
                let (c, a, b) = (self.fresh("fc"), self.fresh("fa"), self.fresh("fb"));
                let lit = self.float_lit(Fl::F64, true);
                let body = match self.rng.below(3) {
                    0 => format!("fmul_add({a}, from<f32, f64>({b}), {lit})"),
                    1 => format!("fmax({a}, fneg(from<f32, f64>({b})))"),
                    _ => format!("fsqrt(fabs(fsub({a}, {lit})))"),
                };
                out.push(format!(
                    "let {c} = |{a}: f64, {b}: f32| -> f64 {{ {body} }};"
                ));
                let a = self.float_expr(Fl::F64, d - 1, true);
                let b = self.float_expr(Fl::F32, d - 1, true);
                let v =
                    Val::int(format!("{c}({}, {})", a.code, b.code)).calling(a.calls || b.calls);
                self.let_float(out, Fl::F64, v, false);
            }
            10 => {
                // A sum over a counted loop.
                let f = self.fl();
                let s = self.fresh("fs");
                let i = self.fresh("i");
                let lit = self.float_lit(f, true);
                let n = 1 + self.rng.below(4);
                let op = self.rng.pick(BINARY);
                out.push(format!("let {s}: {f} = {lit};"));
                out.push(format!(
                    "for {i} in 0..{n} {{ {s} = {op}({s}, nearest<Int, {f}>({i})) }};"
                ));
                self.declare(s, Ty::Flt(f), Deps::new());
            }
            _ => {
                // Integers out of floats and floats out of integers that may not fit.
                let f = self.fl();
                let v = match self.rng.below(3) {
                    0 => {
                        let a = self.int(d - 1);
                        let y = self.fresh("fy");
                        Val::int(format!(
                            "match try_from<Int, {f}>({}) {{ Some({y}) => sat<{f}, Int>({y}), None => 0 }}",
                            a.code
                        ))
                        .calling(a.calls)
                    }
                    1 => {
                        let a = self.float_expr(f, d - 1, false);
                        let b = self.float_expr(f, d - 1, true);
                        // `!=`: `!(a == b)`, which holds on NaN.
                        Val::int(format!(
                            "if ({} == {}) {{ 0 }} else {{ 1 }}",
                            a.code, b.code
                        ))
                        .calling(a.calls || b.calls)
                    }
                    _ => self.float_int(d),
                };
                let v = self.guarded(v);
                self.let_val(out, Ty::Int, v, 0.0);
            }
        }
    }

    /// `FE` payloads: built, matched by value and through `&`, and read by `fe_val`.
    fn float_enum(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("FE");
        let e = self.fresh("fe");
        let init = match self.rng.below(3) {
            0 => format!("FSome({})", self.float_expr(Fl::F64, d - 1, true).code),
            1 => {
                let y = self.float_expr(Fl::F32, d - 1, true);
                let n = self.simple_int();
                format!("FPair({}, {})", y.code, n.code)
            }
            _ => "FNone".to_string(),
        };
        out.push(format!("let {e} = {init};"));
        match self.rng.below(3) {
            0 => {
                self.need("fe_val");
                self.let_float(out, Fl::F64, Val::int(format!("fe_val({e})")), false);
            }
            1 => {
                let (x, y) = (self.fresh("fx"), self.fresh("fy"));
                let v = format!(
                    "match {e} {{ FSome({x}) => {x}, FPair({y}, _) => from<f32, f64>({y}), FNone => 0.5 }}"
                );
                self.let_float(out, Fl::F64, Val::int(v), true);
            }
            _ => {
                let x = self.fresh("fx");
                self.bind_int(
                    out,
                    "fm",
                    format!(
                        "match &{e} {{ FPair({x}, _) => if fis_nan(*{x}) {{ 1 }} else {{ 2 }}, FSome(_) | FNone => 0 }}"
                    ),
                );
            }
        }
    }

    /// `Option<f>` and `Result<f, Str>`, matched under an annotation that types the literal arm.
    fn float_option(&mut self, out: &mut Vec<String>, d: u32) {
        let f = self.fl();
        let o = self.fresh("fo");
        let y = self.fresh("fy");
        let dflt = self.float_lit(f, true);
        let a = self.float_expr(f, d - 1, true);
        let a = self.guarded(a);
        let v = if self.chance(0.5) {
            let init = if self.chance(0.75) {
                format!("Some<{f}>({})", a.code)
            } else {
                format!("None<{f}>")
            };
            out.push(format!("let {o} = {init};"));
            format!("match {o} {{ Some({y}) => {y}, None => {dflt} }}")
        } else {
            let init = if self.chance(0.7) {
                format!("Ok<{f}, Str>({})", a.code)
            } else {
                format!("Err<{f}, Str>(\"e\")")
            };
            out.push(format!("let {o} = {init};"));
            format!("match {o} {{ Ok({y}) => {y}, Err(_) => {dflt} }}")
        };
        self.let_float(out, f, Val::int(v), true);
    }

    /// A float rejection: a lossy `from` (R-Convert), or W-Type: a conversion no row admits, an
    /// integer literal where a float is wanted, mixed float types, an integer operator, a
    /// literal that rounds to infinity, a float built-in on an integer, a handler of `Ord<Int>`
    /// where `Ord<f64>` is wanted, a `match` whose literal arm nothing types as `f32`.
    fn float_ill(&mut self, out: &mut Vec<String>) {
        let x = self.fresh("fz");
        let v = self.simple_int().code;
        let e = match self.rng.below(14) {
            0 => format!("let {x}: f64 = 1;"),
            1 => format!("let {x} = from<Int, f64>({v});"),
            2 => format!("let {x} = from<u32, f32>(wrap<Int, u32>({v}));"),
            3 => format!("let {x} = from<f64, Int>(nearest<Int, f64>({v}));"),
            4 => format!("let {x} = wrap<f64, i32>(1.5);"),
            5 => format!("let {x} = try_from<f64, f32>(0.1);"),
            6 => format!("let {x} = sat<Int, f64>({v});"),
            7 => format!("let {x} = fadd(1.5f32, 2.5f64);"),
            8 => format!("let {x} = 1.5 +% 2.5;"),
            9 => format!("let {x} = 1e309;"),
            10 => format!("let {x}: f32 = 3.5e38;"),
            11 => format!("let {x} = fto_bits({v});"),
            12 => {
                self.need("IntOrd");
                self.need("gen_ord");
                let o = self.fresh("ford");
                format!(
                    "let {x} = with {o} = IntOrd {{ let fa = 1.5; gen_ord<f64>[{o}](&fa, &fa) }};"
                )
            }
            _ => format!("let {x} = match Some<f32>(1.5) {{ Some(y) => y, None => 0.0 }};"),
        };
        out.push(e);
    }

    /// A `const` initialiser of type `f`, nesting up to `depth` levels of other `const`s and
    /// helpers the compile-time root runs.
    pub(super) fn kfloat_init(&mut self, f: Fl, depth: u32) -> String {
        let sub = depth.saturating_sub(1);
        match if depth == 0 { 0 } else { self.rng.below(6) } {
            0 => self.float_lit(f, true),
            1 => {
                let (a, _, _) = self.const_ref(f.kty(), sub);
                let op = self.rng.pick(BINARY);
                let b = self.float_lit(f, true);
                format!("{op}({a}, {b})")
            }
            2 => {
                let (a, _, _) = self.const_ref(f.kty(), sub);
                let op = self.rng.pick(UNARY);
                format!("{op}({a})")
            }
            3 => {
                let (a, _, _) = self.const_ref(KTy::U8, sub);
                let conv = self.rng.pick(&["from", "nearest"]);
                format!("{conv}<u8, {f}>({a})")
            }
            4 => match f {
                Fl::F64 => format!("from<f32, f64>({})", self.const_ref(KTy::F32, sub).0),
                Fl::F32 => format!("nearest<f64, f32>({})", self.const_ref(KTy::F64, sub).0),
            },
            _ => {
                let h = self.fresh("kh");
                let lit = self.float_lit(f, true);
                self.items
                    .push(format!("fn {h}(x: {f}) -> {f} {{ fmul_add(x, x, {lit}) }}"));
                let x = self.kfloat_init(f, sub);
                format!("{h}({x})")
            }
        }
    }
}

/// The field of `FP` of type `f`.
fn fp_field(f: Fl) -> &'static str {
    match f {
        Fl::F64 => "x",
        Fl::F32 => "y",
    }
}
