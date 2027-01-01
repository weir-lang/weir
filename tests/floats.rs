//! std's number text (docs/research/float-parse.md). std/bytes.weir's float-parsing tables are
//! generated here from exact integer arithmetic, and tests/std/float_parse.weir's cases from
//! Rust's `str::parse` and the shortest digits of its `{:e}`, laid out as the `ryu` crate does.
//! `WEIR_BLESS=1 cargo test --test floats` rewrites the tables after std/bytes.weir's `// Tables
//! written by` line and the whole of tests/std/float_parse.weir; without it, a committed file
//! that differs fails. `cargo test --release --test floats -- --ignored` builds the same checker
//! natively (`weir build -O`) and runs it over a much larger seeded set, and a second one that
//! reads the inputs as JSON (std::codec's `num_at` and `int_at`) against Rust's values and
//! RFC 8259's grammar. Tier: check.

mod common;

use std::cmp::Ordering;
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const MODULE: &str = "std/bytes.weir";
const PROGRAM: &str = "tests/std/float_parse.weir";
const MARK: &str = "// Tables written by `WEIR_BLESS=1 cargo test --test floats`";

// ---------------------------------------------------------------------------------------------
// A little unsigned big integer: 32-bit limbs, least significant first, no trailing zero limb.

#[derive(Clone, PartialEq, Eq)]
struct Big(Vec<u32>);

impl Big {
    fn of(v: u64) -> Big {
        let mut b = Big(vec![v as u32, (v >> 32) as u32]);
        b.trim();
        b
    }

    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn bits(&self) -> u32 {
        match self.0.last() {
            Some(&top) => 32 * (self.0.len() as u32 - 1) + (32 - top.leading_zeros()),
            None => 0,
        }
    }

    fn bit(&self, i: u32) -> bool {
        let limb = self.0.get((i / 32) as usize).copied().unwrap_or(0);
        limb >> (i % 32) & 1 == 1
    }

    fn mul_small(&mut self, m: u32) {
        let mut carry = 0u64;
        for l in &mut self.0 {
            let p = u64::from(*l) * u64::from(m) + carry;
            *l = p as u32;
            carry = p >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
        self.trim();
    }

    fn pow(base: u32, e: u32) -> Big {
        let mut b = Big::of(1);
        for _ in 0..e {
            b.mul_small(base);
        }
        b
    }

    fn shl(&self, k: u32) -> Big {
        let (s, r) = ((k / 32) as usize, k % 32);
        let mut out = vec![0u32; s];
        let mut carry = 0u32;
        for &l in &self.0 {
            out.push(if r == 0 { l } else { l << r | carry });
            carry = if r == 0 { 0 } else { l >> (32 - r) };
        }
        out.push(carry);
        let mut b = Big(out);
        b.trim();
        b
    }

    fn shr(&self, k: u32) -> Big {
        let mut out = Big(Vec::new());
        let n = self.bits();
        if k >= n {
            return out;
        }
        out.0 = vec![0; ((n - k).div_ceil(32)) as usize];
        for i in 0..n - k {
            if self.bit(i + k) {
                out.0[(i / 32) as usize] |= 1 << (i % 32);
            }
        }
        out.trim();
        out
    }

    fn sub(&mut self, o: &Big) {
        let mut borrow = 0i64;
        for i in 0..self.0.len() {
            let d = i64::from(self.0[i]) - i64::from(o.0.get(i).copied().unwrap_or(0)) - borrow;
            self.0[i] = d.rem_euclid(1 << 32) as u32;
            borrow = i64::from(d < 0);
        }
        self.trim();
    }

    fn add_small(&mut self, v: u32) {
        let mut carry = u64::from(v);
        for l in &mut self.0 {
            let s = u64::from(*l) + carry;
            *l = s as u32;
            carry = s >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    /// `2^b / d`, rounded down.
    fn pow2_div(b: u32, d: &Big) -> Big {
        let mut q = Big(vec![0; (b / 32 + 1) as usize]);
        let mut rem = Big(Vec::new());
        for i in (0..=b).rev() {
            rem = rem.shl(1);
            if i == b {
                rem.add_small(1);
            }
            if rem.cmp(d) != Ordering::Less {
                rem.sub(d);
                q.0[(i / 32) as usize] |= 1 << (i % 32);
            }
        }
        q.trim();
        q
    }

    /// The low 128 bits.
    fn low128(&self) -> u128 {
        (self.0.iter().take(4).enumerate()).fold(0, |a, (i, &l)| a | u128::from(l) << (32 * i))
    }

    fn decimal(&self) -> String {
        if self.0.is_empty() {
            return "0".into();
        }
        let mut limbs = self.0.clone();
        let mut chunks = Vec::new();
        while !limbs.is_empty() {
            let mut rem = 0u64;
            for l in limbs.iter_mut().rev() {
                let cur = rem << 32 | u64::from(*l);
                *l = (cur / 1_000_000_000) as u32;
                rem = cur % 1_000_000_000;
            }
            while limbs.last() == Some(&0) {
                limbs.pop();
            }
            chunks.push(rem);
        }
        let mut s = chunks.last().unwrap().to_string();
        for c in chunks.iter().rev().skip(1) {
            write!(s, "{c:09}").unwrap();
        }
        s
    }
}

impl PartialOrd for Big {
    fn partial_cmp(&self, o: &Big) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Big {
    fn cmp(&self, o: &Big) -> Ordering {
        (self.0.len().cmp(&o.0.len())).then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
    }
}

// ---------------------------------------------------------------------------------------------
// The tables.

/// The top 128 bits of `5^q`, `q` in `-342..=324`, as Rust's `src/etc/dec2flt_table.py` makes
/// them: a negative power's reciprocal rounded up by one unit, a positive power truncated. Past
/// 308, where reading stops, they are for writing the subnormals.
fn pow5_128(q: i32) -> u128 {
    if q < 0 {
        // `5^|q|` is never a power of two, so `2^z >= 5^|q|` first at its bit length.
        let p = Big::pow(5, q.unsigned_abs());
        let z = p.bits();
        if q >= -27 {
            let mut c = Big::pow2_div(z + 127, &p);
            c.add_small(1);
            c.low128()
        } else {
            let mut c = Big::pow2_div(2 * z + 128, &p);
            c.add_small(1);
            c.shr(c.bits().saturating_sub(128)).low128()
        }
    } else {
        let p = Big::pow(5, q as u32);
        let n = p.bits();
        if n <= 128 {
            p.shl(128 - n).low128()
        } else {
            p.shr(n - 128).low128()
        }
    }
}

fn pow5_table() -> Vec<u8> {
    let mut out = Vec::new();
    for q in -342..=324 {
        let v = pow5_128(q);
        out.extend_from_slice(&((v >> 64) as u64).to_le_bytes());
        out.extend_from_slice(&(v as u64).to_le_bytes());
    }
    out
}

/// The decimal digits of `5^1`, `5^2`, … `5^60`, one after another.
fn pow5_digits() -> String {
    (1..=60).map(|k| Big::pow(5, k).decimal()).collect()
}

/// Wuffs' left-shift table: for shift `s`, the digit count of `2^s` above bit 11 and where
/// `5^s`'s digits start in `pow5_digits` below it; 0 for 0, and past 60 the end of the digits.
fn shift_table() -> Vec<u8> {
    let digits: Vec<usize> = (1..=60).map(|k| Big::pow(5, k).decimal().len()).collect();
    let mut out = Vec::new();
    for s in 0..65usize {
        let v = match s {
            0 => 0,
            1..=60 => {
                let count = Big::pow(2, s as u32).decimal().len();
                count << 11 | digits[..s - 1].iter().sum::<usize>()
            }
            _ => digits.iter().sum(),
        };
        out.extend_from_slice(&(v as u16).to_le_bytes());
    }
    out
}

/// `b` as a Weir byte string literal.
fn byte_string(b: &[u8]) -> String {
    let mut s = String::from("b\"");
    for &x in b {
        match x {
            b'"' | b'\\' => write!(s, "\\x{x:02x}").unwrap(),
            b' '..=b'~' => s.push(x as char),
            _ => write!(s, "\\x{x:02x}").unwrap(),
        }
    }
    s.push('"');
    s
}

/// A private function `name` answering the static bytes `b`, after its one-line comment.
fn table(out: &mut String, comment: &str, name: &str, b: &[u8]) {
    let lit = byte_string(b);
    writeln!(
        out,
        "\n// {comment}\nfn {name}() -> &[u8] {{\n    {lit}\n}}"
    )
    .unwrap();
}

/// `src`, std/bytes.weir as committed, with its generated tables rewritten.
fn module(src: &str) -> String {
    let (head, _) = src.split_once(MARK).expect("the tables line");
    let mut out = format!("{head}{MARK}");
    let rest = &src[head.len() + MARK.len()..];
    out.push_str(&rest[..rest.find('\n').expect("the tables line ends")]);
    out.push('\n');
    table(
        &mut out,
        "The top 128 bits of `5^q` for `q` in `-342..=324`, 16 bytes each: high word, low word.",
        "pow5_table",
        &pow5_table(),
    );
    table(
        &mut out,
        "For each shift `s < 65`, `2^s`'s digit count << 11 | where `5^s` starts in `pow5_digits`.",
        "shift_table",
        &shift_table(),
    );
    table(
        &mut out,
        "The decimal digits of `5^1`, `5^2`, … `5^60`, one after another.",
        "pow5_digits",
        pow5_digits().as_bytes(),
    );
    out
}

// ---------------------------------------------------------------------------------------------
// The cases.

/// splitmix64: a seeded, portable stream.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }

    fn digits(&mut self, n: usize) -> String {
        (0..n)
            .map(|_| char::from(b'0' + self.below(10) as u8))
            .collect()
    }

    fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len() as u64) as usize]
    }
}

/// `{:e}`'s shortest digits of a finite nonzero float, laid out as ryu's `format64`/`format32`
/// (`pretty/mod.rs`): fixed notation when `lo <= kk <= hi`, `kk` the exponent of `0.d₁…dₙ · 10^kk`.
fn ryu_layout(e_text: &str, lo: i32, hi: i32) -> String {
    let (neg, t) = match e_text.strip_prefix('-') {
        Some(t) => (true, t),
        None => (false, e_text),
    };
    let (m, e) = t.split_once('e').expect("an exponent");
    let digits: String = m.chars().filter(|c| *c != '.').collect();
    let n = digits.len() as i32;
    let kk = e.parse::<i32>().unwrap() + 1;
    let mut out = String::from(if neg { "-" } else { "" });
    if digits == "0" {
        out.push_str("0.0");
    } else if (lo..=hi).contains(&kk) {
        if kk >= n {
            write!(out, "{digits}{}.0", "0".repeat((kk - n) as usize)).unwrap();
        } else if kk > 0 {
            write!(out, "{}.{}", &digits[..kk as usize], &digits[kk as usize..]).unwrap();
        } else {
            write!(out, "0.{}{digits}", "0".repeat((-kk) as usize)).unwrap();
        }
    } else if n == 1 {
        write!(out, "{digits}e{}", kk - 1).unwrap();
    } else {
        write!(out, "{}.{}e{}", &digits[..1], &digits[1..], kk - 1).unwrap();
    }
    out
}

/// `10^p` and `2^q` multiplied into `x`, either exponent of either sign: `x · 10^p · 2^q` as a
/// fraction `(num, den)`.
fn scaled(x: u64, p: i32, q: i32) -> (Big, Big) {
    let (mut num, mut den) = (Big::of(x), Big::of(1));
    for _ in 0..p.unsigned_abs() {
        if p > 0 {
            num.mul_small(10)
        } else {
            den.mul_small(10)
        }
    }
    if q > 0 {
        num = num.shl(q as u32)
    } else {
        den = den.shl(q.unsigned_abs())
    }
    (num, den)
}

/// `{:e}`'s text of `v = m · 2^e`, its shortest digits moved to the even candidate where two
/// are equally close to `v` and both read back, as the `ryu` crate chooses (Rust's `flt2dec`
/// takes the upper). `gap_log2` is that of `v` less its predecessor; `inclusive` whether an
/// interval end reads back (`m` even).
fn ties_to_even(text: &str, m: u64, e: i32, gap_log2: i32, inclusive: bool) -> String {
    let (sign, t) = if let Some(t) = text.strip_prefix('-') {
        ("-", t)
    } else {
        ("", text)
    };
    let (mant, x) = t.split_once('e').expect("an exponent");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let d: u64 = digits.parse().unwrap();
    if d % 2 == 0 {
        return text.to_string();
    }
    let n = digits.len() as i32;
    let p = x.parse::<i32>().unwrap() + 1 - n;
    // A tie: `2v = (2d - 1) · 10^p`, compared as `2m · 2^e · 10^-p` against `2d - 1`.
    let (num, den) = scaled(2 * m, -p, e);
    let tie = num == mul(&Big::of(2 * d - 1), &den);
    // `d - 1` reads back when `10^p / 2` is below half the gap: `10^p < 2^gap_log2`.
    let (a, b) = scaled(1, p, -gap_log2);
    let inside = match a.cmp(&b) {
        Ordering::Less => true,
        Ordering::Equal => inclusive,
        Ordering::Greater => false,
    };
    if !(tie && inside) {
        return text.to_string();
    }
    let lower = (d - 1).to_string();
    let lower = if lower.len() > 1 {
        format!("{}.{}", &lower[..1], &lower[1..])
    } else {
        lower
    };
    format!("{sign}{lower}e{x}")
}

/// `a · b`.
fn mul(a: &Big, b: &Big) -> Big {
    let mut out = Big(vec![0; a.0.len() + b.0.len() + 1]);
    for (i, &x) in a.0.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.0.iter().enumerate() {
            let t = u64::from(out.0[i + j]) + u64::from(x) * u64::from(y) + carry;
            out.0[i + j] = t as u32;
            carry = t >> 32;
        }
        let mut k = i + b.0.len();
        while carry != 0 {
            let t = u64::from(out.0[k]) + carry;
            out.0[k] = t as u32;
            carry = t >> 32;
            k += 1;
        }
    }
    out.trim();
    out
}

fn ryu64(v: f64) -> String {
    if !v.is_finite() {
        return "-".into();
    }
    let bits = v.to_bits();
    let (be, f) = ((bits >> 52 & 0x7FF) as i32, bits & ((1 << 52) - 1));
    let (m, e) = if be == 0 {
        (f, -1074)
    } else {
        (f | 1 << 52, be - 1075)
    };
    let gap = if f == 0 && be > 1 { e - 1 } else { e };
    let text = if m == 0 {
        format!("{v:e}")
    } else {
        ties_to_even(&format!("{v:e}"), m, e, gap, m % 2 == 0)
    };
    ryu_layout(&text, -4, 16)
}

fn ryu32(v: f32) -> String {
    if !v.is_finite() {
        return "-".into();
    }
    let bits = v.to_bits();
    let (be, f) = (
        (bits >> 23 & 0xFF) as i32,
        u64::from(bits & ((1 << 23) - 1)),
    );
    let (m, e) = if be == 0 {
        (f, -149)
    } else {
        (f | 1 << 23, be - 150)
    };
    let gap = if f == 0 && be > 1 { e - 1 } else { e };
    let text = if m == 0 {
        format!("{v:e}")
    } else {
        ties_to_even(&format!("{v:e}"), m, e, gap, m % 2 == 0)
    };
    ryu_layout(&text, -5, 13)
}

/// A case line: the input, the bits Rust's `parse` gives it as `f64` and `f32` (`E` empty, `I`
/// invalid), and ryu's text of each (`-` none).
fn line(input: &str) -> String {
    let r64 = input.parse::<f64>();
    let r32 = input.parse::<f32>();
    let bits = |r: Result<u64, std::num::ParseFloatError>| match r {
        Ok(b) => b.to_string(),
        Err(_) if input.is_empty() => "E".into(),
        Err(_) => "I".into(),
    };
    format!(
        "{input} {} {} {} {}",
        bits(r64.clone().map(f64::to_bits)),
        bits(r32.clone().map(|v| u64::from(v.to_bits()))),
        r64.map_or("-".into(), ryu64),
        r32.map_or("-".into(), ryu32),
    )
}

/// The exact decimal of `m · 2^e`.
fn exact(m: u64, e: i32) -> String {
    if e >= 0 {
        return Big::of(m).shl(e as u32).decimal();
    }
    let k = e.unsigned_abs();
    let mut v = Big::of(m);
    for _ in 0..k {
        v.mul_small(5);
    }
    let d = v.decimal();
    let k = k as usize;
    let s = if d.len() > k {
        format!("{}.{}", &d[..d.len() - k], &d[d.len() - k..])
    } else {
        format!("0.{}{d}", "0".repeat(k - d.len()))
    };
    s.trim_end_matches('0').to_string()
}

/// The exact midpoint of a float's significand `m` (hidden bit included) at unit `2^e` and the
/// next one up, as a decimal, then nudged: exactly there, a digit 1 past it, or its last digit
/// lowered.
fn halfway(rng: &mut Rng, m: u64, e: i32) -> String {
    let s = exact(2 * m + 1, e - 1);
    match rng.below(3) {
        0 => s,
        1 if s.contains('.') => format!("{s}000000001"),
        1 => format!("{s}.000000001"),
        _ => {
            let mut b = s.into_bytes();
            let last = b.len() - 1;
            if b[last] > b'0' && b[last] != b'.' {
                b[last] -= 1;
            }
            String::from_utf8(b).unwrap()
        }
    }
}

const SPECIAL: &[&str] = &[
    "0",
    "-0",
    "+0",
    "0.0",
    "-0.0",
    "0e0",
    "0e-999999",
    "0e999999",
    "00000.00000",
    ".0",
    "0.",
    "1",
    "-1",
    "+1",
    "1.",
    ".5",
    "-.5",
    "+.5e1",
    "1e0",
    "1E0",
    "1e+0",
    "1e-0",
    "1e308",
    "1e309",
    "-1e309",
    "1e-324",
    "2e-324",
    "3e-324",
    "1e-325",
    "4.9406564584124654e-324",
    "2.4703282292062327e-324",
    "2.4703282292062328e-324",
    "2.2250738585072011e-308",
    "2.2250738585072012e-308",
    "2.2250738585072014e-308",
    "1.7976931348623157e308",
    "1.7976931348623158e308",
    "1.7976931348623159e308",
    "1.797693134862315807e308",
    "9007199254740992",
    "9007199254740993",
    "9007199254740994",
    "9007199254740995",
    "123456789012345678901234567890",
    "0.1",
    "0.2",
    "0.3",
    "0.30000000000000004",
    "1e16",
    "1e15",
    "0.00001",
    "0.0001",
    "1.5e-7",
    "1e21",
    "123",
    "123.0",
    "1e22",
    "1e23",
    "8.589973e9",
    "3.4028235e38",
    "3.4028236e38",
    "3.40282357e38",
    "3.4028235677973366e38",
    "1.17549435e-38",
    "1.1754942e-38",
    "1.4e-45",
    "7e-46",
    "7.1e-46",
    "1.401298464324817e-45",
    "16777216",
    "16777217",
    "16777218",
    "16777219",
    "33554435",
    "1e38",
    "1e39",
    "1e-45",
    "1e-46",
    "-3290493.25",
    "0.000244140625",
    "0.0166015625",
    "0.126953125",
    "0.000001",
    "1e-7",
    "1e12",
    "1e13",
    "5.877472e-39",
    "1e-40",
    "inf",
    "-inf",
    "+inf",
    "INF",
    "Inf",
    "infinity",
    "-Infinity",
    "INFINITY",
    "nan",
    "NaN",
    "-nan",
    "+NAN",
    "infin",
    "in",
    "na",
    "nana",
    "infinityy",
    "-",
    "+",
    ".",
    "-.",
    "e",
    "e5",
    ".e5",
    "1e",
    "1e+",
    "1e-",
    "1.2.3",
    "1..2",
    "1e5.0",
    "1e5e5",
    "--1",
    "+-1",
    "-+1",
    "1_000",
    "0x10",
    "1f",
    "1.5f",
    "1d",
    "١",
    "1,5",
    "12a",
    "a12",
    "1ee5",
    "1e++5",
    ".1.",
    "0.",
    "00",
    "-00.00e-00",
    "1e-4294967296",
    "1e4294967296",
    "1e18446744073709551616",
    "0.000000000000000000000000001e27",
];

/// One random input of a shape chosen by `rng`, and its weight: an upper bound on the
/// interpreter fuel its line takes in `run`. Unless `full`, a double's halfway value is drawn
/// near 1 only (binary exponents within ±100), where the exact fallback takes few passes.
fn random_input(rng: &mut Rng, full: bool) -> (String, u64) {
    let shape = rng.below(12);
    let input = match shape {
        // A random finite double's shortest text.
        0 => loop {
            let v = f64::from_bits(rng.next());
            if v.is_finite() {
                break if rng.below(2) == 0 {
                    format!("{v:e}")
                } else {
                    format!("{v}")
                };
            }
        },
        // A random finite single's shortest text.
        1 => loop {
            let v = f32::from_bits(rng.next() as u32);
            if v.is_finite() {
                break if rng.below(2) == 0 {
                    format!("{v:e}")
                } else {
                    format!("{v}")
                };
            }
        },
        // canada.json's coordinates: `-65.613616999999977`.
        2 => {
            let sign = if rng.below(2) == 0 { "-" } else { "" };
            let int = rng.range(1, 3) as usize;
            let frac = rng.range(1, 17) as usize;
            format!("{sign}{}.{}", rng.digits(int), rng.digits(frac))
        }
        // Up to 19 digits, an optional fraction and exponent, in every spelling.
        3 | 4 => {
            let mut s = rng.pick(&["", "", "-", "+"]).to_string();
            let int = rng.below(12) as usize;
            let frac = rng.below(12) as usize;
            s.push_str(&rng.digits(int));
            if int == 0 || rng.below(2) == 0 {
                s.push('.');
                s.push_str(&rng.digits(frac.max(usize::from(int == 0))));
            }
            if rng.below(2) == 0 {
                s.push_str(rng.pick(&["e", "E"]));
                s.push_str(rng.pick(&["", "-", "+"]));
                s.push_str(&rng.range(0, 330).to_string());
            }
            s
        }
        // 20 to 60 digits: past what Eisel–Lemire reads.
        5 => {
            let n = rng.range(20, 60) as usize;
            let point = rng.below(n as u64 + 1) as usize;
            let d = rng.digits(n);
            format!("{}.{}e{}", &d[..point], &d[point..], rng.range(-340, 300))
        }
        // Up to 800 digits, zeros mostly, around the extremes.
        6 => {
            let n = rng.range(60, 800) as usize;
            let mut d = rng.digits(n).into_bytes();
            for x in d.iter_mut().skip(2) {
                if rng.below(4) != 0 {
                    *x = b'0';
                }
            }
            let d = String::from_utf8(d).unwrap();
            format!(
                "{}.{}e{}",
                &d[..1],
                &d[1..],
                rng.pick(&["-308", "-320", "-324", "308", "0", "-45", "38"])
            )
        }
        // The midpoint between two doubles, exactly or nudged: the halfway cases.
        7 | 8 => {
            let bits = match full {
                true => rng.next() & 0x7FEF_FFFF_FFFF_FFFF,
                false => (rng.below(201) + 923) << 52 | rng.next() & ((1 << 52) - 1),
            };
            let (be, f) = ((bits >> 52) as i32, bits & ((1 << 52) - 1));
            let (m, e) = if be == 0 {
                (f, -1074)
            } else {
                (f | 1 << 52, be - 1075)
            };
            halfway(rng, m, e)
        }
        // The midpoint between two singles.
        9 => {
            let bits = (rng.next() as u32) & 0x7F7F_FFFF;
            let (be, f) = ((bits >> 23) as i32, u64::from(bits & ((1 << 23) - 1)));
            let (m, e) = if be == 0 {
                (f, -149)
            } else {
                (f | 1 << 23, be - 150)
            };
            halfway(rng, m, e)
        }
        // Leading and trailing zeros around a short significand.
        10 => {
            let z1 = "0".repeat(rng.below(30) as usize);
            let z2 = "0".repeat(rng.below(30) as usize);
            let int = rng.below(4) as usize;
            let frac = 1 + rng.below(8) as usize;
            format!(
                "{z1}{}.{z2}{}{z2}e{}",
                rng.digits(int),
                rng.digits(frac),
                rng.range(-30, 30)
            )
        }
        // A special or malformed one.
        _ => SPECIAL[rng.below(SPECIAL.len() as u64) as usize].to_string(),
    };
    let slow = if matches!(shape, 7..=9) { 50_000 } else { 0 };
    let weight = 8000 + 80 * input.len() as u64 + slow;
    (input, weight)
}

/// The weight of the case lines one `run` of the committed program takes: within the default
/// fuel of a `weir run` (1,000,000) with room to spare.
const BUDGET: u64 = 550_000;
/// How many random case lines the committed program holds beside `SPECIAL`.
const COMMITTED: usize = 2900;

/// The checker every case list runs under: `run(cases)` answers how many lines differ, each
/// printed.
const CHECKER: &str = r#"
// Whether a parse's result is the bits field `want` (`E` empty, `I` invalid).
fn bits_ok(want: &[u8], got: Result<u64, ParseFloatError>) -> Bool {
    match got {
        Ok(v) => parse_u64(want).ok() == Some(v),
        Err(EmptyInput) => want == b"E",
        Err(Invalid) => want == b"I",
    }
}

// Whether `t[..k]` is `want`, and an empty slice measured the same `k`.
fn text_ok(want: &[u8], t: &[u8], k: usize, measured: usize) -> Bool {
    k == measured && k <= t.len() && &t[..k] == want
}

// 0 when line `l` is right, else 1, the line printed.
fn check(l: &[u8]) -> u64 with Stdout {
    let Some((input, rest)) = split_once(l, b' ') else { return 1 };
    let Some((r64, rest)) = split_once(rest, b' ') else { return 1 };
    let Some((r32, rest)) = split_once(rest, b' ') else { return 1 };
    let Some((w64, w32)) = split_once(rest, b' ') else { return 1 };
    let a = parse_f64(input);
    let b = parse_f32(input);
    let bits64 = a.map(|v| v.to_bits());
    let bits32 = b.map(|v| u64::from(v.to_bits()));
    let ok = bits_ok(r64, bits64) && bits_ok(r32, bits32);
    let t = [0u8; 32];
    ok = ok
        && match a {
            Ok(v) => if v - v == 0.0 {
                let m = put_f64(&mut t[..0], 0, v);
                let k = put_f64(&mut t, 0, v);
                text_ok(w64, &t, k, m)
            } else {
                w64 == b"-"
            },
            Err(_) => w64 == b"-",
        };
    ok = ok
        && match b {
            Ok(v) => if v - v == 0.0 {
                let m = put_f32(&mut t[..0], 0, v);
                let k = put_f32(&mut t, 0, v);
                text_ok(w32, &t, k, m)
            } else {
                w32 == b"-"
            },
            Err(_) => w32 == b"-",
        };
    if ok { return 0 };
    Stdout.write_bytes(l);
    Stdout.write("\n");
    1
}

// How many lines of `cases` differ, each printed.
fn run(cases: &[u8]) -> u64 with Stdout {
    let bad: u64 = 0;
    for l in lines(cases) { bad +%= check(l) };
    bad
}
"#;

const USES: &str = "use std::bytes::{lines, split_once, parse_f64, parse_f32, parse_u64, ParseFloatError, EmptyInput, Invalid};\nuse std::string::{put_f64, put_f32};\n";

/// The exact midpoints at the ends of both formats, each as it is, a digit 1 past it and with its
/// last digit lowered, with their weights: 0 and the smallest subnormal (767 significant digits
/// for an `f64`), the two smallest subnormals, the largest subnormal and the smallest normal, the
/// largest finite value and the next power of two (where a tie rounds to infinity). The `f64`
/// subnormal and largest ones take the exact fallback's most passes, so each runs alone.
fn hard() -> Vec<(String, u64)> {
    let mids = [
        (exact(1, -1075), BUDGET),
        (exact(3, -1075), BUDGET),
        (exact(2 * ((1 << 52) - 1) + 1, -1075), BUDGET),
        (exact(2 * ((1 << 53) - 1) + 1, 970), BUDGET),
        (exact(1, -150), 100_000),
        (exact(3, -150), 100_000),
        (exact(2 * ((1 << 23) - 1) + 1, -150), 100_000),
        (exact(2 * ((1 << 24) - 1) + 1, 103), 100_000),
    ];
    let mut out = Vec::new();
    for (s, w) in mids {
        let mut lowered = s.clone().into_bytes();
        let last = lowered.len() - 1;
        lowered[last] -= 1;
        let above = if s.contains('.') {
            format!("{s}0000000001")
        } else {
            format!("{s}.0000000001")
        };
        out.extend([(s, w), (above, w), (String::from_utf8(lowered).unwrap(), w)]);
    }
    out
}

/// The committed case lines with their weights: `SPECIAL`, `hard()`, then `COMMITTED` random ones
/// from seed 1.
fn committed_lines() -> Vec<(String, u64)> {
    let mut rng = Rng(1);
    let mut out: Vec<(String, u64)> = SPECIAL.iter().map(|s| (line(s), 10_000)).collect();
    out.extend(hard().iter().map(|(s, w)| (line(s), *w)));
    out.extend((0..COMMITTED).map(|_| {
        let (s, w) = random_input(&mut rng, false);
        (line(&s), w)
    }));
    out
}

/// tests/std/float_parse.weir: the checker, `main` over the first slice of the cases, a
/// `#[test]` over each other slice, each slice's weight within `BUDGET`, and the slices' tables.
fn program() -> String {
    let lines = committed_lines();
    let mut slices: Vec<Vec<&str>> = vec![Vec::new()];
    let mut weight = 0;
    for (l, w) in &lines {
        if weight + w > BUDGET && !slices.last().unwrap().is_empty() {
            slices.push(Vec::new());
            weight = 0;
        }
        weight += w;
        slices.last_mut().unwrap().push(l);
    }
    let mut out = String::from(
        "// std::bytes's `parse_f64` and `parse_f32` and std::string's `put_f64` and `put_f32` against\n\
         // Rust (docs/research/float-parse.md): each case line is an input, the bits Rust's\n\
         // `str::parse` gives it as an `f64` and as an `f32`, and ryu's text of each. Written by\n\
         // `WEIR_BLESS=1 cargo test --test floats` (tests/floats.rs): edit the generator, not this.\n",
    );
    out.push_str(USES);
    out.push_str("use std::test::{assert_eq};\n");
    out.push_str(CHECKER);
    out.push_str("\nfn main() -> u64 with Stdout {\n    run(cases_0())\n}\n");
    for k in 1..slices.len() {
        writeln!(
            out,
            "\n#[test]\nfn cases_{k}_agree() with Panic, Alloc, Stdout {{\n    assert_eq(run(cases_{k}()), 0)\n}}"
        )
        .unwrap();
    }
    let mut first = 0;
    for (k, s) in slices.iter().enumerate() {
        let text: String = s.iter().map(|l| format!("{l}\n")).collect();
        let comment = format!("Case lines {first}..{}.", first + s.len());
        table(&mut out, &comment, &format!("cases_{k}"), text.as_bytes());
        first += s.len();
    }
    out.push_str("\n//> outcome: value 0\n//> trace:\n");
    out
}

/// std/bytes.weir's tables and tests/std/float_parse.weir are what this generator writes.
#[test]
fn generated_files_are_current() {
    let committed =
        std::fs::read_to_string(Path::new(ROOT).join(MODULE)).expect("read std/bytes.weir");
    let mut stale = Vec::new();
    for (file, want) in [(MODULE, module(&committed)), (PROGRAM, program())] {
        let path = Path::new(ROOT).join(file);
        let have = std::fs::read_to_string(&path).unwrap_or_default();
        if have == want {
            continue;
        }
        if common::blessing() {
            std::fs::write(&path, want).expect("write generated file");
        } else {
            stale.push(file);
        }
    }
    assert!(
        stale.is_empty(),
        "{stale:?} differ from what tests/floats.rs generates (`WEIR_BLESS=1 cargo test --test floats` rewrites them)"
    );
}

/// The generated power table agrees with Rust's own `dec2flt` table at its ends and around 1,
/// and the shift table with Wuffs' at its known entries.
#[test]
fn tables_match_rust() {
    let entry = |q: i32| {
        let v = pow5_128(q);
        ((v >> 64) as u64, v as u64)
    };
    assert_eq!(entry(-342), (0xeef453d6923bd65a, 0x113faa2906a13b3f));
    assert_eq!(entry(-341), (0x9558b4661b6565f8, 0x4ac7ca59a424c507));
    assert_eq!(entry(-332), (0x8b16fb203055ac76, 0x4c3bcb5021afcc31));
    assert_eq!(entry(0), (0x8000000000000000, 0));
    assert_eq!(entry(305), (0x91d28b7416cdd27e, 0x4cdc331d57fa5441));
    assert_eq!(entry(308), (0x8e679c2f5e44ff8f, 0x570f09eaa7ea7648));
    let t = shift_table();
    let at = |s: usize| u16::from_le_bytes([t[2 * s], t[2 * s + 1]]);
    let want = [
        (0, 0x0000),
        (1, 0x0800),
        (2, 0x0801),
        (3, 0x0803),
        (4, 0x1006),
        (60, 0x9CF2),
        (61, 0x051C),
        (64, 0x051C),
    ];
    for (s, v) in want {
        assert_eq!(at(s), v, "shift {s}");
    }
    assert_eq!(pow5_digits().len(), 0x051C);
}

/// ryu's layout as `ryu_layout` writes it, at each of its branches and the contract's examples.
#[test]
fn ryu_layout_examples() {
    for (v, want) in [
        (1e16, "1e16"),
        (1e15, "1000000000000000.0"),
        (0.00001, "0.00001"),
        (0.000001, "1e-6"),
        (1.5e-7, "1.5e-7"),
        (-0.0, "-0.0"),
        (1e21, "1e21"),
        (123.0, "123.0"),
        (1.5, "1.5"),
        (5e-324, "5e-324"),
        (1.7976931348623157e308, "1.7976931348623157e308"),
    ] {
        assert_eq!(ryu64(v), want);
    }
    for (v, want) in [
        (1e13f32, "1e13"),
        (1e12f32, "1000000000000.0"),
        (1e-6f32, "0.000001"),
        (1e-7f32, "1e-7"),
        (3.4028235e38f32, "3.4028235e38"),
    ] {
        assert_eq!(ryu32(v), want);
    }
}

/// Builds `src` natively at -O2 and runs it over `data` on its stdin: what it printed.
fn native_run(name: &str, src: &str, data: String) -> String {
    let dir = std::env::temp_dir().join(format!("weir-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let prog = dir.join(format!("{name}.weir"));
    std::fs::write(&prog, src).unwrap();
    let bin = dir.join(name);
    let built = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "-O"])
        .arg(&prog)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("run weir build");
    assert!(
        built.status.success(),
        "weir build: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let mut child = Command::new(&bin)
        .env("WEIR_RT", "--report")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("run the checker");
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(data.as_bytes()));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The checker built natively at -O2 over `WEIR_FLOAT_CASES` (default 1,000,000) random lines
/// from seed `WEIR_FLOAT_SEED` (default 2): no line differs. Minutes of work: run on demand.
#[test]
#[ignore]
fn large_differential_native() {
    let count: usize = std::env::var("WEIR_FLOAT_CASES").map_or(1_000_000, |v| v.parse().unwrap());
    let seed: u64 = std::env::var("WEIR_FLOAT_SEED").map_or(2, |v| v.parse().unwrap());
    let src = format!(
        "{USES}use std::buf::{{Buf}};\nuse std::io::{{read_to_end}};\n{CHECKER}\nfn main() -> u64 with Stdin, Alloc, Stdout {{\n    let b: Buf<u8> = Buf::new();\n    match read_to_end(&mut b) {{\n        Ok(_) => run(b.as_bytes()),\n        Err(_) => 1u64,\n    }}\n}}\n"
    );
    let mut rng = Rng(seed);
    let mut data = String::new();
    for _ in 0..count {
        data.push_str(&line(&random_input(&mut rng, true).0));
        data.push('\n');
    }
    let text = native_run("float_check", &src, data);
    println!("{count} lines from seed {seed}:\n{text}");
    assert!(text.contains("outcome: value 0\n"), "lines differ:\n{text}");
}

/// Whether `s` is RFC 8259's `number`: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`.
fn is_json_number(s: &str) -> bool {
    let b = s.as_bytes();
    let digits = |mut i: usize| {
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        i
    };
    let mut i = usize::from(b.first() == Some(&b'-'));
    match b.get(i) {
        Some(b'0') => i += 1,
        Some(c) if c.is_ascii_digit() => i = digits(i),
        _ => return false,
    }
    if b.get(i) == Some(&b'.') {
        let j = digits(i + 1);
        if j == i + 1 {
            return false;
        }
        i = j;
    }
    if matches!(b.get(i), Some(b'e' | b'E')) {
        i += 1;
        if matches!(b.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        let j = digits(i);
        if j == i {
            return false;
        }
        i = j;
    }
    i == b.len()
}

/// `s` bent toward JSON's grammar: no `+`, the integer part's leading zeros cut to one, a `0`
/// on each side of a bare point.
fn jsonify(s: &str) -> String {
    let (sign, t) = match s.strip_prefix('-') {
        Some(t) => ("-", t),
        None => ("", s.strip_prefix('+').unwrap_or(s)),
    };
    let (mant, exp) = match t.find(['e', 'E']) {
        Some(k) => t.split_at(k),
        None => (t, ""),
    };
    let (int, frac) = match mant.find('.') {
        Some(k) => (&mant[..k], Some(&mant[k + 1..])),
        None => (mant, None),
    };
    let int = int.trim_start_matches('0');
    let int = if int.is_empty() { "0" } else { int };
    match frac {
        Some("") => format!("{sign}{int}.0{exp}"),
        Some(f) => format!("{sign}{int}.{f}{exp}"),
        None => format!("{sign}{int}{exp}"),
    }
}

/// A JSON case line: the input, Rust's bits of it as `f64` and `f32`, and its value as `u64` and
/// `i64`, each `-` where the JSON reader must refuse it (not a number; not an integer in range).
fn json_line(input: &str) -> String {
    if !is_json_number(input) {
        return format!("{input} - - - -");
    }
    let int = |neg_ok: bool, max: u128| {
        if input.contains(['.', 'e', 'E']) {
            return "-".to_string();
        }
        let (neg, d) = match input.strip_prefix('-') {
            Some(d) => (true, d),
            None => (false, input),
        };
        let lim = if neg {
            if neg_ok { max + 1 } else { 0 }
        } else {
            max
        };
        match d.parse::<u128>() {
            Ok(m) if m <= lim => (if neg { -(m as i128) } else { m as i128 }).to_string(),
            _ => "-".to_string(),
        }
    };
    format!(
        "{input} {} {} {} {}",
        input.parse::<f64>().unwrap().to_bits(),
        input.parse::<f32>().unwrap().to_bits(),
        int(false, u128::from(u64::MAX)),
        int(true, i64::MAX as u128),
    )
}

/// The JSON reader's numbers (std::codec's `num_at`, `int_at`) built natively at -O2 over
/// `WEIR_FLOAT_CASES` (default 1,000,000) random inputs from seed `WEIR_FLOAT_SEED` (default 3),
/// each as drawn (mostly not JSON) and bent to JSON's grammar, plus integers of 1 to 25 digits:
/// each decoded as `f64`, `f32`, `u64` and `i64` gives Rust's value or fails where the grammar or
/// the range says. Minutes of work: run on demand.
#[test]
#[ignore]
fn json_differential_native() {
    let count: usize = std::env::var("WEIR_FLOAT_CASES").map_or(1_000_000, |v| v.parse().unwrap());
    let seed: u64 = std::env::var("WEIR_FLOAT_SEED").map_or(3, |v| v.parse().unwrap());
    let src = r#"use std::buf::{Buf};
use std::bytes::{lines, split_once, parse_u64, parse_i64};
use std::codec::{from_json};
use std::io::{read_to_end};

// Whether `got` is the field `want`, `-` none.
fn u_ok(want: &[u8], got: Option<u64>) -> Bool {
    if want == b"-" { got.is_none() } else { got.is_some() && parse_u64(want).ok() == got }
}

fn i_ok(want: &[u8], got: Option<i64>) -> Bool {
    if want == b"-" { got.is_none() } else { got.is_some() && parse_i64(want).ok() == got }
}

// 0 when line `l` reads as it says, else 1, the line printed.
fn check(l: &[u8]) -> u64 with Alloc, Stdout {
    let Some((input, rest)) = split_once(l, b' ') else { return 1 };
    let Some((r64, rest)) = split_once(rest, b' ') else { return 1 };
    let Some((r32, rest)) = split_once(rest, b' ') else { return 1 };
    let Some((ru, ri)) = split_once(rest, b' ') else { return 1 };
    let a = from_json::<f64>(input).ok().map(|v| v.to_bits());
    let b = from_json::<f32>(input).ok().map(|v| u64::from(v.to_bits()));
    let ok = u_ok(r64, a) && u_ok(r32, b);
    ok = ok && u_ok(ru, from_json::<u64>(input).ok());
    ok = ok && i_ok(ri, from_json::<i64>(input).ok());
    if ok { return 0 };
    Stdout.write_bytes(l);
    Stdout.write("\n");
    1
}

fn main() -> u64 with Stdin, Alloc, Stdout {
    let b: Buf<u8> = Buf::new();
    if read_to_end(&mut b).is_err() { return 1 };
    let bad: u64 = 0;
    for l in lines(b.as_bytes()) { bad +%= check(l) };
    bad
}
"#;
    let mut rng = Rng(seed);
    let mut data = String::new();
    for _ in 0..count {
        let s = random_input(&mut rng, true).0;
        let n = 1 + rng.below(25) as usize;
        let digits = rng.digits(n);
        let int = if rng.below(2) == 0 {
            format!("-{digits}")
        } else {
            digits
        };
        for t in [jsonify(&s), s, int] {
            if !t.is_empty() && !t.contains(' ') {
                data.push_str(&json_line(&t));
                data.push('\n');
            }
        }
    }
    let text = native_run("json_check", src, data);
    println!("{count} inputs from seed {seed}:\n{text}");
    assert!(text.contains("outcome: value 0\n"), "lines differ:\n{text}");
}
