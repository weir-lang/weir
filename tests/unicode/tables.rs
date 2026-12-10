//! The generator of std::unicode's tables, of std::debug's escape table and of
//! tests/std/unicode.weir, from the pinned toolchain's `char` methods (tests/unicode.rs runs it;
//! tests/native.rs reads `hash`).

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::path::Path;

pub const ROOT: &str = env!("CARGO_MANIFEST_DIR");
pub const MODULE: &str = "std/unicode.weir";
pub const PROBES: &str = "tests/std/unicode.weir";
pub const DEBUG_MODULE: &str = "std/debug.weir";
/// The line of the module after which everything is generated.
const MARK: &str = "// Tables written by `WEIR_BLESS=1 cargo test --test unicode`: edit tests/unicode/tables.rs, not them.";
/// The prefix of the module's header line naming the Unicode version.
const HEADER: &str = "// Unicode ";

/// A boolean property of `char`.
pub type Prop = fn(char) -> bool;

/// The boolean properties with a table, by the name their table functions start with.
pub const PROPS: [(&str, Prop); 5] = [
    ("alphabetic", char::is_alphabetic),
    ("whitespace", char::is_whitespace),
    ("numeric", char::is_numeric),
    ("lowercase", char::is_lowercase),
    ("uppercase", char::is_uppercase),
];

/// Every scalar value: the code points without the surrogates.
pub fn scalars() -> impl Iterator<Item = char> {
    (0..=0x10FFFFu32).filter_map(char::from_u32)
}

/// Whether `{:?}` writes `c` as itself inside a string or `char` literal, the quotes and the
/// backslash counted as such (std::debug escapes those, `\0`, `\t`, `\r` and `\n` itself): Rust's
/// `char::escape_debug`, which `Debug` for `str` and `char` use, escapes the rest as `\u{…}`.
pub fn debug_shown(c: char) -> bool {
    matches!(c, '\'' | '"' | '\\') || c.escape_debug().next() != Some('\\')
}

pub fn lower(c: char) -> Vec<char> {
    c.to_lowercase().collect()
}

pub fn upper(c: char) -> Vec<char> {
    c.to_uppercase().collect()
}

/// A property's three-level bitset (std::unicode's `bit`): `index[u >> 10]` numbers an 8-byte
/// chunk of `chunks`, whose byte `(u >> 7) & 7` numbers a 16-byte word of `words`, holding bit
/// `u & 127`, low bit first; the index ends after the last 1024-value block holding a member.
pub struct Bits {
    pub index: Vec<u8>,
    pub chunks: Vec<u8>,
    pub words: Vec<u8>,
}

/// The number of `item` among `seen`, appending it to `out` when new: first appearance order.
fn intern<const N: usize>(seen: &mut HashMap<[u8; N], u8>, out: &mut Vec<u8>, item: [u8; N]) -> u8 {
    let n = seen.len();
    *seen.entry(item).or_insert_with(|| {
        out.extend(item);
        u8::try_from(n).expect("at most 256 distinct chunks or words")
    })
}

fn bits(p: Prop) -> Bits {
    let member = |u: u32| char::from_u32(u).is_some_and(p);
    let last = (0..=0x10FFFFu32)
        .rev()
        .find(|&u| member(u))
        .expect("a member");
    let (mut words, mut chunks) = (HashMap::new(), HashMap::new());
    let mut t = Bits {
        index: Vec::new(),
        chunks: Vec::new(),
        words: Vec::new(),
    };
    for block in 0..=last >> 10 {
        let mut chunk = [0u8; 8];
        for (w, slot) in chunk.iter_mut().enumerate() {
            let mut word = [0u8; 16];
            for i in 0..128u32 {
                if member(block << 10 | (w as u32) << 7 | i) {
                    word[(i >> 3) as usize] |= 1 << (i & 7);
                }
            }
            *slot = intern(&mut words, &mut t.words, word);
        }
        let id = intern(&mut chunks, &mut t.chunks, chunk);
        t.index.push(id);
    }
    t
}

/// The 24-bit little-endian bytes of `v`.
fn le24(v: u32) -> [u8; 3] {
    assert!(v < 1 << 24);
    let [a, b, c, _] = v.to_le_bytes();
    [a, b, c]
}

/// A case mapping's tables (std::unicode's `case_map`): `runs`, records of two little-endian
/// `u32`s sorted by first value: that value (24 bits) with a count above it, then a step (1 or 2;
/// 0 for one value mapping to several) with a 24-bit offset above it (for step 0, the number of
/// a record of `multi`: three `u32` values, the third 0 for two).
pub struct Case {
    pub runs: Vec<u8>,
    pub multi: Vec<u8>,
}

fn case(map: fn(char) -> Vec<char>) -> Case {
    // (first, count, step, offset)
    let mut runs: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut multi = Vec::new();
    for c in scalars() {
        let (u, m) = (u32::from(c), map(c));
        if m == [c] {
            continue;
        }
        if m.len() > 1 {
            let n = u32::try_from(multi.len() / 12).expect("small");
            runs.push((u, 1, 0, n));
            for i in 0..3 {
                multi.extend(m.get(i).map_or(0, |&x| u32::from(x)).to_le_bytes());
            }
            continue;
        }
        let off = u32::from(m[0]).wrapping_sub(u) & 0xFF_FFFF;
        match runs.last_mut() {
            Some((first, count, step, o))
                if *o == off && *step != 0 && *count < 255 && {
                    let gap = u - (*first + *step * (*count - 1));
                    if *count == 1 { gap <= 2 } else { gap == *step }
                } =>
            {
                if *count == 1 {
                    *step = u - *first;
                }
                *count += 1;
            }
            _ => runs.push((u, 1, 1, off)),
        }
    }
    assert!(runs.len() < 1 << 16, "case_map's search takes 16 halvings");
    let mut bytes = Vec::new();
    for (first, count, step, off) in runs {
        bytes.extend(le24(first));
        bytes.extend([count as u8, step as u8]);
        bytes.extend(le24(off));
    }
    Case { runs: bytes, multi }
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

/// A private function `name` answering the static bytes `b`.
fn table(out: &mut String, name: &str, b: &[u8]) {
    writeln!(out, "\nfn {name}() -> &[u8] {{\n    {}\n}}", byte_string(b)).unwrap();
}

/// The Rust toolchain rust-toolchain.toml pins.
fn toolchain() -> String {
    let pin = std::fs::read_to_string(Path::new(ROOT).join("rust-toolchain.toml")).unwrap();
    let line = pin.lines().find_map(|l| l.strip_prefix("channel = "));
    line.expect("a channel line").trim_matches('"').to_string()
}

fn version() -> String {
    let (a, b, c) = char::UNICODE_VERSION;
    format!("{a}.{b}.{c}")
}

/// `src`, a generated module as committed, with its header line rewritten and `tables` writing
/// everything after its tables line.
fn generated(src: &str, tables: impl FnOnce(&mut String)) -> String {
    let (head, _) = src.split_once(MARK).expect("the tables line");
    let mut out = String::new();
    for line in head.lines() {
        match line.starts_with(HEADER) {
            true => writeln!(
                out,
                "{HEADER}{}, from Rust {}'s `char` methods.",
                version(),
                toolchain()
            ),
            false => writeln!(out, "{line}"),
        }
        .unwrap();
    }
    out.push_str(MARK);
    out.push('\n');
    tables(&mut out);
    out
}

/// `src`, std/unicode.weir as committed, with its header line and generated tables rewritten.
pub fn module(src: &str) -> String {
    generated(src, |out| {
        for (name, p) in PROPS {
            let t = bits(p);
            table(out, &format!("{name}_index"), &t.index);
            table(out, &format!("{name}_chunks"), &t.chunks);
            table(out, &format!("{name}_words"), &t.words);
        }
        for (name, map) in [("lower", lower as fn(char) -> Vec<char>), ("upper", upper)] {
            let t = case(map);
            table(out, &format!("{name}_runs"), &t.runs);
            table(out, &format!("{name}_multi"), &t.multi);
        }
    })
}

/// `src`, std/debug.weir as committed, with its header line and `debug_shown`'s bitset (in
/// std::unicode's layout, read by std::debug's `shown`) rewritten.
pub fn debug_module(src: &str) -> String {
    generated(src, |out| {
        let t = bits(debug_shown);
        table(out, "shown_index", &t.index);
        table(out, "shown_chunks", &t.chunks);
        table(out, "shown_words", &t.words);
    })
}

/// What `answer` weighs, in properties' worth of interpreter fuel: `is_alphanumeric` is two
/// lookups, a case mapping a search and an iterator.
const WEIGHT: [usize; 8] = [1, 1, 1, 2, 1, 1, 4, 4];
/// The weight of the probes one run takes: `main` and each `#[test]` stay within the default
/// fuel of a `weir run` with room to spare.
const BUDGET: usize = 6000;

/// The probes of question `q` (`answer`'s numbering): for a property, the two values on either
/// side of each edge of its ranges (a range's first value and the one before it, its last and the
/// one after it); for a case mapping, each record's first value and the one before it, its last
/// and the one after it; and for each, the ends of ASCII, the surrogates and the code space.
fn probes() -> Vec<(char, u32)> {
    let mut out = Vec::new();
    let props: [Prop; 6] = [
        char::is_alphabetic,
        char::is_whitespace,
        char::is_numeric,
        char::is_alphanumeric,
        char::is_lowercase,
        char::is_uppercase,
    ];
    for (q, p) in props.into_iter().enumerate() {
        let mut set = BTreeSet::new();
        for u in 1..=0x10FFFFu32 {
            let at = |u: u32| char::from_u32(u).is_some_and(p);
            if at(u) != at(u - 1) {
                set.extend([u - 1, u]);
            }
        }
        out.push((q as u32, set));
    }
    for (q, map) in [(6, lower as fn(char) -> Vec<char>), (7, upper)] {
        let mut set = BTreeSet::new();
        for r in case(map).runs.chunks(8) {
            let first = u32::from_le_bytes([r[0], r[1], r[2], 0]);
            let last = first + u32::from(r[4]) * (u32::from(r[3]) - 1);
            set.extend([first.saturating_sub(1), first, last, last + 1]);
        }
        out.push((q, set));
    }
    let ends = [0, 0x7F, 0x80, 0xD7FF, 0xE000, 0x10FFFF];
    (out.into_iter())
        .flat_map(|(q, mut set)| {
            set.extend(ends);
            set.into_iter()
                .filter_map(move |u| Some((char::from_u32(u)?, q)))
        })
        .collect()
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(FNV_PRIME)
}

/// tests/std/unicode.weir's `answer`: `h` with `c`'s answer to question `q` mixed in.
fn answer(h: u64, c: char, q: u32) -> u64 {
    let props = [
        c.is_alphabetic(),
        c.is_whitespace(),
        c.is_numeric(),
        c.is_alphanumeric(),
        c.is_lowercase(),
        c.is_uppercase(),
    ];
    let m = match q {
        0..=5 => return mix(h, u64::from(props[q as usize])),
        6 => lower(c),
        _ => upper(c),
    };
    (m.iter()).fold(mix(h, m.len() as u64), |h, &x| {
        mix(h, u64::from(u32::from(x)))
    })
}

/// What tests/std/unicode.weir's `every` answers: every question about every scalar value.
#[allow(dead_code)] // tests/native.rs reads it, tests/unicode.rs does not
pub fn every() -> u64 {
    scalars().fold(FNV_OFFSET, |h, c| {
        (0..8).fold(mix(h, u64::from(u32::from(c))), |h, q| answer(h, c, q))
    })
}

/// What tests/std/unicode.weir's `run` answers over `probes`.
fn run(probes: &[(char, u32)]) -> u64 {
    (probes.iter()).fold(FNV_OFFSET, |h, &(c, q)| {
        answer(mix(h, u64::from(u32::from(c) | q << 24)), c, q)
    })
}

const PROGRAM: &str = r#"// std::unicode against Rust's `char` at every edge of its tables ±1, generated with
// std/unicode.weir by `WEIR_BLESS=1 cargo test --test unicode`, which computes the values below
// from Rust's answers. `main` and each `#[test]` take a slice of the probes, one run's fuel each;
// tests/native.rs runs `every`, every question about every scalar value, natively as `main`.
use std::test::{assert_eq};
use std::unicode::{CaseMapping, is_alphabetic, is_alphanumeric, is_lowercase, is_numeric, is_uppercase, is_whitespace, to_lowercase, to_uppercase};

// FNV-1a's step.
fn mix(h: u64, x: u64) -> u64 {
    (h ^ x) *% 1099511628211
}

fn flag(b: Bool) -> u64 {
    if b { 1 } else { 0 }
}

// `h` with `m`'s length and characters mixed in.
fn fold(h: u64, m: CaseMapping) -> u64 {
    let h = mix(h, u64::from(m.len()));
    for x in m { h = mix(h, u64::from(u32::from(x))) };
    h
}

// `h` with `c`'s answer to question `q` mixed in: a property (0 to 5) or a case mapping (6, 7).
fn answer(h: u64, c: char, q: u32) -> u64 {
    match q {
        0 => mix(h, flag(is_alphabetic(c))),
        1 => mix(h, flag(is_whitespace(c))),
        2 => mix(h, flag(is_numeric(c))),
        3 => mix(h, flag(is_alphanumeric(c))),
        4 => mix(h, flag(is_lowercase(c))),
        5 => mix(h, flag(is_uppercase(c))),
        6 => fold(h, to_lowercase(c)),
        _ => fold(h, to_uppercase(c)),
    }
}

// Every question about every scalar value.
fn every() -> u64 {
    let h: u64 = 14695981039346656037;
    for u in 0u32..1114112 {
        let Some(c) = char::from_u32(u) else { continue };
        h = mix(h, u64::from(u));
        for q in 0u32..8 { h = answer(h, c, q) }
    };
    h
}

// Probes `from` to `to`: little-endian `u32`s, a scalar value with its question above it.
fn run(from: usize, to: usize) -> u64 {
    let t = probes();
    let n = t.len();
    if n < 4 { return 0 };
    let last = n - 4;
    let h: u64 = 14695981039346656037;
    for i in from..to {
        let k = i *% 4;
        if k > last { return 0 };
        let r = load_le::<u32>(t, k);
        let Some(c) = char::from_u32(r & 16777215) else { return 0 };
        h = answer(mix(h, u64::from(r)), c, r >> 24);
    };
    h
}
"#;

/// tests/std/unicode.weir: `PROGRAM`, `main` and a `#[test]` per slice of the probes, each slice
/// within `BUDGET`, the probes, and the value `main` answers.
pub fn program() -> String {
    let probes = probes();
    let mut slices = vec![0];
    let mut weight = 0;
    for (i, &(_, q)) in probes.iter().enumerate() {
        weight += WEIGHT[q as usize];
        if weight > BUDGET {
            slices.push(i);
            weight = WEIGHT[q as usize];
        }
    }
    slices.push(probes.len());
    let mut out = PROGRAM.to_string();
    let main = run(&probes[..slices[1]]);
    writeln!(out, "\nfn main() -> u64 {{\n    run(0, {})\n}}", slices[1]).unwrap();
    for (n, w) in slices.windows(2).enumerate().skip(1) {
        let h = run(&probes[w[0]..w[1]]);
        let (a, b) = (w[0], w[1]);
        writeln!(
            out,
            "\n#[test]\nfn edges_{n}() with Panic, Alloc {{\n    assert_eq(run({a}, {b}), {h})\n}}"
        )
        .unwrap();
    }
    let bytes: Vec<u8> = (probes.iter())
        .flat_map(|&(c, q)| (u32::from(c) | q << 24).to_le_bytes())
        .collect();
    table(&mut out, "probes", &bytes);
    writeln!(out, "\n//> outcome: value {main}\n//> trace:").unwrap();
    out
}
