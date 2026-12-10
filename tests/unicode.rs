//! std::unicode's tables (systems.md §23.7), std::debug's escape table and the program probing
//! std::unicode are generated from the pinned toolchain's `char` methods by
//! tests/unicode/tables.rs; std::ucd's and std::width's tables and the programs probing them,
//! from the Unicode Character Database files in tests/unicode/ucd/ (at the toolchain's
//! version, which the generator checks) by tests/unicode/ucd.rs. `WEIR_BLESS=1 cargo test
//! --test unicode` rewrites the `// Unicode` header line of each module and the tables after
//! its `// Tables written by` line, and tests/std/unicode.weir, tests/std/ucd_tables.weir and
//! tests/std/width_tables.weir; without it, a committed file that differs fails. The tables
//! read back from std/unicode.weir answer as Rust does for every scalar value; each module's
//! own lookup code is run by its probing program (`weir run`, and natively in
//! `std_programs_differential`) at each edge of the tables ±1, and natively over every scalar
//! value (tests/native.rs `unicode_every_scalar_native`, `ucd_every_scalar_native`,
//! `width_every_scalar_native`); std::debug's by tests/std/debug_escapes.weir.
//! Tier: check.

mod common;
#[path = "unicode/tables.rs"]
mod tables;
#[path = "unicode/ucd.rs"]
mod ucd;

use std::path::Path;

use tables::{
    Bits, Case, DEBUG_MODULE, MODULE, PROBES, PROPS, ROOT, debug_module, debug_shown, lower,
    module, program, scalars, upper,
};
use ucd::{
    UCD_MODULE, UCD_PROBES, WIDTH_MODULE, WIDTH_PROBES, ucd_module, ucd_program, width_module,
    width_program,
};

/// std/unicode.weir's, std/debug.weir's, std/ucd.weir's and std/width.weir's tables and the
/// programs probing them are what these generators write.
#[test]
fn generated_files_are_current() {
    let read = |file: &str| {
        std::fs::read_to_string(Path::new(ROOT).join(file)).expect("read a generated module")
    };
    let mut stale = Vec::new();
    for (file, want) in [
        (MODULE, module(&read(MODULE))),
        (DEBUG_MODULE, debug_module(&read(DEBUG_MODULE))),
        (PROBES, program()),
        (UCD_MODULE, ucd_module(&read(UCD_MODULE))),
        (WIDTH_MODULE, width_module(&read(WIDTH_MODULE))),
        (UCD_PROBES, ucd_program()),
        (WIDTH_PROBES, width_program()),
    ] {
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
        "{stale:?} differ from what tests/unicode.rs generates (`WEIR_BLESS=1 cargo test --test unicode` rewrites them)"
    );
}

/// The bytes of the table function `name` in the module text `src`.
fn read_table(src: &str, name: &str) -> Vec<u8> {
    let head = format!("fn {name}() -> &[u8] {{\n    b\"");
    let at = src.find(&head).unwrap_or_else(|| panic!("no table {name}")) + head.len();
    let lit = &src[at..at + src[at..].find('"').expect("closing quote")];
    let mut out = Vec::new();
    let mut rest = lit.as_bytes();
    while let Some((&x, tail)) = rest.split_first() {
        rest = tail;
        if x == b'\\' {
            let (hex, tail) = rest.split_at(3);
            assert_eq!(hex[0], b'x', "only \\xHH escapes");
            let hex = std::str::from_utf8(&hex[1..]).unwrap();
            out.push(u8::from_str_radix(hex, 16).unwrap());
            rest = tail;
        } else {
            out.push(x);
        }
    }
    out
}

/// std::unicode's `bit`.
fn bit(t: &Bits, u: u32) -> bool {
    let u = u as usize;
    let Some(&chunk) = t.index.get(u >> 10) else {
        return false;
    };
    let Some(&word) = t.chunks.get(chunk as usize * 8 + (u >> 7 & 7)) else {
        return false;
    };
    (t.words.get(word as usize * 16 + (u >> 3 & 15))).is_some_and(|b| b >> (u & 7) & 1 == 1)
}

fn u24(t: &[u8], k: usize) -> u32 {
    u32::from_le_bytes([t[k], t[k + 1], t[k + 2], 0])
}

/// std::unicode's `case_map`.
fn case_map(t: &Case, c: char) -> Vec<char> {
    let u = u32::from(c);
    let (mut lo, mut hi) = (0, t.runs.len() / 8);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match u24(&t.runs, mid * 8) <= u {
            true => lo = mid + 1,
            false => hi = mid,
        }
    }
    let Some(k) = lo.checked_sub(1).map(|i| i * 8) else {
        return vec![c];
    };
    let (off, count, step, to) = (
        u - u24(&t.runs, k),
        u32::from(t.runs[k + 3]),
        u32::from(t.runs[k + 4]),
        u24(&t.runs, k + 5),
    );
    let scalar = |x: u32| char::from_u32(x).expect("a scalar value");
    match step {
        0 if off == 0 => {
            let m = to as usize * 12;
            let all = [0, 4, 8].map(|i| u24(&t.multi, m + i));
            all.into_iter().filter(|&x| x != 0).map(scalar).collect()
        }
        0 => vec![c],
        _ if off % step != 0 || off / step >= count => vec![c],
        _ => vec![scalar(u.wrapping_add(to) & 0xFF_FFFF)],
    }
}

/// The tables read back from the committed module give Rust's answer for every scalar value.
#[test]
fn tables_answer_as_rust_for_every_scalar() {
    let src = std::fs::read_to_string(Path::new(ROOT).join(MODULE)).expect("read module");
    let bits = |name: &str| Bits {
        index: read_table(&src, &format!("{name}_index")),
        chunks: read_table(&src, &format!("{name}_chunks")),
        words: read_table(&src, &format!("{name}_words")),
    };
    let case = |name: &str| Case {
        runs: read_table(&src, &format!("{name}_runs")),
        multi: read_table(&src, &format!("{name}_multi")),
    };
    let props = PROPS.map(|(name, p)| (name, p, bits(name)));
    let maps = [("lower", lower as fn(char) -> Vec<char>), ("upper", upper)]
        .map(|(name, m)| (name, m, case(name)));
    let mut wrong = Vec::new();
    for c in scalars() {
        for (name, p, t) in &props {
            if bit(t, u32::from(c)) != p(c) {
                wrong.push(format!("{name} of U+{:04X}", u32::from(c)));
            }
        }
        for (name, m, t) in &maps {
            if case_map(t, c) != m(c) {
                wrong.push(format!("{name} of U+{:04X}", u32::from(c)));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "{} answers differ from Rust's: {:?}",
        wrong.len(),
        &wrong[..wrong.len().min(20)]
    );
}

/// std::debug's escape table read back from the committed module says, for every scalar value,
/// whether Rust's `{:?}` writes it as itself.
#[test]
fn debug_table_answers_as_rust_for_every_scalar() {
    let src = std::fs::read_to_string(Path::new(ROOT).join(DEBUG_MODULE)).expect("read module");
    let t = Bits {
        index: read_table(&src, "shown_index"),
        chunks: read_table(&src, "shown_chunks"),
        words: read_table(&src, "shown_words"),
    };
    let wrong: Vec<String> = scalars()
        .filter(|&c| bit(&t, u32::from(c)) != debug_shown(c))
        .map(|c| format!("U+{:04X}", u32::from(c)))
        .collect();
    assert!(
        wrong.is_empty(),
        "{} answers differ from Rust's: {:?}",
        wrong.len(),
        &wrong[..wrong.len().min(20)]
    );
}
