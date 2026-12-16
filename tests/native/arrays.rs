//! Inline arrays natively (R-Array): an `Array[n] T` is an in-memory `{ [n x T] }` row, its
//! elements reached through their addresses. Each program is built at -O0 and -O2 against the
//! interpreter.

use super::in_slice;

/// Element reads, writes and borrows, `array_repeat` of 0, 1 and 1024 elements, copies and
/// by-value parameters and results, arrays in struct fields, enum payloads, a box and generic
/// instances, a view through `std::slice` and `simd_load`, arrays of `i16`, `u8`, `f64` and
/// `Bool` (`arrays.w`); every `[p]` element site past the end halting `"index out of bounds: the
/// len is <n> but the index is <i>" at <site>` (`array_traps.w`, decisions 4441–4442);
/// destruction in index order, of an array alone, in a field, a box, an enum
/// payload and a generic instance, and an array of boxes freed (`array_drops.w`); arrays of
/// arrays copied, replaced and returned by value, and a `u8` array viewed as `&Slice u8`
/// (`array_nest.w`); an array live across a suspension and an array whose glue suspends
/// (`array_suspend.w`).
#[test]
fn arrays_differential() {
    super::all_in_slice(&[
        ("arrays.w", include_str!("arrays.w")),
        ("array_traps.w", include_str!("array_traps.w")),
        ("array_drops.w", include_str!("array_drops.w")),
        ("array_nest.w", include_str!("array_nest.w")),
        ("array_suspend.w", include_str!("array_suspend.w")),
    ]);
}

/// The proved form checks nothing: `total`'s loop reads `array_get(a, i)` the checker proved
/// in bounds, so its function compares only the loop's own `i < 4` (`icmp ult`), never the
/// `[p]` form's `i >= n` (`icmp uge`).
#[test]
fn proved_array_get_checks_nothing() {
    let ir = super::emit_ir(include_str!("arrays.w"));
    let body = (ir.split("\ndefine "))
        .find(|f| f.lines().next().is_some_and(|l| l.contains("@w.fn_total.")))
        .unwrap_or_else(|| panic!("no `total` in the IR"));
    assert!(
        body.contains("icmp ult"),
        "no loop test in `total`:\n{body}"
    );
    assert!(
        !body.contains("icmp uge"),
        "a bounds check in `total`:\n{body}"
    );
}

/// An array at the length limit (2^20 elements, 1 MiB) is built by `array_repeat`, held in a
/// struct passed and returned by value, written and read at its last element.
#[test]
fn array_at_max_by_value_differential() {
    let src = r#"
struct Holder: forget { tag: Int, on: Array[1048576] Bool }
fn make(t: Int) -> Holder { Holder { tag: t, on: array_repeat(false, 1048576usize) } }
fn flip[p: Panic](h: Holder) -> Holder {
    let g = h;
    let _ = array_replace[p](&mut g.on, 1048575usize, true);
    g
}
fn main[p: Panic]() -> Int {
    let h = flip[p](make(7));
    if array_get[p](&h.on, 1048575usize) { h.tag } else { 0 }
}
"#;
    in_slice("array-at-max-by-value", src);
}

/// `main` returning an array prints what the interpreter shows, `[v0, v1, …]`: elements of
/// `i32` (negative), `u64` (past `i64`), `f32`, `Bool`, `Str` (quoted, escaped), a `copy`
/// struct (`P { .. }`) and `Unit`, and an array of arrays of `u8` level by level.
#[test]
fn array_main_value_differential() {
    super::all_in_slice(&[
        (
            "main-i32",
            "fn main() -> Array[3] i32 { [1i32, 0i32 -% 2i32, 3i32] }",
        ),
        (
            "main-u64",
            "fn main() -> Array[2] u64 { [18446744073709551615u64, 7u64] }",
        ),
        (
            "main-f32",
            "fn main() -> Array[3] f32 { [1.5f32, 0.1f32, 3.0f32] }",
        ),
        ("main-bool", "fn main() -> Array[2] Bool { [true, false] }"),
        (
            "main-str",
            r#"fn main() -> Array[3] Str { ["a", "b\n", "q\"x"] }"#,
        ),
        (
            "main-struct",
            "struct P: forget copy { x: Int }
fn main() -> Array[2] P { array_repeat(P { x: 1 }, 2usize) }",
        ),
        ("main-unit", "fn main() -> Array[2] Unit { [(), ()] }"),
        (
            "main-nested",
            "fn main() -> Array[2] Array[3] u8 { [[1u8, 2u8, 255u8], array_repeat(7u8, 3usize)] }",
        ),
    ]);
}
