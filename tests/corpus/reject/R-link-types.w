// corpus.md §5.W.27 R-link-types ❌ W-Link: a linked extern passes integers, floats, `Bool`, `Str`, views and pointers (or `Option`s of pointers) to C-laid-out storage, and returns integers, floats, `Bool`, `Unit` or a `Ptr[foreign]`
// A struct crosses behind a pointer and only when each field is C storage, which a `Bool`, whose byte C could write as 2, is not; an `Option` of no pointer has no null to stand for `None`; Weir's `char` is a Unicode scalar value no C function promises; a callback needs a trampoline; a `Str` result would claim static data C does not promise. Each is W-Link at its type (research/ffi.md §8 steps 4, 5). Decision 5040: a `&Slice u8` view was refused here before step 2, which passes it as its address and length.
//~ ERROR W-Link @11
//~ ERROR W-Link @12
//~ ERROR W-Link @13
//~ ERROR W-Link @14
//~ ERROR W-Link @15
//~ ERROR W-Link @16
struct P: forget copy { a: i32, b: Bool }
extern "C" fn c_p(
    p: P,
    v: Option<i32>,
    c: char,
    f: fn(i32) -> i32,
    s: &P,
) -> Str with {} link "c_p" { "a" }
fn main() -> Int {
    let p = P { a: 1i32, b: true };
    let s = c_p(p, Some<i32>(1i32), 'z', |x: i32| -> i32 { x }, &p);
    wrap<usize, Int>(str_len(s))
}
