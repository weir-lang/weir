// corpus.md §5.W.23 R-align-not-pow2 ❌ W-Align: `align(48)`: an alignment is a power of two
// W-Align is reported at the attribute and the declaration is otherwise laid out as without it.
//~ ERROR W-Align @4
struct S: forget copy align(48) { a: u8 }
fn main() -> Int {
    let s = S { a: 1u8 };
    from<u8, Int>(s.a)
}
