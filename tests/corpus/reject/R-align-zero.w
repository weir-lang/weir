// corpus.md §5.W.23 R-align-zero ❌ W-Align: `align(0)`: no alignment is 0; the least is 1
// W-Align is reported at the attribute and the declaration is otherwise laid out as without it.
//~ ERROR W-Align @4
struct S: forget copy align(0) { a: u8 }
fn main() -> Int {
    let s = S { a: 1u8 };
    from<u8, Int>(s.a)
}
