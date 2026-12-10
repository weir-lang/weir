// corpus.md §5.W.23 R-align-past-page ❌ W-Align: `align(8192)`: past the page (4096), which W-Align caps (systems.md §19.1)
// W-Align is reported at the attribute and the declaration is otherwise laid out as without it.
//~ ERROR W-Align @4
struct S: forget copy align(8192) { a: u8 }
fn main() -> Int {
    let s = S { a: 1u8 };
    from<u8, Int>(s.a)
}
