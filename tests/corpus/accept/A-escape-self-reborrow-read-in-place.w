// corpus.md §5.S.2 A-escape-self-reborrow-read-in-place ✅ value 42: R-escape-self-reborrow-handed's neighbour, `*s.p` read where `s` lives, never handed on (decision 13430)
// `s` depends on itself (R-Escape clause 4) and is owned at the read. Rust accepts it.
//~ OUTCOME value 42
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Pt }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s = S { p: &z, w: &mut o };
    s.p = &(*s.w).x;
    *s.p +% 1
}
