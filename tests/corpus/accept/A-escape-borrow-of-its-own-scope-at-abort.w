// corpus.md §5.K.207 A-escape-borrow-of-its-own-scope-at-abort ✅ R-Escape: at an op that may abort, `s` borrows `v` and both end with the scopes the abort unwinds: nothing past them sees the borrow
// The clause answers, so the run aborts nowhere. Value 3.
//~ OUTCOME value 3
effect Fx { fallible op fx(x: Int) -> Int; }
struct S: forget { r: &Int }
handler H for Fx shared { fallible fx(x: Int) { x +% 1 } }
fn main() -> Int {
    let i = 0;
    with c = H {
        let v = 2;
        let s = { let q = 1; S { r: &v } };
        i = c.fx(*s.r)
    };
    i
}
