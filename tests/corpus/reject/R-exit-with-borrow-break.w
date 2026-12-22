// corpus.md §5.G R-exit-with-borrow-break ❌ R-Escape: a `break` out of a `with` whose state's glue, run by its `finally`, reads `l`, destroyed before the `break`
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
struct G: destruct { r: &S } drop { event(self.r.n) }
effect Nop { tail op nop() -> Int; }
handler O(g: G) for Nop { tail nop() { 1 } finally { let g = self.g; destroy g } }
fn main() -> Int {
    loop {
        let l = S { n: "l" };
        let r = with o = O(G { r: &l }) {
            if o.nop() == 1 { destroy l; break 5 } else { 2 }
        };
        destroy l;
        break r
    }
}
