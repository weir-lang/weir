// corpus.md §5.G R-exit-with-borrow-continue ❌ R-Escape: a `continue` out of a `with` whose `finally` reads `l`, destroyed before the `continue`
//~ ERROR R-Escape @14
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Nop { tail op nop() -> Int; }
handler O(b: &S) for Nop { tail nop() { 1 } finally { event(self.b.n) } }
fn main() -> Int {
    let i = 0;
    loop {
        i = i +% 1;
        if i > 2 { break i } else { () };
        let l = S { n: "l" };
        let r = with o = O(&l) {
            if i == 1 { destroy l; continue } else { o.nop() }
        };
        destroy l;
        i = i +% r
    }
}
