// corpus.md §5.G R-exit-with-borrow-nested ❌ R-Escape: a `return` is asked of every `with` it crosses, here the outer of two, whose `finally` reads `l`
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Nop { tail op nop() -> Int; }
handler O(b: &S) for Nop { tail nop() { 1 } finally { event(self.b.n) } }
handler Quiet for Nop { tail nop() { 2 } finally { event("q") } }
fn f(c: Bool) -> Int {
    let l = S { n: "l" };
    let r = with o = O(&l) {
        with q = Quiet { if c { destroy l; return 5 } else { o.nop() } }
    };
    destroy l;
    r
}
fn main() -> Int { f(true) }
