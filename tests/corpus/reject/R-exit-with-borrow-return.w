// corpus.md §5.G R-exit-with-borrow-return ❌ R-Escape: a `return` out of a `with` whose `finally` reads what it borrows, after `l` was destroyed; it was accepted, and read `l` freed
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Nop { tail op nop() -> Int; }
handler O(b: &S) for Nop { tail nop() { 1 } finally { event(self.b.n) } }
fn f(c: Bool) -> Int {
    let l = S { n: "l" };
    let r = with o = O(&l) {
        if c { destroy l; return 5 } else { o.nop() }
    };
    destroy l;
    r
}
fn main() -> Int { f(true) }
