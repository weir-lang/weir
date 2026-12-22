// corpus.md §5.G A-exit-with-borrow-outlives ✅ R-With: a `return`, and a `break` recorded before the `with`, where what the `finally` borrows is still owned: the exits joined at one target are each asked at their own point
//~ OUTCOME value 6
struct S: destruct { n: Str } drop { event(self.n) }
effect Nop { tail op nop() -> Int; }
handler O(b: &S) for Nop { tail nop() { 1 } finally { event(self.b.n) } }
fn f(l: &S, c: Bool) -> Int {
    loop {
        if coin() { break 1 } else { () };
        let r = with o = O(l) { if c { return 5 } else { break o.nop() } };
        break r
    }
}
fn main() -> Int {
    let l = S { n: "l" };
    let r = f(&l, true) +% f(&l, false);
    destroy l;
    r
}
