// corpus.md §5.D.1 A-loan-closures-own-capability-is-left-a-live-borrow ✅ the closure stores its parameter where its own capability lends, twice, and nothing writes what it borrows
//~ OUTCOME value 4
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: &mut &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } }
fn main() -> Int {
    let z = 1;
    let r = &z;
    let s = &mut r;
    let n = 4;
    with h = H(&mut s) { let c = fn[e: E] |o: &Int| -> Unit { let q = e.get(); *q = o; () }; c[h](&n); c[h](&n); h.rd() }
}
