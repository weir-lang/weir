// corpus.md §5.K R-store-in-what-a-trait-op-put-in-an-argument ❌ R-Store: `t.fill` may put in `o` what `E` lends, by its row, so `*q = &y` is a store there
//~ ERROR R-Store @11
//~ UNCHECKED violation borrow-liveness
enum Sl2: forget { Some2(&mut &Int), None2 }
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
effect Tr<Self_> { tail op fill(s: &mut Self_, o: &mut Sl2) -> Unit row {E}; }
handler TI[c: E] for Tr<Int> { tail fill(s: &mut Int, o: &mut Sl2) { *o = Some2(c.get()) } }
canon Tr<Int> = TI;
fn g[t: Tr<Int>]() -> Unit { let y = 5; let s = 0; let o = None2; t.fill(&mut s, &mut o); match o { Some2(q) => { *q = &y; () }, None2 => () } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        with t = canon Tr<Int>[h] { g[t]() };
        let w = 9;
        h.rd()
    }
}
