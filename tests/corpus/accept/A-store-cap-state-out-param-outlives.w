// corpus.md §5.K A-store-cap-state-out-param-outlives ✅ value 5: `put`, handed the capability, stores the borrow it is given through the `&mut` `fill` hands out by an out-parameter; `main`'s `x` outlives the `with` and every read of it
// The neighbour of R-store-cap-state-out-param: what the call hands lands where the capability lends, in `r`, whose readers `x` outlives (R-Store clauses 4, 15).
// --- shared setup ---
effect E { tail op fill(o: &mut Option<&mut &Int>) -> Unit; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail fill(o: &mut Option<&mut &Int>) { *o = Some<&mut &Int>(reb(*self.k)); () } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit {
    let o: Option<&mut &Int> = None<&mut &Int>();
    e.fill(&mut o);
    match o { Some(q) => { *q = p; () }, None => () }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let x = 5;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { put[h](&x); h.rd() }
}
