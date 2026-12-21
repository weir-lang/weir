// corpus.md §5.K R-store-cap-state-out-param ❌ R-Store: `fill` hands out the `&mut` a `Box` field holds through an out-parameter (`*o = Some(reb(*self.k))`), and `g`, handed only the capability, stores a borrow of its own block local through it; `rd` reads it after the block
// A capability's holder positions are those of what its ops hand out, `&mut` parameters' pointees as well as results, and its parameter's state, outer storage, stands for them (R-Store clauses 6, 14, 15; decision 15324's route 1). Borrow-liveness monitor.
//~ ERROR R-Store @14
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op fill(o: &mut Option<&mut &Int>) -> Unit; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail fill(o: &mut Option<&mut &Int>) { *o = Some<&mut &Int>(reb(*self.k)); () } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
fn g[e: E]() -> Int {
    {
        let x = 5;
        let o: Option<&mut &Int> = None<&mut &Int>();
        e.fill(&mut o);
        match o { Some(q) => { *q = &x; () }, None => () };
        0
    };
    let y = 9;
    e.rd()
}
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { g[h]() }
}
