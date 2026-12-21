// corpus.md §5.K R-store-trait-canon-row-lends ❌ R-Store: a canonical handler of a trait effect whose clause row names a lending effect hands out its Δ_inst capability's lent `&mut &Int` from an op declaring no origins; `g`, handed the trait capability, stores a borrow of its own local through the result
// Where the bound's clause row names an effect with a lending op, the trait op's result may borrow the Δ_inst states (R-HandOut clauses 5, 7), which the capability's state stands for where its provider is unknown, outer storage of `g` (R-Store clauses 6, 15). Borrow-liveness monitor (DesignReview's b01).
//~ ERROR R-Store @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
effect Sl<Self_> { tail op slot(__self: &mut Self_) -> &mut &Int row {E}; }
handler SlInt[c: E] for Sl<Int> { tail slot(__self: &mut Int) { c.get() } }
canon Sl<Int> = SlInt;
fn g[t: Sl<Int>]() -> Unit { let y = 5; let s = 0; let q = t.slot(&mut s); *q = &y; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        with t = canon Sl<Int>[h] { g[t]() };
        let w = 9;
        h.rd()
    }
}
