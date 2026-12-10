// corpus.md §5.K.60 A-clause-answer-released-at-abort ✅ R-Owner: a `once` clause releases the `with`'s value, an arena, where it drops it without a `destroy`: at a throw past it while it owns it on only some paths, or at a discarded `resume`
// Under a `forget` answer bound the clause's `R` may be an owner, so dropping it releases one (R-Owner clauses 8, 10): `Partly`'s `r` is destroyed on the `if`'s dead branch only, so the throw releases it; `Discard`'s `resume` value is released where the statement drops it. The control-conformance oracle reads those releases at the throw and at the `resume`, which the check visits (decision 3140; WEIR_MUT_SEED=1 mutant 73578 of decision 2964's accept case). Value 0.
//~ OUTCOME value 0
effect Q { once op a() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler Partly[e: Throw, al: Alloc] for Q { once a() cont k {
    let r = resume k(());
    if false { destroy r; } else { () };
    e.throw("x")
} }
handler Discard[e: Throw, al: Alloc] for Q { once a() cont k {
    resume k(());
    e.throw("x")
} }
fn partly[al: Alloc]() -> Int {
    let a = arena[al]();
    with c = Catch {
        let d = with h = Partly[c, al] { h.a(); a };
        forget d;
        1
    }
}
fn discarded[al: Alloc]() -> Int {
    let a = arena[al]();
    with c = Catch {
        let d = with h = Discard[c, al] { h.a(); a };
        forget d;
        1
    }
}
fn main[al: Alloc]() -> Int { partly[al]() +% discarded[al]() }
