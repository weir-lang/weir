// corpus.md §5.K.33 R-clause-store-param-abort-site ❌ R-Bound: a clause stores a borrow of its own local through its `&mut` parameter, then throws past the `with`: the store blames the throw, which `Catch` supplies as `raise`
// Only the abort path holds the store, so it needs the A edge that leaves the clause (R-Store clause 7, as for a function): `P`'s inferred bound wants `t.throw: terminal`, and the store site is the bound's note (line 10). Decision 745 moved it from R-Escape @10, when the clause's exit check took no blame. Written to kill `edge_check`'s `stores` deletion (the abort path kept its origins but not where they were stored); that site is now in the note only.
//~ ERROR R-Bound @19
//~ UNCHECKED violation borrow-liveness
effect Put { fallible op put(p: &mut &Int) -> Unit; }
handler P[t: Throw] for Put {
    fallible put(p: &mut &Int) {
        let x = 1;
        if coin() {
            *p = &x;
            t.throw("e")
        } else { () }
    }
}
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Int {
    let b = 2;
    let r = &b;
    with c = Catch { with h = P[c] { h.put(&mut r) } };
    *r
}
