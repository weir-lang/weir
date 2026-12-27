// corpus.md §5.K.208 W-explicit-drop-guard-of-a-node-check-destroys ❌ W-ExplicitDrop, W-Move: the check of a dereference `*[c] g` aborts to its `with`, and its guard destroyed the pool that the value's path keeps
// A node's check may abort as a call may (R-GenCheck, R-Edge clause 6).
//~ ERROR W-ExplicitDrop @10
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
handler Z for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al](); let g = gen_new(p, 1);
    gen_free[pn](p, g);
    let got = with c = Z { let r = *[c] g on_abort { destroy p }; r };
    destroy p;
    got
}
