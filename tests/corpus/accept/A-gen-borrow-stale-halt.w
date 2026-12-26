// corpus.md §5.K.34 A-gen-borrow-stale-halt ✅ R-GenCheck clause 6: `&*(*[pa] g).r` checks `g` as a read of the node does: of one that is gone it raises on `pa`
// Found by the mutator (`stmt-copy` of A-gen-field-reborrow): the interpreter's `generation` monitor fired where the panic was due.
//~ OUTCOME value 7
//~ TRACE stale pool handle
struct N: forget copy { r: &Int }
handler Zero for Panic { raise panic(m: Str) { event(m); 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 7;
    let p = pool[al]();
    let g = gen_new(p, N { r: &n });
    let live = &*(*[pn] g).r;
    let gone = gen_free[pn](p, g);
    let got = with c = Zero { let r = &*(*[c] g).r; *r };
    let v = *live +% got;
    destroy p;
    v
}
