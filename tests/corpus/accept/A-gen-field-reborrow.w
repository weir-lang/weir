// corpus.md §5.K.34 A-gen-field-reborrow ✅ R-GenCheck clause 6: `&*(*[pa] g).r` of a field `r: &T` borrows what the field points to, not the node, so it outlives the node's `gen_free`
//~ OUTCOME value 15
struct N: forget copy { r: &Int }
struct Q: forget copy { v: Int }
struct M: forget copy { q: &Q }
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 7;
    let q = Q { v: 8 };
    let p = pool[al]();
    let g = gen_new(p, N { r: &n });
    let r = &*(*[pn] g).r;
    let gone = gen_free[pn](p, g);
    let p2 = pool[al]();
    let h = gen_new(p2, M { q: &q });
    let f = &(*[pn] h).q.v;
    let v = *r +% *f;
    destroy p;
    destroy p2;
    v
}
