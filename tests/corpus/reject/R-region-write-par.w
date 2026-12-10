// corpus.md §5.D.1 R-region-write-par ❌ R-Par
// `par` branches share what is bound outside the `par`: writing a pool node bound outside through a handle is a write of shared storage (decision 233).
//~ ERROR R-Par @11
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, pn: Panic] for E shared cross {
    tail run() {
        let p = pool[al]();
        let g = gen_new(p, Node { v: 0 });
        par[th] i in 0..2 { let o = gen_set[pn](g, Node { v: i }); () };
        let v = gen_get[pn](g).v;
        destroy p;
        v
    }
}
fn main[th: Threads, al: Alloc, pn: Panic]() -> Int { with c = C[th, al, pn] { c.run() } }
