// corpus.md §5.D.1 R-pool-get-noncopy ❌ W-Move
// `gen_get[pa](g)` copies the node whole and requires `T: copy`; reading a non-`copy` struct through `gen_get` is W-Move (`UNCHECKED violation object-liveness`).
//~ ERROR W-Move @12
//~ ERROR W-Move @22
//~ UNCHECKED violation object-liveness
struct Boxed: forget { v: Int }
fn scalar_noncopy[al: Alloc, pn: Panic, fr: Free]() -> Int {
    let p = pool[al]();
    let g_ok = gen_new(p, 1);
    let _ok = gen_get[pn](g_ok);
    let g = gen_new(p, rc[al](4));
    let r = gen_get[pn](g);
    destroy p;
    let v = *r; destroy r; v
}
fn main[al: Alloc, pn: Panic, fr: Free]() -> Int {
    if coin() {
        scalar_noncopy[al, pn, fr]()
    } else {
        let p = pool[al]();
        let g = gen_new(p, Some<Boxed>(Boxed { v: 4 }));
        let o = gen_get[pn](g);
        destroy p;
        match o { Some(b) => b.v, None => 0 }
    }
}
