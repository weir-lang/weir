// corpus.md §5.S.5 A-owned-cell-gen-set-box ✅ value 1: `gen_set` replaces a pool node holding a `Box` (decision 7750)
// `Gen` nodes are left as they are: nothing borrows into a node (R-GenCheck clause 6), so the swap frees nothing a borrow reaches (OwnedCell hunt h46).
//~ OUTCOME value 1
//~ TRACE
struct N: forget { k: Int }
struct P: forget { bx: Box[heap] N }
fn main[al: Alloc, pn: Panic]() -> Int { let p = pool[al](); let g: Gen[p] P = gen_new(p, P { bx: new[al] N { k: 1 } }); let k = (*[pn] g).bx.k; let old = gen_set[pn](g, P { bx: new[al] N { k: 2 } }); destroy old; let back = gen_free[pn](p, g); match back { P(b) => destroy b }; destroy p; k }
