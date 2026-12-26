// corpus.md §5.W.3 R-entry-fact-node-by-other-handle ❌ R-EntryFact: a node's field read through a borrow of its handle is no term, so a write by the handle's own name leaves no fact of it
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
struct N: forget copy { v: Int, n: Int }
struct St<H: forget portable owned>: forget { r: H, k: Int }
fn need(x: Int) -> Int requires x < 10 { x }
fn main[al: Alloc]() -> Int {
    let acc = 0; let a = arena[al](); let s = St<Ref[a] N> { r: alloc_ref(a, N { v: 1, n: 2 }), k: 3 };
     let p = &s.r; if (**p).v < 10 { { s.r.v = 99; }; acc = need((**p).v); } else { () };
     acc
}
