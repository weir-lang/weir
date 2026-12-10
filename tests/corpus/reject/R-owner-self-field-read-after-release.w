// corpus.md §5.L.4 R-owner-self-field-read-after-release ❌ R-Escape: a drop glue or handler `finally` body releases the owner field, then reads or writes in place a copy `self` field typed in `home`/`_` (`Ref[home]`, `Gen[home]`, `Ref[_]`, `Gen[_]`)
// Decision 2946 (hole). A copy `self` field read in place in glue or `finally` made no dependency node, so a read through it after the owner field was released was not judged; now a decomposed `self` field read checks the owners of its type's regions. Shapes: glue reading a `Ref[home]` after an arena's and a tracked arena's release, glue writing through it, glue reading a `Gen[home]` after a pool's release, a `finally` reading a `Ref[_]` after a tracked arena's and a `Gen[_]` after a pool's release. The base checker accepted every shape. Unchecked, the node is read after its region was released (region-liveness monitor; alone, the tracked shapes trip object-liveness).
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ ERROR R-Escape @19
//~ ERROR R-Escape @23
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int }
struct NodeW: forget { key: Int }
struct WA: destruct { r: Ref[home] Node, a: Arena } drop { let a = self.a; destroy a; let k = (*self.r).key; event("x") }
struct WT: destruct { r: Ref[home] Node, t: Tracked } drop { let t = self.t; destroy t; let k = (*self.r).key; event("x") }
struct WW: destruct { r: Ref[home] NodeW, t: Tracked } drop { let t = self.t; destroy t; (*self.r).key = 5 }
struct WG: destruct { g: Gen[home] Node, nodes: Pool } drop[pn: Panic] { let p = self.nodes; destroy p; let v = gen_get[pn](self.g).key; event("x") }
effect Get { tail op get() -> Int; }
handler KR(r: Ref[_] Node, t: Tracked) for Get {
    tail get() { (*self.r).key }
    finally { let t = self.t; destroy t; let k = (*self.r).key; event("x") }
}
handler KG[pn: Panic](g: Gen[_] Node, nodes: Pool) for Get {
    tail get() { 1 }
    finally { let p = self.nodes; destroy p; let v = gen_get[pn](self.g).key; event("x") }
}
fn glue_arena[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { key: 1 });
    let w = WA { r: r, a: a };
    destroy w;
    0
}
fn glue_tracked[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Node { key: 1 });
    let w = WT { r: r, t: t };
    destroy w;
    0
}
fn glue_write[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, NodeW { key: 1 });
    let w = WW { r: r, t: t };
    destroy w;
    0
}
fn glue_gen[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 3 });
    let c = WG { g: g, nodes: q };
    destroy[pn] c;
    0
}
fn finally_ref[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Node { key: 1 });
    with k = KR(r, t) { k.get() }
}
fn finally_gen[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 3 });
    with k = KG[pn](g, q) { k.get() }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    glue_arena[al]() +% glue_tracked[al]() +% glue_write[al]() +% glue_gen[al, pn]() +% finally_ref[al]() +% finally_gen[al, pn]()
}
