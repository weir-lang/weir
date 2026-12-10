// corpus.md §5.L.4 R-owner-generic-field-after-owner ❌ R-Escape: R-owner-field-before-homed with the later field typed by a non-copy type parameter `t: T`, instantiated to a value in `home` (`S<Box[a] P>`, `S<Watcher[q]>`, `S<Rc[tr] P>`), and a glue or handler `finally` body destroying `self.t` after releasing the owner field
// Decision 2945 (hole). A field whose type names a non-copy type parameter was judged at its declared type, which names no region, so `S<Box[a] P>` destroyed its `t` after its owner field released `home`; now such a field counts as possibly in `home`: R-Escape (R-Owner before decision 3020, which made each destruction a use of the field where it runs) at the field declaration (no `drop` body, one leaving the fields, or one releasing the owner and leaving `t`), R-Escape at a glue or `finally` body's read of `self.t` after the release. Shapes: an arena box, a pool `Watcher`, a tracked `Rc`, a glue leaving the fields, a glue releasing the owner, a glue destroying `t` after the owner, a handler `finally` doing so. The base checker accepted every shape. Unchecked, the arena is released with the box live (region-liveness monitor; alone, the `Rc` shape trips object-liveness). The cost: `S<Box[heap] P>`, clean, is rejected too.
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ ERROR R-Escape @17
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Escape @23
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct Node: forget copy { key: Int }
struct Watcher: destruct { g: Gen[home] Node } drop[pn: Panic] { let v = (*[pn] self.g).key; event("w") }
struct SB<T>: destruct { b: Box[home] P, a: Arena, t: T }
struct SW<T>: destruct { h: Option<Gen[home] Node>, q: Pool, t: T }
struct SR<T>: destruct { h: Option<Gen[home] P>, t0: Tracked, t: T }
struct SL<T>: destruct { b: Box[home] P, a: Arena, t: T } drop { event("s") }
struct SG<T>: destruct { h: Option<Gen[home] P>, t: T, a: Arena } drop { let a = self.a; destroy a }
struct SE<T>: destruct { h: Option<Gen[home] P>, t: T, a: Arena } drop { let a = self.a; destroy a; let t = self.t; destroy t }
effect Get { tail op get() -> Int; }
handler K<T: destruct>(t: T, nodes: Pool) for Get {
    tail get() { 1 }
    finally { let p = self.nodes; destroy p; let t = self.t; destroy t }
}
fn arena_box[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SB<Box[a] P> { b: b, t: c, a: a };
    destroy s;
    1
}
fn pool_watcher[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 3 });
    let s = SW<Watcher[q]> { h: None<Gen[q] Node>, t: Watcher { g: g }, q: q };
    destroy[pn] s;
    1
}
fn tracked_rc[al: Alloc]() -> Int {
    let tr = tracked_arena[al]();
    let r = with tr { rc[tr.alloc](P { x: 1 }) };
    let s = SR<Rc[tr] P> { h: None<Gen[tr] P>, t: r, t0: tr };
    destroy s;
    1
}
fn glue_leaves[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SL<Box[a] P> { b: b, t: c, a: a };
    destroy s;
    1
}
fn glue_releases[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SG<Box[a] P> { h: None<Gen[a] P>, t: c, a: a };
    destroy s;
    1
}
fn glue_explicit[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { new[a.alloc] P { x: 2 } };
    let s = SE<Box[a] P> { h: None<Gen[a] P>, t: c, a: a };
    destroy s;
    1
}
fn handler_finally[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    with k = K<Box[q] P>(b, q) { k.get() }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    arena_box[al]() +% pool_watcher[al, pn]() +% tracked_rc[al]() +% glue_leaves[al]() +% glue_releases[al]() +% glue_explicit[al]() +% handler_finally[al]()
}
