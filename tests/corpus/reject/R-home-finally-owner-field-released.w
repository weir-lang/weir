// corpus.md §5.K.55 R-home-finally-owner-field-released ❌ R-Escape: `finally` hands its pool field to a function that destroys it, then reads a `Gen[_]` handle
// In `finally` the pool field binds the instance's region `_` (R-Home clause 15, `own_self_fields`), so moving it into `release` ends `_`. Unchecked, the handle is read after its pool was released (region-liveness monitor). (kills `src/check/drops.rs:963:45: replace == with != in Checker<'p>::own_self_fields`)
//~ ERROR R-Escape @15
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
effect Cache { tail op put(k: Int) -> Unit; }
fn release(p: Pool) -> Unit { destroy p }
handler PoolCache[pn: Panic](mut head: Option<Gen[_] Node>, nodes: Pool) for Cache {
    tail put(k: Int) {
        let g = gen_new(self.nodes, Node { key: k, next: self.head });
        self.head = Some<Gen[_] Node>(g)
    }
    finally {
        release(self.nodes);
        match self.head { Some(g) => { let v = (*[pn] g).key; () }, None => () }
    }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    with c = PoolCache[pn](None<Gen[q] Node>, q) {
        c.put(1);
        0
    }
}
