// corpus.md §5.O.3 R-owner-generic-handler-clause ❌ W-Type: a generic handler's clause overwrites its `T` in place, installed at `T = Pool`
// `renew`'s parameter `p: &mut S` at `S = Pool` is an unbranded `&mut Pool`, which admits only an unbranded owner's borrow, so `s.renew(&mut c.nodes)` with `&mut Pool[q;]` is W-Type (core.md W-Type clause 7, decision 685; decision 673 needed `RenewAny`'s summary). Unchecked, `fresh<T>` swaps the pool `c`'s handle lives in (region-liveness monitor).
//~ ERROR W-Type @23
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
effect Make<S: linear> { tail op make() -> S; }
effect Renew<S: linear> { tail op renew(p: &mut S) -> S; }
handler MakePool[al: Alloc] for Make<Pool> { tail make() { pool[al]() } }
fn fresh<T: linear>[m: Make<T>](p: &mut T) -> T { replace(p, m.make()) }
handler RenewAny<T: linear>[m: Make<T>] for Renew<T> {
    tail renew(p: &mut T) { fresh<T>[m](p) }
}
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    with mk = MakePool[al] {
        let q = pool[al]();
        let c = Cache { nodes: q, head: None<Gen[q] Node> };
        let g = gen_new(c.nodes, Node { key: 3, hits: 0 });
        c.head = Some<Gen[q] Node>(g);
        let old = with s = RenewAny<Pool>[mk] { s.renew(&mut c.nodes) };
        destroy old;
        let r = first[pn](&mut c);
        destroy c;
        r
    }
}
