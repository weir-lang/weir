// corpus.md §5.O.3 R-owner-canon-replace ❌ R-HandOut, W-Type: a canonical handler whose clause overwrites its `T` in place, declared at `T = Pool`
// As R-owner-generic-handler-clause through `canon Renew<Pool>`: its op parameter `&mut Pool` is unbranded, so `s.renew(&mut c.nodes, p)` is W-Type (core.md W-Type clause 7, decision 685; decision 673 rejected the declaration by `RenewAny`'s summary). Unchecked, `rep<T>` swaps the pool `c`'s handle lives in (region-liveness monitor). The clause's store of `x` through `p` is R-HandOut on its own.
//~ ERROR R-HandOut @10
//~ ERROR W-Type @21
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
effect Renew<Self_: linear> { tail op renew(p: &mut Self_, x: Self_) -> Self_; }
fn rep<T: linear>(p: &mut T, x: T) -> T { replace(p, x) }
handler RenewAny<T: linear> for Renew<T> { tail renew(p: &mut T, x: T) { rep<T>(p, x) } }
canon Renew<Pool> = RenewAny<Pool>;
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let g = gen_new(c.nodes, Node { key: 3, hits: 0 });
    c.head = Some<Gen[q] Node>(g);
    let p = pool[al]();
    let old = with s = canon Renew<Pool> { s.renew(&mut c.nodes, p) };
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
