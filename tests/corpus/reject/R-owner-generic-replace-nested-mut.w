// corpus.md §5.O.3 R-owner-generic-replace-nested-mut ❌ R-Escape, W-Type: a generic callee `replace`s `**p` of an `&mut &mut T`, at `T = Pool`
// As R-owner-generic-closure-replace one level deeper: `rep2<Pool>(&mut mm, p)` fills the brand hole `T = Pool` from `mm: &mut Pool[q;]` (`T = Pool[q;]`, core.md W-Type clause 17), so the new pool `p` is no `T` (W-Type, decision 685; decision 673 needed `rep2`'s summary). Unchecked, `old` is `c`'s pool, and `destroy old` ends the region `g` lives in (region-liveness monitor); the later uses of `c` are R-Escape.
//~ ERROR W-Type @20
//~ ERROR R-Escape @22
//~ ERROR R-Escape @23
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn rep2<T>(p: &mut &mut T, v: T) -> T { replace(*p, v) }
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let g = gen_new(c.nodes, Node { key: 3, hits: 0 });
    c.head = Some<Gen[q] Node>(g);
    let p = pool[al]();
    let mm = &mut c.nodes;
    let old = rep2<Pool>(&mut mm, p);
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
