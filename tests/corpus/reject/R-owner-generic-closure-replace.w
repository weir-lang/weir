// corpus.md §5.O.3 R-owner-generic-closure-replace ❌ R-Escape, R-Loan, W-Type: a closure in a generic body overwrites its `T` in place, called at `T = Pool`
// `rep<Pool>(&mut c.nodes, p)` fills the brand hole `T = Pool` from `&mut c.nodes: &mut Pool[q;]` (`T = Pool[q;]`, core.md W-Type clause 17), so the new pool `p` is no `T` (W-Type, decision 685), whatever `rep`'s closure does; decision 673 needed the closure's write recorded in `rep`'s summary. Unchecked, `destroy old` ends `c`'s region (region-liveness monitor); the later uses of `c` are R-Escape. Since decision 7944 `f(x, v)` hands `f` the reborrow `&mut *x`, which the opaque `v: T` may hold a borrow of: `rep` may leave it stored (R-Loan @11).
//~ ERROR R-Loan @11
//~ ERROR R-Loan @12
//~ ERROR W-Type @24
//~ ERROR R-Escape @26
//~ ERROR R-Escape @27
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn rep<T>(x: &mut T, v: T) -> T {
    let f = |q: &mut T, y: T| -> T { replace(q, y) };
    f(x, v)
}
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let g = gen_new(c.nodes, Node { key: 3, hits: 0 });
    c.head = Some<Gen[q] Node>(g);
    let p = pool[al]();
    let old = rep<Pool>(&mut c.nodes, p);
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
