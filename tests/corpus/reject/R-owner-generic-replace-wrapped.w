// corpus.md §5.O.3 R-owner-generic-replace-wrapped ❌ W-Type: a generic callee `replace`s through an `&mut T` its struct argument holds, at `T = Pool`
// `W<Pool> { m: &mut c.nodes }` is a struct literal's type argument, not a call's brand hole, so its field `&mut Pool` admits only an unbranded owner's borrow and `&mut c.nodes: &mut Pool[q;]` is W-Type (core.md W-Type clause 7, decision 685; decision 673 needed `rep`'s summary). Unchecked, `rep` swaps the pool `c`'s `Gen[home]` handle lives in, which `destroy old` releases (region-liveness monitor).
//~ ERROR W-Type @20
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
struct W<T>: forget { m: &mut T }
fn rep<T>(w: W<T>, v: T) -> T { replace(w.m, v) }
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    let g = gen_new(c.nodes, Node { key: 3, hits: 0 });
    c.head = Some<Gen[q] Node>(g);
    let p = pool[al]();
    let h = gen_new(p, Node { key: 999, hits: 0 });
    // `W<Pool>`'s field is an unbranded `&mut Pool`, which `&mut c.nodes` is not (W-Type).
    let old = rep<Pool>(W<Pool> { m: &mut c.nodes }, p);
    destroy old;
    let r = first[pn](&mut c);
    destroy c;
    r
}
