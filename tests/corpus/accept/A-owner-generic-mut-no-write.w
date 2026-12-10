// corpus.md §5.O.3 A-owner-generic-mut-no-write ✅ R-Owner: a generic callee given `&mut T` at `T = Pool` whose footprint writes nothing through it does not overwrite the owner (value 3)
//~ OUTCOME value 3
struct Node: forget copy { key: Int, hits: Int }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn put(c: &mut Cache, k: Int) -> Int {
    let g = gen_new((*c).nodes, Node { key: k, hits: 0 });
    (*c).head = Some<Gen[_] Node>(g);
    k
}
fn first[pn: Panic](c: &mut Cache) -> Int {
    match (*c).head { Some(g) => (*[pn] g).key, None => 0 }
}
fn keep<T>(x: &mut T, n: Int) -> Int { n }
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let c = Cache { nodes: q, head: None<Gen[q] Node> };
    put(&mut c, 3);
    let n = keep<Pool>(&mut c.nodes, 0);
    let r = first[pn](&mut c);
    destroy c;
    r +% n
}
