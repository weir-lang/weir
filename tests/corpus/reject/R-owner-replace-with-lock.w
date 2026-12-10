// corpus.md §5.O.3 R-owner-replace-with-lock ❌ R-Escape, W-Type

// A `with_lock` callback swaps the pool out of the locked `Cache[r]` and destroys it while `g: Gen[r] Node` lives (region-liveness monitor).
//~ ERROR W-Type @15
//~ ERROR R-Escape @17
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    let q = pool[al]();
    let m = mutex(Cache { nodes: q, head: None<Gen[q] Node> });
    let n = l.with_lock(&m, for<r: region> |c: &mut Cache[r]| -> Int {
        let g = gen_new((*c).nodes, Node { key: 7, next: (*c).head });
        (*c).head = Some<Gen[r] Node>(g);
        let o = replace(&mut (*c).nodes, pool[al]());
        destroy o;
        (*[pn] g).key
    });
    destroy m;
    n
}
