// corpus.md §5.D.1 R-pool-mutex-region-escape ❌ R-Escape
// A `with_lock` callback returning a handle into the locked pool's region: only the callback reaches that region, under the lock.
//~ ERROR R-Escape @9
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn main[al: Alloc, l: Lock]() -> Int {
    let q = pool[al]();
    let m = mutex(Cache { nodes: q, head: None<Gen[q] Node> });
    let g = l.with_lock(&m, for<r: region> |c: &mut Cache[r]| -> Gen[r] Node {
        gen_new((*c).nodes, Node { key: 7, next: None<Gen[r] Node> })
    });
    destroy m;
    0
}
