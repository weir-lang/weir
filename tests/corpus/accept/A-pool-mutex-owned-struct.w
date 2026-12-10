// corpus.md §5.D.1 A-pool-mutex-owned-struct ✅ R-Home: a struct holding its home's pool inside a `Mutex` is homed in the mutex's region, which the `for<r: region>` callback binds (value 7)
//~ OUTCOME value 7
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    let q = pool[al]();
    let m = mutex(Cache { nodes: q, head: None<Gen[q] Node> });
    let n = l.with_lock(&m, for<r: region> |c: &mut Cache[r]| -> Int {
        let g = gen_new((*c).nodes, Node { key: 7, next: (*c).head });
        (*c).head = Some<Gen[r] Node>(g);
        (*[pn] g).key
    });
    destroy m;
    n
}
