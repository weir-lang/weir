// corpus.md §5.D.1 A-pool-mutex ✅ R-Home: a pool inside a `Mutex`; the callback's `&mut Pool` parameter names its region, so it allocates and reads a node under the lock (value 4)
//~ OUTCOME value 4
struct Entry: forget copy { hits: Int }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    let m = mutex(pool[al]());
    let n = l.with_lock(&m, |p: &mut Pool| -> Int {
        let g = gen_new(*p, Entry { hits: 1 });
        (*[pn] g).hits = 4;
        (*[pn] g).hits
    });
    destroy m;
    n
}
