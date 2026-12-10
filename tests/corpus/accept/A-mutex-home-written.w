// corpus.md §5.K.54 A-mutex-home-written ✅ W-Name: a written `Mutex[Cache[home]]` names the mutex's own region, `home` (R-Home clause 15)
// (kills `src/check/places.rs:662:18: replace == with != in Checker<'p>::check_regions_named`, `src/check/places.rs:662:41: replace > with < in Checker<'p>::check_regions_named`, `src/check/places.rs:694:9: replace Checker<'p>::mutex_homes -> usize with 0`, `src/check/places.rs:696:20: replace match guard … with false in Checker<'p>::mutex_homes` and `src/check/places.rs:701:41: replace == with != in Checker<'p>::mutex_homes`) `Cache` holds its home's owner, so the `home` its payload type names is bound. Value 7.
//~ OUTCOME value 7
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
fn main[al: Alloc, pn: Panic, l: Lock]() -> Int {
    let q = pool[al]();
    let m: Mutex[Cache[home]] = mutex(Cache { nodes: q, head: None<Gen[q] Node> });
    let n = l.with_lock(&m, for<r: region> |c: &mut Cache[r]| -> Int {
        let g = gen_new((*c).nodes, Node { key: 7, next: (*c).head });
        (*c).head = Some<Gen[r] Node>(g);
        (*[pn] g).key
    });
    destroy m;
    n
}
