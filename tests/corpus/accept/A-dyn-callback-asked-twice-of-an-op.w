// corpus.md §5.K.208 A-dyn-callback-asked-twice-of-an-op ✅ `twice` hands one callback to an op that may move its task, twice, and its entry says what the callback has to be (value 0)
// Found by breaking the self-hosted check: without what `Judge::clasps` (migrate.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 0
effect O { once op go(f: fn(Int) -> Int) -> Int;}
handler P[al: Alloc](mut n: Int) for O { once go(f: fn(Int) -> Int) cont k { let r = resume k( 0); 0} }
fn twice[p: O](f: fn(Int) -> Int) -> Int { let a = p.go(f); a +% p.go(f) }
fn main[al: Alloc]() -> Int {
    with p = P[al](1) { 0}
}
