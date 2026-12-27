// corpus.md §5.K.208 R-owner-moved-while-an-instance-uses-it ❌ R-Escape: A-owner-moved-while-active's neighbour: the body destroys the owner whose `alloc` the inner `with`'s `finally` still uses
// The activation says only that `z.alloc` may be named; that the region lives is the instance's dependency on `z` (R-Escape clause 6), judged at the exit that runs `finally`. Unchecked, the allocation there finds the region released.
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
effect Park { once op wait() -> Unit; }
handler H[al: Alloc](n: Int) for Park shared {
    once wait() cont k { resume k(()) }
    finally { let p = rc[al](self.n); destroy[al] p }
}
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    with r {
        let z = r;
        with p = H[z.alloc](1) { destroy z };
        2
    }
}
