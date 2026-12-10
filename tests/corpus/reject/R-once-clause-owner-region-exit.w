// corpus.md §5.K.6 R-once-clause-owner-region-exit ❌ R-Escape, R-HandOut, W-Type: R-once-clause-owner-region with the region named by a `return` out of the clause, whose tail diverges
// Decision 3660: each value leaving the clause, its tail's and every exit's, is judged by `handed_value`, and one naming a region that ends there is not typed against the `with`'s again (`left`, joined over the exits): the W-Type is the `return`'s own, none at the clause (line 10).
//~ ERROR R-Escape @12
//~ ERROR W-Type @12
//~ ERROR R-HandOut @12
//~ ERROR R-Escape @14
struct P: forget { x: Int }
effect Park { once op park(a: Arena) -> Unit; }
handler H for Park {
    once park(a: Arena) cont k {
        cancel k;
        if coin() { return alloc_ref(a, P { x: 3 }) } else { () };
        loop { () }
    }
}
fn main[al: Alloc]() -> Int {
    let r = with b = H { b.park(arena[al]()); loop { () } };
    r.x
}
