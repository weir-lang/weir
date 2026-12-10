// corpus.md §5.L.4 R-escape-fields-borrow-across-resume ❌ R-Loan
// The clause takes `p` out of what `*self.r` borrows at the perform (`b`, through `e`) and reads it after `resume` returns, at the end of the body; the body re-targets `e` and `b` dies first. The instance node's origins were what the fields borrow at each point, not what they borrowed where the clauses ran: every use that may enter the instance now joins that storage into its origins, and the `with`'s exit, where a suspending clause's code after `resume` runs, checks it is still owned (decision 344, R-Escape clause 6). Borrow-liveness monitor.
//~ ERROR R-Loan @15
//~ UNCHECKED violation borrow-liveness
struct B: forget { v: Int }
enum E: forget copy { Bp(&Int), I(Int) }
effect X { once op x() -> Int; }
handler G[al: Alloc](r: &E) for X shared {
    once x() cont k { match *self.r { Bp(p) => { let v = resume k(0); *p +% v }, I(n) => resume k(n) } }
}
fn main[al: Alloc]() -> Int {
    let e = I(0);
    let q = &e;
    with g = G[al](q) {
        let z = { let b = B { v: 1 }; e = Bp(&b.v); let z = g.x(); e = I(0); z };
        z
    }
}
