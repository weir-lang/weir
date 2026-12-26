// corpus.md §5.K.208 A-owner-moved-while-active ✅ R-Owner: an owner moved inside its own `with` stays active under its new name: the body of an inner `with` and its `finally` allocate through it, and it is released after them (value 5, trace `body`, `fin`)
// A move hands the region on, and the activation is of the region, so it lasts to the end of the `with` (R-Owner clause 3; the integrator's ruling on backlog L70 item 241). The instance depends on the binder it was given, so a second move inside the inner `with` is R-Escape (R-owner-moved-while-an-instance-uses-it).
//~ OUTCOME value 5
//~ TRACE body, fin
effect Park { once op wait() -> Unit; }
handler H[al: Alloc](n: Int) for Park shared {
    once wait() cont k { resume k(()) }
    finally { let p = rc[al](self.n); event("fin"); destroy[al] p }
}
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    with r {
        let z = r;
        let v = with p = H[z.alloc](1) { let b = rc[z.alloc](5); event("body"); let x = *b; destroy[z.alloc] b; x };
        destroy z;
        v
    }
}
