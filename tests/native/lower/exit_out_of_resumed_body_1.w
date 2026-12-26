// An exit out of a body a clause or `finally` resumed (W-Exit clause 6, decision 367): to the
// clause an unwind aimed at the `with` (code after `resume` skipped, guards run), the exit again
// past it; `break`, `continue` and `return`, and a body `finally` resumed.
// Replaces tests/native.rs `exit_out_of_resumed_body_differential`.
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { event("park"); let r = resume k(()); event("after resume"); r }
    finally { event("fin") }
}
fn main[al: Alloc]() -> Int {
    let i = 0;
    let v = loop {
        i = i +% 1;
        with h = H[al](0) {
            h.park();
            if i < 2 { continue } else { () };
            if coin() { break 10 } else { () };
            break 20
        }
    };
    v +% i
}

//> outcome: value 22
//> trace: park, fin, park, fin
