// corpus.md §5.K.6 R-once-clause-owner-region ❌ R-Escape, R-HandOut

// A `once` clause cancels its continuation and returns a `Ref[a]` in the region of its own owner parameter, which ends with the clause (decision 261; a hand-out, R-HandOut clause 2, since decision 3660, beside R-Escape at the uses of `a` after `cancel` ended the frame its referent lies in). Region-liveness monitor.
//~ ERROR R-Escape @9
//~ ERROR R-HandOut @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Park { once op park(a: Arena) -> Unit; }
handler H for Park { once park(a: Arena) cont k { cancel k; alloc_ref(a, P { x: 3 }) } }
fn main[al: Alloc]() -> Int {
    let r = with b = H { b.park(arena[al]()); loop { () } };
    r.x
}
