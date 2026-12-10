// corpus.md §5.S.2 R-closure-repoint-captured-holder ❌ W-ClosureBorrow, R-Escape: a closure re-points its captured holder's `&mut` field at a local of its body; a capture is no local of this code, so the store is no strong update and `h` keeps `k`'s loan past the body (decision 9393)
// R-Store clause 1's replacement covers a local of this code only (`sole_slot_holder` excludes captures): the store inside the closure is the closure's own storage reaching `h` (W-ClosureBorrow) and adds `&mut k` to what `h` holds, while `k` dies at the body's end and `h` outlives the closure (R-Escape). Unchecked, borrow-liveness reports the read through `h.r` after the call.
//~ ERROR W-ClosureBorrow @10
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let h = S1 { r: &mut n };
    let f = || -> Int { let k = 9; h.r = &mut k; 0 };
    let _z = f();
    *h.r
}
