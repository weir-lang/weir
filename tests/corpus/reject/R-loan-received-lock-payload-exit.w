// corpus.md §5.S.2 R-loan-received-lock-payload-exit ❌ W-Type, R-Loan: a `with_lock` callback writes through the `&mut` the `Rc` its mutex's payload borrows holds; `main` reads through `rb` after (decision 7263)
// W-Type rejects the callback's write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15). R-Loan reports the read of `rb` after it: under the lock the body writes `n`, which `&b` freezes (R-Footprint clause 11, decision 17040). Unchecked, frozen-referent reports the same read.
//~ ERROR W-Type @12
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc, l: Lock]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let m = mutex(rb);
    let v = l.with_lock(&m, |x: &mut &Rc[heap] S2| -> Int { *(**x).r = 5; 0 });
    let u = *(*rb).r;
    destroy b;
    v +% u
}
