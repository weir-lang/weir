// corpus.md §5.S.2 R-loan-received-lock-payload-exit ❌ W-Type: a `with_lock` callback writes through the `&mut` the `Rc` its mutex's payload borrows holds; `main` reads through `rb` after (decision 7263)
// W-Type rejects the callback's write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported it at the literal's parameter: the callback's body, rerun at `with_lock` on stand-ins of the payload, ended by its write the loan of `**x` it held, `main`'s `&b` that the payload copied from `rb`. Unchecked, frozen-referent reports the read of `rb`.
//~ ERROR W-Type @11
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
