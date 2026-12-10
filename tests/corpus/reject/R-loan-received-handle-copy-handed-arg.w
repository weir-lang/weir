// corpus.md §5.S.2 R-loan-received-handle-copy-handed-arg ❌ W-Type: a closure handed to a callee passes the `&mut` a `&Gen[r] S2` parameter's payload holds to a callee that writes through it; the function reads through the parameter after (hole 7299, found by mutation: mutant 10956)
// W-Type rejects the copy `(*[pn] *h).r` handed to `set`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the closure on: the callee's write landed on the closure's captured stand-in (`note_landed` in `activate_operands`), so handing it on ended the entry loan of `*h` (`run_ends_loans`). Base and master rejected it by W-ClosureBorrow, which the entry kernel lifted. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-loan/mutate-findings/m10956-min.w.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn set(h: &mut Int) -> Unit { *h = 5 }
fn f<r: region>[pn: Panic](h: &Gen[r] S2) -> Int {
    run0(|| -> Unit { set((*[pn] *h).r); });
    *(*[pn] *h).r
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 0;
    let pl = pool[al]();
    let b = gen_new(pl, S2 { r: &mut n });
    let v = f[pn](&b);
    destroy pl;
    v
}
