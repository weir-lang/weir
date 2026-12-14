// corpus.md §5.S.2 R-loan-received-handle-handed-gen ❌ W-Type, R-Spawn: a closure writing through a `&Gen[r] S2` parameter's `&mut` is handed to a callee that calls it, then the function reads through the parameter (hole 7250)
// W-Type rejects the closure's write, an `&mut` reached through the `Gen` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the closure on: a closure handed on runs where it is handed (`run_ends_loans`), and its write ended the loan the function held of the parameter's stand-in. Unchecked, frozen-referent reports the read. spikes/r7100-entry/child/ row fn--handed--1--unit--Gen.
//~ ERROR W-Type @9
//~ ERROR R-Spawn @16
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f<r: region>[pn: Panic](h: &Gen[r] S2) -> Int {
    run0(|| -> Unit { *(*[pn] *h).r = 5; });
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
