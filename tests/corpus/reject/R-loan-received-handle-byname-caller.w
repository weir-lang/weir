// corpus.md §5.S.2 R-loan-received-handle-byname-caller ❌ W-Type, R-Spawn: a closure handed on receives `&mut &Rc[heap] S2` and calls by name a closure writing through it, reading nothing after; its caller reads through `rb` after (hole 7250)
// W-Type rejects `g`'s write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the call of `g`: it ended the loan the outer closure held of the stand-in below `x` (`ClosureSig::writes`), which `g` held. Base accepted it (the body's own write ended the loan only after `g` was judged), and the caller's read through `rb` sees the write. Unchecked, frozen-referent reports the caller's read. spikes/r7100-entry/child/ row closure--byname--1--caller--mRc.
//~ ERROR R-Spawn @12
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn app(g: fn(&mut &Rc[heap] S2) -> Int, x: &mut &Rc[heap] S2) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = app(|x: &mut &Rc[heap] S2| -> Int { let g = || -> Unit { *(**x).r = 5; }; g(); 0 }, &mut rb);
    let u = *(*rb).r;
    destroy b;
    u
}
