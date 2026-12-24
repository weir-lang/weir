// corpus.md §5.K.34 R-closure-repoint-below-box ❌ R-Loan: the capture is re-pointed to a field of what a `Box` in another capture holds, and the closure writes below it while `s` borrows there
//~ ERROR R-Loan @13
// The place lies at a path no loan of the closure knows below the box, not at the fields written after it (W-ClosureBorrow clause 7).
//~ UNCHECKED violation frozen-referent
struct B: forget { len: Int }
struct J: forget { j: B, k: Int }
struct N: forget { i: J, k: Int }
struct Nb: destruct { p: Box[home] N, k: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn main[al: Alloc, fr: Free]() -> Int {
    let nb = Nb { p: new[al] N { i: J { j: B { len: 9 }, k: 0 }, k: 0 }, k: 0 };
    let a = J { j: B { len: 9 }, k: 0 }; let r = &mut a;
    let f = || -> Int { let s = &(*nb.p).i.j.len; (*r).j.len = 0; *s };
    r = &mut (*nb.p).i;
    let q = ap(f);
    destroy[fr] nb;
    q
}
