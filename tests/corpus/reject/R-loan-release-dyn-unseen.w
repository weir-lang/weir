// corpus.md §5.S.4 R-loan-release-dyn-unseen ❌ R-Loan: a `dyn` box, and a struct holding one in a field, released after writes to `n` and `m` ended the shared loans `&n` and `&m` their environments hold: glue at a `dyn` box is glue the code cannot see, so each release uses its loan (R-Loan clause 1, R-Unseen clause 1; decisions 7203, 7345)
// The box's type names none of its captures (`DropRow::unseen`), at the box itself and through the struct's field (`DropRow::join`), and no type parameter's glue runs (`DropRow::params`). Both are marked `&`, so they may hold the borrows (R-Dyn clause 3). The rule is conservative here: R-Dyn clause 3 captures only portable copies and `dyn` boxes, so the run executes no glue and no monitor fires; the case pins the rule as core.md states it.
//~ ERROR R-Loan @15
//~ ERROR R-Loan @16
struct SD: destruct { k: Int, d: Box[home] dyn & fn() -> Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let m = 0;
    let r = &n;
    let q = &m;
    let d = dyn[al] & || -> Int { *r };
    let s = SD { k: 1, d: dyn[al] & || -> Int { *q } };
    n = 5;
    m = 6;
    destroy[fr] d;
    destroy[fr] s;
    n +% m
}
