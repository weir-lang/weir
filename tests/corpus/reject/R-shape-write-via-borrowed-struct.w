// corpus.md §5.T R-shape-write-via-borrowed-struct ❌ W-Type, R-Loan
// A callee handed `&w`, where `w` holds `&mut e`, would write `e` through it, but `&w` freezes what it reaches: the write is W-Type, so the call hands no writer (formerly also R-Store at the call, decision 652); unchecked, it breaks the shape monitor. Since decision 7192 `match &e` also ends `w`'s `&mut e`, which `clr(&w)` then uses (R-Loan clause 14, both ways).
//~ ERROR W-Type @8
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct W: forget copy { o: &mut Opt }
fn clr(w: &W) -> Unit { *w.o = Empty }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e };
    match &e { Full(p) => { clr(&w); *p }, Empty => 0 }
}
