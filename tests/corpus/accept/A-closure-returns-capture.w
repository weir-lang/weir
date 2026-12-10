// corpus.md §5.W.13 A-closure-returns-capture ✅ W-ClosureBorrow: a closure returns the borrow a capture holds where it is called
// The summary names capture `r`, read at each call: the second call borrows `y`.
//~ OUTCOME value 12
fn main() -> Int {
    let x = 3;
    let y = 9;
    let r = &x;
    let pick = || -> &Int { r };
    let p1 = pick();
    let a = *p1;
    r = &y;
    let p2 = pick();
    a +% *p2
}
