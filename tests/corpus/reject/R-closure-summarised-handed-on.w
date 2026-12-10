// corpus.md §5.W.13 R-closure-summarised-handed-on ❌ W-ClosureBorrow: a closure returning a capture's borrow handed to a callback parameter
// The callee would call it without its summary.
//~ ERROR W-ClosureBorrow @9
fn apply(g: fn() -> &Int) -> Int { let p = g(); *p }
fn main() -> Int {
    let x = 3;
    let r = &x;
    let pick = || -> &Int { r };
    apply(pick)
}
