// corpus.md §5.S.7 A-mut-copy-holder-closure-capture-beside ✅ value 3: inside a closure, a copy of a captured `Option<&mut Int>` reborrows `n`, where its loan points, not the capture `out` beside it that a shared borrow holds (decision 8041)
// A borrowing capture may hold borrows of the other captures (the closure's re-pointing alternatives, held by no loan); the holder's copy reborrows the storage its exclusive loan lends (`copied_storage`), as an `&mut`'s copy does (`target_of`). Reduced from A-spawn-child-reads-op-result-mut-of-excl, rejected (R-Loan at `&out`) before.
//~ OUTCOME value 3
fn main() -> Int {
    let n = 3;
    let x = Some<&mut Int>(&mut n);
    let out = 0;
    let f = || -> Int {
        let o = &out;
        let v = match x { Some(r) => *r, None => 0 };
        *o +% v
    };
    f()
}
