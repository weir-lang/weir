// corpus.md §5.K.34 A-closure-writes-past-borrowed-handle ✅ R-Loan clause 24: a closure handed on writes a field past a handle it captures while a borrow of the handle's own local is live: the write lands in the region, and the local stays as it was
//~ OUTCOME value 2
struct Q: forget copy { x: Int }
fn run(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Q { x: 1 });
    let p = &r;
    run(|| -> Unit { r.x = 2 });
    p.x
}
