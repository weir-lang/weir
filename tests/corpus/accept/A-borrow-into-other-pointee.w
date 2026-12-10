// corpus.md §5.K.23 A-borrow-into-other-pointee ✅ A-borrow-into-other-struct's neighbour
// `p: &&Int` cannot borrow `q: &Bool`: the pointees of two borrows are compared, not only their constructors (`may_same`, decision 316). Value 1.
//~ OUTCOME value 1
fn f(p: &mut &&Int, q: &&Bool) -> Unit { () }
fn main() -> Int {
    let x = 1;
    let r = &x;
    let p = &r;
    {
        let c = true;
        let q = &c;
        f(&mut p, &q);
    };
    **p
}
