// corpus.md §5.K.23 A-borrow-into-atomic-other-elem ✅ A-borrow-into-other-struct's neighbour
// The parts of an `Atomic[Bool]` are the cell and its `Bool`, neither of which `p: &Int` can borrow (`parts_in`, decision 316). Value 1.
//~ OUTCOME value 1
fn f(p: &mut &Int, c: &Atomic[Bool]) -> Unit { () }
fn main() -> Int {
    let x = 1;
    let p = &x;
    {
        let c = atomic(true);
        f(&mut p, &c);
    };
    *p
}
