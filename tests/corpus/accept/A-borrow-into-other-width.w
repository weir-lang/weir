// corpus.md §5.K.23 A-borrow-into-other-width ✅ R-borrow-into-same-width's neighbour
// `p: &u8` cannot borrow an `i32`: fixed-width integers of different widths are different types (`may_same`, decision 316). Value 1.
//~ OUTCOME value 1
fn f(p: &mut &u8, b: &i32) -> Unit { () }
fn main() -> u8 {
    let a: u8 = 1;
    let p = &a;
    {
        let b: i32 = 2;
        f(&mut p, &b);
    };
    *p
}
