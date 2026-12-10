// corpus.md §5.K.23 R-borrow-into-same-width ❌ R-Escape
// As A-borrow-into-other-width with `b: u8`: `f` stores `&b` through `&mut p`, so `p` holds `b` when its block ends (`may_same`, decision 316).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn f(p: &mut &u8, b: &u8) -> Unit { *p = b }
fn main() -> u8 {
    let a: u8 = 1;
    let p = &a;
    {
        let b: u8 = 2;
        f(&mut p, &b);
    };
    *p
}
