// corpus.md §5.S.1 A-borrow-swap-twice ✅ R-spawn-callee-self-holder's neighbour
// The first `swap` may store each borrow into either slot, but an `&Int` cannot borrow an `&Int` slot: neither slot reaches the other, and the second `swap` hands two distinct writers (decision 316). Value 1.
//~ OUTCOME value 1
fn swap(a: &mut &Int, b: &mut &Int) -> Unit { let t = *a; *a = *b; *b = t }
fn main() -> Int {
    let x = 1;
    let y = 2;
    let p = &x;
    let q = &y;
    swap(&mut p, &mut q);
    swap(&mut p, &mut q);
    *p
}
