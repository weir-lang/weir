// corpus.md §5.L.4 R-store-shared-beside-mixed-holder ❌ R-Loan: a holder with a shared borrow beside its `&mut` may keep the `&` a callee is handed with it, so handing both on again is refused: A-store-shared-beside-mut-holder's neighbour, where the callee does keep it
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Left: forget { s: &mut Int, last: &Int }
fn put(left: &mut Left, b: &Int) -> Unit { left.last = b; *left.s = *b }
fn move_to(left: &mut Left, at: &mut Int) -> Int { *at = 5; *left.last }
fn main() -> Int {
    let a = 1; let b = 2; let c = 3;
    let left = Left { s: &mut a, last: &c };
    put(&mut left, &b);
    move_to(&mut left, &mut b)
}
