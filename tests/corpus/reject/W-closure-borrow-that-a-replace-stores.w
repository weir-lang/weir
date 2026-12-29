// corpus.md §5.K.208 W-closure-borrow-that-a-replace-stores ❌ W-ClosureBorrow: a closure replaces a borrow it captured by one of the state of its handler
// Found by breaking the self-hosted check: with a mutant of `gains` (stray.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR W-ClosureBorrow @13
//~ UNCHECKED outcome
struct R: forget {
    r: &Int, n: Int
}
effect E1 {
    tail op o0(x6: Int, x7: &Int) -> &Int;}
handler H1(g0: R) for E1 {
    tail o0(x6: Int, x7: &Int) {
        | | -> Int {
            replace(&mut x7, &self.g0.n); 0};
        let x13 = self.g0.r;
        x13
    }
}
fn main() -> Int { 0}
