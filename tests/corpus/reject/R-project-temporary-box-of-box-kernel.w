// corpus.md §5.K.203 R-project-temporary-box-of-box-kernel ❌ W-ExplicitDrop, W-Type: a field read out of a returned box holding a box drops both boxes (W-ExplicitDrop clause 4), and out of a returned box holding a borrow dereferences that borrow through no place (W-Type clause 6), in Kernel W as in weir (hole, decision 6630)
// `drops`'s `id(b).x` reads `x` through two boxes of the temporary `id` returns and drops both undestroyed; `via`'s `same(c).x` reads it through the box and the borrow it holds. Both are parameters, so no `new[c] (e)` is needed and the program is inside Kernel W, whose `KW.check` shared the fault: it recognised one box over a struct only. The witnesses are R-project-temporary-box-of-box and R-project-temporary-box-of-pointer: unchecked, `main` here calls neither function and ends normally.
//~ ERROR W-ExplicitDrop @10
//~ ERROR W-Type @13
//~ UNCHECKED outcome
struct G: forget { x: Int }
fn id(b: Box[_] Box[_] G) -> Box[_] Box[_] G { b }
fn same(c: Box[_] &G) -> Box[_] &G { c }
fn drops(b: Box[_] Box[_] G) -> Int {
    id(b).x
}
fn via(c: Box[_] &G) -> Int {
    same(c).x
}
fn main() -> Int { 0 }
