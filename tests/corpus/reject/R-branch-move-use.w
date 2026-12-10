// corpus.md §5.K.1 R-branch-move-use ❌ W-Move A value that is moved on one branch counts as moved after the join


//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct Cnt: forget { n: Int }
fn eat(c: Cnt) -> Unit { () }
fn main() -> Int {
    let c = Cnt { n: 0 };
    if c.n == 0 { eat(c) } else { () };
    c.n
}
//| if c.n == 0 { eat(c) } else { () };
//| c.n
