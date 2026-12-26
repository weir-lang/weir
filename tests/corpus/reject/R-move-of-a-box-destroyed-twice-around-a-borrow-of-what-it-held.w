// corpus.md §5.K.208 R-move-of-a-box-destroyed-twice-around-a-borrow-of-what-it-held ❌ W-Move: `b` is destroyed a second time; the borrow it held of `n` ended with the first
// Found by breaking the self-hosted check: with a mutant of `step` (lent.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct H: destruct { r: &mut Int } drop {}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = new[al] H { r: &mut n };
    destroy b;
    let w = &n;
    destroy b;
    0
}
