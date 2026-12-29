// corpus.md §5.K.208 W-guard-moved-by-the-guard-inside-it ❌ W-GuardMoved: the inner guard of one call sets `k` and consumes it, and the outer one sets it again on the same abort
// Found by breaking the self-hosted check: with a mutant of `runs` (edge.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR W-GuardMoved @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
fn main[t: Throw]() -> Int {
    let k: Tok = uninit;
 t.throw("m") on_abort { k = Tok { n: 1 }; discard k;}  on_abort { k = Tok { n: 2 } } ;}
