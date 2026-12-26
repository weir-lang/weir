// corpus.md §5.K.208 R-escape-a-dyn-of-an-arena-forgotten-after-it ❌ R-Escape: `d` lies in `a2`, and is named, if only to forget it, after `a2` was destroyed
// Found by breaking the self-hosted interpreter: with a mutant of `is_owed` (region.weir) it ended otherwise, and no other case showed it.
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn mk[g: Alloc]() -> Box[_] dyn fn[x: Alloc]() -> Box[_] P { dyn[g] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let a2 = arena[al]();
    let d = with a2 { mk[a2.alloc]() };
    destroy a2;
    forget d;
    0
}
