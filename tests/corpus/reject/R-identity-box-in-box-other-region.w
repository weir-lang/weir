// corpus.md §5.D.1 R-identity-box-in-box-other-region ❌ R-UnusedCap, W-Type: `f(b: Box[heap] Box[heap] Int)` given a heap box holding an arena box
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `f`'s entry, walking into the outer box's contents: the inner box lies in the arena.
//~ ERROR R-UnusedCap @6
//~ ERROR W-Type @9
//~ UNCHECKED violation region-identity
fn f[fr: Free](b: Box[heap] Box[heap] Int) -> Int { let n = **b; forget b; n }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let n = with a { f[fr](new[al] (new[a.alloc] (4))) };
    destroy a;
    n
}
