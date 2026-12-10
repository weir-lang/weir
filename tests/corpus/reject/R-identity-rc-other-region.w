// corpus.md §5.D.1 R-identity-rc-other-region ❌ R-Forget, W-Type: `peek(c: Rc[heap] P)` given an `Rc` cell made in an arena
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `peek`'s entry: the cell lies in the arena where its type names `heap`.
//~ ERROR R-Forget @7
//~ ERROR W-Type @11
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn peek(c: Rc[heap] P) -> Int { let n = c.x; forget c; n }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { rc[a.alloc](P { x: 1 }) };
    let n = peek(c);
    destroy a;
    n
}
