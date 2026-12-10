// corpus.md §5.K.15 R-region-owner-branded-let-never ❌ R-Escape
// As R-region-owner-rewritten-never with `let b: Arena[a] = pr.abort()`: an annotated `let` of a `!` value ends the path too, so `b` never owns the released region `a` (decision 693)
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn eat(a: Arena) -> Unit { destroy a }
fn main[pr: Process, al: Alloc]() -> Int {
    {
        let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        eat(a); let b: Arena[a] = pr.abort(); pr.abort()
    };
    1
}
