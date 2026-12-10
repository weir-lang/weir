// corpus.md §5.K.15 R-region-owner-rewritten-never ❌ R-Escape
// As R-region-owner-passed-before-halt with `a = pr.abort()` after `eat(a)` (decision 693; the mutant of WEIR_MUT_SEED=2026102307, `stmt-spawn@Nursery.spawn > write-insert`, without its spawn): the `!` value ends the path where it is produced, so the write never makes `a` own region `a` again
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn eat(a: Arena) -> Unit { destroy a }
fn main[pr: Process, al: Alloc]() -> Int {
    {
        let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        eat(a); a = pr.abort(); pr.abort()
    };
    1
}
