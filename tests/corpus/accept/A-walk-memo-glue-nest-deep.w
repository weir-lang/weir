// corpus.md §5.K.154 A-walk-memo-glue-nest-deep ✅ R-DropRow: a destruction checks each glue instance's destroyed arguments once, however many paths reach it
// (found by mutation: `WEIR_MUT_SEED=1`, mutant 837905 of R-walk-memo-declared-field, `write-insert > ty@nest-field > assign-to-replace@destroy`; the checker overflowed its stack) `P<T>`'s glue destroys a `T` (`x: Option<T>`), so `P<P<…>>`'s glue destroys a `P<…>` one level down, whose glue runs below it again; every level's glue is reached from each above, and checking it once per path took 2^depth checks. 32 levels.
//~ OUTCOME value 1
struct P<T>: destruct {
    a: Option<T>,
    b: Option<T>,
} drop {
    let x = None<T>();
    destroy x;
}

fn k(p: P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<P<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int {
    destroy p;
    0
}

fn main() -> Int { 1 }
