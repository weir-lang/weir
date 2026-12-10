// corpus.md §5.K.30 R-closure-nested-outer-id ❌ R-Escape: a closure calling a summarised closure carries its stores when `best`'s outer id differs from its captured id
// The out-of-scope block shifts `best`'s outer id from its id inside `twice`, so `keep`'s store must be renamed: kills src/check/calls.rs:683 delete `!`, and src/check/eff.rs:1877 delete `stores`.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct Best: forget { r: &Int }
fn main() -> Int {
    { let t = 1; let u = &t; () };
    let x = 3;
    let best = Best { r: &x };
    let keep = |c: &Int| -> Unit { best.r = c; };
    let twice = |c: &Int| -> Unit { keep(c); keep(c) };
    { let y = 9; twice(&y); () };
    *best.r
}
