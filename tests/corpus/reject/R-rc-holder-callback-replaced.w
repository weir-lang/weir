// corpus.md §5.S.6 R-rc-holder-callback-replaced ❌ R-Loan: a closure handed to a callee that runs it replaces the captured `c` while `s = &*c` lives, which ends the loan of `c` (decision 7824)
// The closure handed on assigns its capture `c`, so the writer's frontier names `c` as storage it assigns and the holder loan ends (`frontier_holders`); kept, the read lands in the freed cell. Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn run(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let s = &*c;
    run(|| -> Unit { let o = replace(&mut c, rc[al](7)); destroy[al] o });
    let v = *s;
    destroy[al] c;
    v
}
