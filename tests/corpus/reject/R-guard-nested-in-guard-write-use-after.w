// corpus.md §5.K.58 R-guard-nested-in-guard-write-use-after ❌ R-Loan: a guard inside an `on_abort` block, whose abort a `with` in that block catches, ends the loans of what it writes for the outer guard's abort paths too
// As R-guard-write-use-after-kernel, with the write `b = S {}` in a guard nested in the outer guard's block, run when `d.throw` aborts to the inner `Catch`. The inner guard's logged loan ends join the outer guard's log (decision 703), so the abort path of `c.throw` ends the loan `&b` the outer guarded expression stored in `r`. (kills `src/check/drops.rs:1126:20: delete ! in Checker<'p>::check_on_abort`)
//~ ERROR R-Loan @16
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch {
        { r = &b; c.throw("x") } on_abort {
            with d = Catch { d.throw("y") on_abort { b = S {}; } };
        }
    };
    peek(r)
}
