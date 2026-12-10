// corpus.md §5.S.4 R-loan-use-ends-reborrow-holder-moved ❌ R-Loan: `w = &*h.m` is taken through `h`, a struct holding an `&mut`, and `h` is moved into `k` before `w` is read: the move is a use of what holds the `&mut`, which ends the reborrows taken through it (clause 14), as Rust refuses the move of a borrowed value (E0505) (decision 7950)
// Kills `value_use_ends_reborrows` deleted (r7820 K6Gate mutant 30), under which the read is R-Escape: a non-`copy` holder is moved, not reborrowed, so `copy_reborrow` takes no loan of it.
//~ ERROR R-Loan @10
struct W: forget { m: &mut Int }
fn main() -> Int {
    let n = 1;
    let h = W { m: &mut n };
    let w = &*h.m;
    let k = h;
    *w
}
