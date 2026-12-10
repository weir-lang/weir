// corpus.md §5.L.3 R-loop-closure-warm-loan-ill-typed ❌ R-Loan, R-Escape, W-Type: the mutant that found R-loop-closure-warm-loan, where `r = &mut x` stores a borrow in an `Int` local

// Found by the mutation fuzzer (`WEIR_MUT_SEED=1`, mutant 804984 of A-loop-nested-deep, `stmt-closure > write-insert`), where `weir check` panicked: the inner loops of the closure, checked again in the outer loop's second pass, started from heads where `r` holds the dead generation of the loan `&mut x`, which that code unit had not taken (decision 688). The type errors leave `r`'s origins as the borrow made them.
//~ ERROR R-Loan @15
//~ ERROR W-Type @15
//~ ERROR W-Type @21
//~ ERROR R-Escape @26
fn main() -> Int {
    let n = 0;
    loop {
        loop {
            let f = || -> Unit {
                let r = 0;
                loop {
                    if r {
                        let x = 0;
                        loop {
                            x = 1;
                            if true {
                                loop {
                                    r = &mut x;
                                    break
                                };
                            } else { break }
                        };
                    } else { break }
                };
            };
            break
        };
    };
    0
}
