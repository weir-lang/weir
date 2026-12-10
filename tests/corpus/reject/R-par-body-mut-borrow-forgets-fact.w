// corpus.md §5.K.147 R-par-body-mut-borrow-forgets-fact ❌ R-Par, R-OverflowFact: a `par` body that borrows the clause's `x` `&mut` shares it between threads (R-Par) and may write it behind the fact `x < 10u8`, which dies at the `par`: `add_proved(x, 1u8)` is R-OverflowFact too (decision 7800)

// The writes of a `par` body to storage outside it (`check::free_writes`, its index its own) end the facts on that storage at the `par`, as a closure's do where it is made (`unsettle_writes`). With none (the landing pass of decision 7746 left `free_writes -> vec![]` unkilled, mutants.land/883364ec-7fe277dc.txt) the fact outlived the branches, which hand `&mut x` to `look` and write nothing, and only R-Par was reported. Every write a branch makes outside it is R-Par, so the fact is never what decides the verdict; run unchecked, no monitor fires (`look` writes nothing).
//~ ERROR R-Par @11
//~ ERROR R-OverflowFact @12
fn look(p: &mut u8) -> Unit { () }
effect Go { tail op go(x: u8) -> u8; }
handler P[th: Threads] for Go shared strict cross {
    tail go(x: u8) {
        if x < 10u8 {
            par[th] i in 0..2 { look(&mut x); () };
            add_proved(x, 1u8)
        } else {
            0u8
        }
    }
}
fn main[th: Threads]() -> u8 { with g = P[th] { g.go(3u8) } }
