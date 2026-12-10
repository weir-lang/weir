// corpus.md §5.K.57 R-loop-closure-warm-loan-body-local ❌ R-Escape: a closure's inner loop, warm-started in the outer loop's second pass, does not count the loan `&mut x` of its body's `x` as a loan of the next iteration's `x`
// The inner loop's head has `r` holding the loan `&mut x` of the body local `x` (R-Escape where `x` ends). The warm start (decision 688) carries that loan with its storage cut to the nodes declared before the loop, as a pass's undo cuts it, so in the outer loop's second pass `x = 1` ends nothing `r` holds and `*r` reports no R-Loan, as in a cold check of the closure. (kills `delete field base from struct super::loans::Loan expression in HeadState::of`)
//~ ERROR R-Escape @15
fn main() -> Int {
    let i = 0u32;
    loop {
        let f = || -> Unit {
            let y = 0;
            let r = &mut y;
            let j = 0u32;
            loop {
                let x = 0;
                x = 1;
                let z = *r;
                r = &mut x;
                if j < 1u32 { j = add_proved(j, 1u32) } else { break }
            };
        };
        f();
        if i < 1u32 { i = add_proved(i, 1u32) } else { break }
    };
    1
}
