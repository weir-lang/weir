// corpus.md §5.L.3 R-loop-closure-warm-loan ❌ R-Loan: a closure's inner loop, checked again in the outer loop's second pass from its previous fixpoint, where `s` holds the loan `&mut b`, still sees `b = array_repeat(0u8, 4)` end that loan

// The outer loop takes a second pass (its counter's facts change), which checks the closure body again in a fresh code unit: its inner loop starts from the fixpoint of its run in the first pass (decision 564), where `s` holds the loan `&mut b`, but that unit had not taken the loan yet, so `b = array_repeat(0u8, 4)` ended nothing and `put_str` wrote through `s` into the dropped byte array (accepted at a1bead25 and 0963ed7c). The warm start carries the loans the head's loan nodes stand for (decision 688).
//~ ERROR R-Loan @16
//~ UNCHECKED violation borrow-liveness
fn main[p: Panic]() -> Int {
    let i = 0u32;
    loop {
        let f = || -> Unit {
            let b: Array[4] u8 = array_repeat(0u8, 4);
            let c: Array[4] u8 = array_repeat(0u8, 4);
            let s = slice_mut[p](array_view_mut(&mut c), 1, 4);
            let j = 0u32;
            loop {
                b = array_repeat(0u8, 4);
                put_str[p](s, 0usize, "x");
                s = slice_mut[p](array_view_mut(&mut b), 1, 4);
                if j < 1u32 { j = add_proved(j, 1u32) } else { break }
            };
        };
        f();
        if i < 1u32 { i = add_proved(i, 1u32) } else { break }
    };
    1
}
