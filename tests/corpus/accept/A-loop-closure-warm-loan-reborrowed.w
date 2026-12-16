// corpus.md §5.L.3 A-loop-closure-warm-loan-reborrowed ✅ R-Loan: as R-loop-closure-warm-loan with `s` borrowing the new `b` before writing through it

// The inner loop's warm start in the outer loop's second pass carries the loan `&mut b` its head names, which `b = array_repeat(0u8, 4)` ends; `s` is reborrowed before its use, so nothing reads the ended loan (decision 688).
//~ OUTCOME value 1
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
                s = slice_mut[p](array_view_mut(&mut b), 1, 4);
                put_str[p](s, 0usize, "x");
                if j < 1u32 { j = add_proved(j, 1u32) } else { break }
            };
        };
        f();
        if i < 1u32 { i = add_proved(i, 1u32) } else { break }
    };
    1
}
