// corpus.md §5.W.16 A-const-fact-bound ✅ R-EntryFact, R-OverflowFact: a loop over `0..CAP` proves its accesses with no `Panic`

// `CAP` is the integer constant 16 in the fact fragment: in `get`'s `requires i < CAP`, at the loop's guard, and in `sub_proved(CAP, 1usize)`, which needs `CAP >= 1`. Nothing names `Panic`. Value 15 + 16 = 31.
// --- shared setup ---
fn get(b: &Array[CAP] u8, i: usize) -> u8 requires i < CAP {
    match byte_get(array_view(b), i) { Some(x) => x, None => 0u8 }
}
// --- case ---
//~ OUTCOME value 31
const CAP: usize = 16usize;
fn main() -> usize {
    let b: Array[CAP] u8 = array_repeat(0u8, CAP);
    let i = 0usize;
    let s = 0u8;
    loop {
        if i < CAP {
            byte_put(array_view_mut(&mut b), i, 1u8);
            s = s +% get(&b, i);
            i = add_proved(i, 1usize);
        } else { break }
    };
    sub_proved(CAP, 1usize) +% bytes_len(array_view(&b))
}
//| const CAP: usize = 16;
//| fn main() -> usize {
//|     let b = [0u8; CAP];
//|     for i in 0usize..CAP { b[i] = 1u8 }
//|     (CAP - 1) + b.len()
//| }
