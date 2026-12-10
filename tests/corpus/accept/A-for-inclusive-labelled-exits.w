// corpus.md §5.K.50 A-for-inclusive-labelled-exits ✅ W-For: an inclusive loop runs at its bound, and a labelled `continue` or `break` in an inner loop re-enters or leaves the outer one (value 26)
// (kills `src/interp.rs:557:86: replace == with != in ForState::step`, `src/interp.rs:4113:65: replace == with != in M<'a, 'p, 't>::exit`, `src/interp.rs:4115:42: replace match guard mine(&l) with true in M<'a, 'p, 't>::exit`, `src/interp.rs:4116:42: replace match guard mine(&l) with true in M<'a, 'p, 't>::exit`) A-for-exits pins no value. `250u8..=255u8` runs six times; `continue 'o` skips the outer body's `+100`, and `break 'o` at `i == 2` ends both loops: 6 + 10 + 10.
//~ OUTCOME value 26
fn main() -> Int {
    let n: Int = 0;
    for k in 250u8..=255u8 { n = n +% 1 };
    for 'o i in 0..4 {
        for j in 0..4 {
            if j == 1 { continue 'o } else { () };
            if i == 2 { break 'o } else { () };
            n = n +% 10
        };
        n = n +% 100
    };
    n
}
