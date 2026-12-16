// corpus.md §5.W.1 A-fact-ne-tightens-bound ✅ R-EntryFact: after `i <= bytes_len(t)`, the `else` of `i == bytes_len(t)` holds `i != bytes_len(t)`, and over the integers a bound a disequality sits on is one tighter, so `byte_at(t, i)` needs no test of `i < bytes_len(t)` (R-OverflowFact clause 13)
// The loop docs/idioms.md writes `while i <= t.len() { if i == t.len() || t[i] == b' ' { … } }`; the facts are tightened as they arrive, so the order of the two tests does not matter.
//~ OUTCOME value 3
fn spaces(t: &Slice u8) -> usize {
    let i = 0usize;
    let n = 0usize;
    loop {
        if i <= bytes_len(t) {
            if i == bytes_len(t) { n = n +% 1usize } else { if byte_at(t, i) == 32u8 { n = n +% 1usize } else { () } };
            i = i +% 1usize
        } else { break n }
    }
}
fn main() -> usize { spaces(b"ab cd e") }
