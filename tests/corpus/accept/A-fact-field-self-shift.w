// corpus.md §5.K.30 A-fact-field-self-shift ✅ R-OverflowFact: `v.len = add_proved(v.len, 1)` keeps the bound on `v.len` as a shifted fact
// kills src/check/facts.rs:796:65 `==` -> `!=`: the self-assignment `x := x + c` loses the fact on `v.len` when the write is not kept.
//~ OUTCOME value 5
struct V: forget copy { len: u32, cap: u32 }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    if v.len < 5u32 {
        v.len = add_proved(v.len, 1u32);
        add_proved(v.len, 1u32)
    } else { 0u32 }
}
