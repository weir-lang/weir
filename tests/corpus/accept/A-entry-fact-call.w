// corpus.md §5.W.3 A-entry-fact-call ✅ R-EntryFact
// `at` declares `i < v.len`: its body assumes it (so `i + 1` cannot overflow `u32`), and the caller's `if` entails it.
//~ OUTCOME value 3
struct V: forget copy { len: u32, cap: u32 }
fn at(v: &V, i: u32) -> u32 requires i < v.len {
    add_proved(i, 1u32)
}
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    let i = 2u32;
    if i < v.len { at(&v, i) } else { 0u32 }
}
