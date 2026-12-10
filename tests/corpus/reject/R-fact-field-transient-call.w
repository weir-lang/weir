// corpus.md §5.W.1 R-fact-field-transient-call ❌ R-OverflowFact
// The call itself still writes through its transient `&mut`: what was known of `v.len` before it dies at it.
//~ ERROR R-OverflowFact @11
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn set_len(v: &mut V, n: u32) -> Unit { v.len = n; }
fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    if v.len < v.cap {
        set_len(&mut v, 4294967295u32);
        add_proved(v.len, 1u32)
    } else { 0u32 }
}
