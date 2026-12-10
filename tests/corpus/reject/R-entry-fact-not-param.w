// corpus.md §5.W.3 R-entry-fact-not-param ❌ W-Name
// An entry fact names only parameters: `w` is none.
//~ ERROR W-Name @5
struct V: forget copy { len: u32, cap: u32 }
fn at(v: &V, i: u32) -> u32 requires i < v.len, w.len > 0 {
    0u32
}
fn main() -> u32 { 0u32 }
