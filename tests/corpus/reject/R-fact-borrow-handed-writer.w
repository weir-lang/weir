// corpus.md §5.W.1 R-fact-borrow-handed-writer ❌ R-OverflowFact
// `apply` is handed `set`, a closure that writes the region storage `b` borrows: the fact on `b.len` dies at the call; unchecked, `add_proved` overflows.
//~ ERROR R-OverflowFact @12
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn apply(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc]() -> u32 {
    let p = arena[al]();
    let h: Ref[p] V = alloc_ref(p, V { len: 3u32, cap: 10u32 });
    let b = &*h;
    let set = || -> Unit { h.len = 4294967295u32; };
    if b.len < 10u32 { apply(set); add_proved(b.len, 1u32) } else { 0u32 }
}
