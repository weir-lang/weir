// corpus.md §5.W.1 R-fact-borrow-closure-writes ❌ R-OverflowFact
// `b` borrows region storage that `set` writes through the handle `h` it captures: the call writes region storage, so `b.len < 10` dies at `set()`; unchecked, `add_proved` overflows.
//~ ERROR R-OverflowFact @11
//~ UNCHECKED violation fact
struct V: forget copy { len: u32, cap: u32 }
fn main[al: Alloc]() -> u32 {
    let p = arena[al]();
    let h: Ref[p] V = alloc_ref(p, V { len: 3u32, cap: 10u32 });
    let b = &*h;
    let set = || -> Unit { h.len = 4294967295u32; };
    if b.len < 10u32 { set(); add_proved(b.len, 1u32) } else { 0u32 }
}
