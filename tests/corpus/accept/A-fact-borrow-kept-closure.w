// corpus.md §5.W.1 A-fact-borrow-kept-closure ✅ R-OverflowFact: a field read through `&` keeps its fact across a call to a closure that writes nothing it reaches
// `b` borrows region storage; `count` writes only the local `n`, which `b` does not reach, so `b.len < 10` survives `count()` (R-OverflowFact clause 12; decision 629).
//~ OUTCOME value 4
struct V: forget copy { len: u32, cap: u32 }
fn main[al: Alloc]() -> u32 {
    let p = arena[al]();
    let h: Ref[p] V = alloc_ref(p, V { len: 3u32, cap: 10u32 });
    let b = &*h;
    let n = 0u32;
    let count = || -> Unit { n = n +% 1u32; };
    if b.len < 10u32 { count(); add_proved(b.len, 1u32) } else { 0u32 }
}
