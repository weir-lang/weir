// corpus.md §5.K.50 R-fact-region-write-closure ❌ R-OverflowFact: a closure called or handed on that writes region storage ends every fact on a field read through a borrow; a call other than `bytes_len`/`str_len` has no length
// (kills `src/check/facts.rs:1622:17: replace |= with &= in Checker<'p>::forget_call`, `src/check/facts.rs:1635:30: replace match guard sig.puts.is_empty() with true in Checker<'p>::forget_call`, `src/check/facts.rs:1375:21: replace && with || in Checker<'p>::affine_of`) `p` may borrow the arena object `r` handles, and `f` writes it through `r`, not `p`, so only its `puts` tell (R-OverflowFact clause 8). `none(&b)` is no term, though its argument has a constant length. Static only.
//~ ERROR R-OverflowFact @10
//~ ERROR R-OverflowFact @14
//~ ERROR R-OverflowFact @17
struct V: forget copy { len: u32, cap: u32 }
fn run(f: fn() -> Unit) -> Unit { f() }
fn called(p: &V, r: Ref[_] V) -> u32 {
    let f = || -> Unit { r.len = 4294967295u32; };
    if p.len < p.cap { f(); add_proved(p.len, 1u32) } else { 0u32 }
}
fn handed(p: &V, r: Ref[_] V) -> u32 {
    let f = || -> Unit { r.len = 4294967295u32; };
    if p.len < p.cap { run(f); add_proved(p.len, 1u32) } else { 0u32 }
}
fn none(b: &Slice u8) -> usize { 0usize }
fn one() -> usize { let b: Array[4] u8 = array_repeat(0u8, 4); sub_proved(none(array_view(&b)), 1usize) }
fn main() -> u32 { 0u32 }
