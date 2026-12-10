// corpus.md §5.K.50 A-fact-quiet-closure-strlen ✅ R-OverflowFact: handing on a closure that writes nothing keeps a fact on a field read through a borrow, and `str_len` of a literal is a constant (value 2)
// (kills `src/check/facts.rs:1635:30: replace match guard sig.puts.is_empty() with false in Checker<'p>::forget_call`, `src/check/facts.rs:2450:13: delete match arm ExprKind::Str(s) in Checker<'p>::len_term`) R-fact-region-write-closure's neighbour: the closure has no `puts` and writes nothing `p` reaches.
//~ OUTCOME value 2
struct V: forget copy { len: u32, cap: u32 }
fn run(f: fn() -> Unit) -> Unit { f() }
fn h(p: &V) -> u32 {
    if p.len < p.cap { run(|| -> Unit { () }); add_proved(p.len, 1u32) } else { 0u32 }
}
fn main() -> usize { let v = V { len: 1u32, cap: 2u32 }; let x = h(&v); sub_proved(str_len("abc"), 1usize) }
