// corpus.md §5.K.207 R-entry-fact-field-written-by-callees-comptime-match ❌ R-EntryFact: a callee writes a field through a `comptime match` of its `&mut` parameter
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
struct S: forget copy { a: usize, n: usize }
fn w(s: &mut S) -> Unit { comptime match &mut *s { [v](p) => { p.n = 99usize; () } } }
fn f(b: &Slice u8) -> u8 {
    let s = S { a: 0usize, n: 0usize };
    if s.n < b.len { w(&mut s); byte_at(b, s.n) } else { 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
