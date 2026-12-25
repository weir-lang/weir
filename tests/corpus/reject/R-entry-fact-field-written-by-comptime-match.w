// corpus.md §5.K.207 R-entry-fact-field-written-by-comptime-match ❌ R-EntryFact: a `comptime match &mut s` writes the field `n` that the `if` around compared
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
struct S: forget copy { o: Option<usize>, n: usize }
fn f(b: &Slice u8) -> u8 {
    let s = S { o: None<usize>(), n: 0usize };
    if s.n < b.len { comptime match &mut s { [v](p) => { p.n = 99usize; () } }; byte_at(b, s.n) } else { 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
