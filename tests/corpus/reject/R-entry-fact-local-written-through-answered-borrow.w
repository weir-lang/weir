// corpus.md §5.K.207 R-entry-fact-local-written-through-answered-borrow ❌ R-EntryFact: `id` answers its `&mut usize`, and a write through the answer changes the local `n` that the `if` around compared
// Unchecked, `byte_at` reads past the one byte. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @6
//~ UNCHECKED violation fact
fn id(x: &mut usize) -> &mut usize { x }
fn f(b: &Slice u8) -> u8 { let n = 0usize; if n < b.len { let q = id(&mut n); *q = 100usize; byte_at(b, n) } else { 0u8 } }
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
