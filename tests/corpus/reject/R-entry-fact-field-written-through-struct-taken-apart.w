// corpus.md §5.K.207 R-entry-fact-field-written-through-struct-taken-apart ❌ R-EntryFact: a callee keeps a reborrow of its parameter in a struct, takes the struct apart by `match` and writes the field `n` through the part
// Unchecked, `byte_at` reads past the one byte. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
struct S: forget copy { a: usize, n: usize }
struct H: forget { h: &mut S }
fn w(s: &mut S) -> Unit { let t = H { h: &mut *s }; match t { H(q) => { q.n = 100usize; } } }
fn f(b: &Slice u8) -> u8 { let s = S { a: 0usize, n: 0usize }; if s.n < b.len { w(&mut s); byte_at(b, s.n) } else { 0u8 } }
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
