// corpus.md §5.K.207 R-entry-fact-payload-set-through-answered-option ❌ R-EntryFact: `am` answers an `&mut` to the payload of `r` in an `Option`, and the arm that takes it by value writes 100: the bound `pick` ensures of the payload is gone
// Unchecked, `byte_at` reads past the one byte. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn am(o: &mut Option<usize>) -> Option<&mut usize> { match &mut *o { Some(p) => Some<&mut usize>(p), None => None<&mut usize>() } }
fn f(s: &Slice u8) -> u8 { let r = pick(s); match am(&mut r) { Some(p) => { *p = 100usize; }, None => () }; match r { Some(i) => byte_at(s, i), None => 0u8 } }
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
