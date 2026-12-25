// corpus.md §5.K.207 R-entry-fact-payload-set-through-answered-borrow ❌ R-EntryFact: a callee assigns through the `&mut` that another function answered of its parameter
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn id(o: &mut Option<usize>) -> &mut Option<usize> { o }
fn w(o: &mut Option<usize>) -> Unit { let q = id(o); *q = Some<usize>(100usize); }
fn f(s: &Slice u8) -> u8 {
    let r = pick(s);
    w(&mut r);
    match r { Some(i) => byte_at(s, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
