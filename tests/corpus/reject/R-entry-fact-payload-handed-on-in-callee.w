// corpus.md §5.K.207 R-entry-fact-payload-handed-on-in-callee ❌ R-EntryFact: a callee hands the payload it matched by `&mut` to another function, which writes it: the caller knows nothing of the payload after
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn set(p: &mut usize) -> Unit { *p = 100usize; }
fn w(o: &mut Option<usize>) -> Unit { match &mut *o { Some(p) => set(p), None => () } }
fn f(s: &Slice u8) -> u8 {
    let r = pick(s);
    w(&mut r);
    match r { Some(i) => byte_at(s, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
