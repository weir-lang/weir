// corpus.md §5.K.207 R-entry-fact-payload-set-through-if-borrow ❌ R-EntryFact: a callee assigns through a reborrow of its parameter that an `if` picks
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn w(o: &mut Option<usize>) -> Unit { let q = if true { &mut *o } else { &mut *o }; *q = Some<usize>(100usize); }
fn f(s: &Slice u8) -> u8 {
    let r = pick(s);
    w(&mut r);
    match r { Some(i) => byte_at(s, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
