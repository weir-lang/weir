// corpus.md §5.K.207 R-entry-fact-payload-written-by-closure-match ❌ R-EntryFact: as R-entry-fact-payload-written-in-match-mut, the `match &mut o` in a closure that is called before the payload is read
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn f(b: &Slice u8) -> u8 {
    let o = pick(b);
    let c = || -> Unit { match &mut o { Some(p) => { *p = 99usize; () }, None => () } };
    c();
    match o { Some(i) => byte_at(b, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
