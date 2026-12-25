// corpus.md §5.K.207 R-entry-fact-payload-written-in-match-mut ❌ R-EntryFact: `pick` ensures a bound of the payload of `o`, and a `match &mut o` then writes the payload: the bound is gone at the next `match`
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn f(b: &Slice u8) -> u8 {
    let o = pick(b);
    match &mut o { Some(p) => { *p = 99usize; () }, None => () };
    match o { Some(i) => byte_at(b, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
