// corpus.md §5.K.207 R-entry-fact-payload-set-by-earlier-closure ❌ R-EntryFact: a closure that assigns `o` is made before `pick` ensures the bound of its payload, and called after
// Unchecked, `byte_at` reads past the one byte of `b`. Found by TailW beside the self-hosted check.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn f(b: &Slice u8) -> u8 {
    let o = pick(b);
    let c = || -> Unit { o = Some<usize>(99usize); };
    o = pick(b);
    c();
    match o { Some(i) => byte_at(b, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
