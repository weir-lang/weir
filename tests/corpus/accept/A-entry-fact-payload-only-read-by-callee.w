// corpus.md §5.K.207 A-entry-fact-payload-only-read-by-callee ✅ R-EntryFact: a callee takes `&mut r`, matches the payload by `&mut` and only reads it: the bound `pick` ensures still holds after
// Neighbour of R-entry-fact-payload-handed-on-in-callee. Value 97.
//~ OUTCOME value 97
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn w(o: &mut Option<usize>) -> Unit { match &mut *o { Some(p) => { let k = *p; () }, None => () } }
fn f(s: &Slice u8) -> u8 {
    let r = pick(s);
    w(&mut r);
    match r { Some(i) => byte_at(s, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
