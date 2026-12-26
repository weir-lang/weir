// corpus.md §5.W.3 R-entry-fact-payload-write-by-alias ❌ R-EntryFact: a callee writes its `&mut` parameter through a name bound to a borrow of it
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { None<usize>() }
fn id(o: &mut Option<usize>) -> &mut Option<usize> { o }
fn w(o: &mut Option<usize>) -> Unit {
    let q = id(o);
    let o__ = replace(&mut *q , Some<usize>(100usize) );
}
fn f(s: &Slice u8) -> u8 {
    let r = pick(s);
    w(&mut r);
    match r { Some(i) => byte_at(s, i), None => 0u8 } } fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
