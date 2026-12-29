// corpus.md §5.K.208 R-entry-fact-of-an-option-another-function-replaced ❌ R-EntryFact: `r` was made by a function that ensures an index within `b.len`, and `w` replaces it by one that is not, through `replace` on the borrow it was handed
// Found by breaking the self-hosted check: with a mutant of `Truths::paid` (value.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn pick(b: &Slice u8) -> Option<usize> ensures Some(i) => i < b.len { if 0usize < b.len { Some<usize>(0usize) } else { None<usize>() } }
fn w(o: &mut Option<usize>) -> Unit { let old = replace(&mut *o, Some<usize>(100usize)); () }
fn f(s: &Slice u8) -> u8 {
    let r = pick(s);
    let r = pick(s);
    w(&mut r);
    match r { Some(i) => byte_at(s, i), None => 0u8 }
}
fn main() -> Int { from<u8, Int>(f(str_bytes("a"))) }
