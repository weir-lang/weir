// corpus.md §5.K.207 R-entry-fact-of-one-abort-of-two ❌ R-EntryFact: two aborts come out of the `with`, and `i` is less than 3 on the first alone
// As R-linear-past-a-with-that-only-an-abort-leaves: past the `with` is known what every abort to it knows.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn at(a: &Array[3] Int, i: usize) -> Int requires i < 3 { let x = array_ref(a, i); *x }
fn main() -> Int {
    let a = [1, 2, 3];
    let i = 0usize;
    let r = with t = Catch { if coin() { i = 1; t.throw("a") } else { i = 7; t.throw("b") } };
    at(&a, i)
}
