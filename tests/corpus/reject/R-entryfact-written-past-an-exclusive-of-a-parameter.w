// corpus.md §5.K.17 R-entryfact-written-past-an-exclusive-of-a-parameter ❌ R-EntryFact, R-UnusedCap: a write of all that a parameter leads to, by an `&mut` of the parameter, ends what is known of its fields; found by the mutate fuzz (decision 16999)
//~ ERROR R-EntryFact @14
//~ ERROR R-EntryFact @21
//~ ERROR R-EntryFact @28
//~ ERROR R-UnusedCap @31
//~ UNCHECKED violation fact
struct S: forget copy { a: Int, n: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn whole(s: &mut S) -> Unit { *s = S { a: 1, n: 100 } }
fn by_call(s: &mut S) -> Int {
    let w = &mut s;
    if s.n < 4 {
        whole(&mut **w);
        need(s.n)
    } else { 0 }
}
fn by_store(s: &mut S) -> Int {
    let w = &mut s;
    if s.n < 4 {
        **w = S { a: 1, n: 100 };
        need(s.n)
    } else { 0 }
}
fn deeper(s: &mut &mut S) -> Int {
    let w = &mut *s;
    if (**s).n < 4 {
        **w = S { a: 1, n: 100 };
        need((**s).n)
    } else { 0 }
}
fn main[pn: Panic]() -> Int {
    let s = S { a: 0, n: 0 };
    by_call(&mut s)
}
