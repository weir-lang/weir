// corpus.md §5.W.25 A-array-core-box-field ✅ R-EntryFact: an `Array[n]` place's length is the constant `n` wherever the place is, so the proved element built-ins take an array field reached through a box (`&mut b.xs`), a `&mut S` (`&mut (*s).xs`) or a `&S` (`&(*s).xs`) at a literal index below `n`
// `b.xs[2]` becomes 30, `w.xs[1]` 5: 30 + 40 + 10 + 5. The proved forms used to need the array in a local or a field of one (`len_term` took the field path first).
//~ OUTCOME value 85
struct W: forget { xs: Array[4] Int, tag: Int }
fn poke(s: &mut W) -> Int {
    let m = array_mut(&mut (*s).xs, 1usize);
    *m = 5;
    array_get(&(*s).xs, 3usize)
}
fn peek(s: &W) -> Int { array_get(&(*s).xs, 0usize) }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] W { xs: [1, 2, 3, 4], tag: 9 };
    let m = array_mut(&mut b.xs, 2usize);
    *m = 30;
    let t = array_get(&b.xs, 2usize);
    let w = W { xs: [10, 20, 30, 40], tag: 1 };
    let u = poke(&mut w) +% peek(&w) +% array_get(&w.xs, 1usize);
    destroy[f] b;
    t +% u
}
