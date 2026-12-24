// corpus.md §5.K.30 R-fact-element-held-mut ❌ R-EntryFact: a write through the `&mut` an element holds changes `(*b).p`, a fact of which was learned after the element took it
// `**e` lies where the element's `&mut` points, not in the element (R-OverflowFact clause 9; decision 15835).
//~ ERROR R-EntryFact @14
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn at(s: &mut Slice &mut Int, i: usize) -> &mut {s[i]} &mut Int requires i < s.len {
    unsafe { ptr_mut(ptr_offset(slice_ptr(s), i)) }
}
fn go(b: &mut B) -> Int {
    let v = [&mut (*b).p];
    let s = array_view_mut(&mut v);
    let e = at(s, 0usize);
    if (*b).p < 4 { **e = 5; need((*b).p) } else { 0 }
}
fn main() -> Int { let b = B { p: 2, q: 3 }; go(&mut b) }
