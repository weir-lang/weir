// corpus.md §5.K.208 R-escape-element-of-a-borrow-made-in-a-block ❌ R-Escape: `get` answers with an element of the array in `p`; its operand is a block's value, and `eat(p)` ends what `r` borrows
// Found by breaking the self-hosted check: without what `element` (origin.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Escape @11
//~ UNCHECKED outcome
struct P: forget { t: Array[2] Int }
fn at(v: &Slice Int, i: usize) -> &{}
Int requires i < v.len { unsafe { ptr_ref(ptr_offset(slice_ptr(v), i)) } }
fn get(p: &P) -> &{p.t[0]}
Int { at(array_view(&p.t), 0) }
fn eat(p: P) -> Unit {}
fn v1(p: P) -> Int { let r = get({ let k = &p; k }); eat(p); *r }
fn main() -> Int { 0 }
