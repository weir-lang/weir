// corpus.md §5.L.4 R-loan-element-past-a-view-field ❌ R-Loan: an element declared of a field that is a struct holding a view lies where the view points, so the storage it was cut from may not be written while the element is held
// A field is a place of the parameter's storage only where its elements are held inline: of a struct that carries a borrow they are not (R-Disjoint clause 4, decision 16292).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct V: forget { s: &Slice Int, k: Int }
struct C: forget { v: V, n: Int }
fn el(c: &C, i: usize) -> &{c.v[i]} Int requires i < 2 { unsafe { ptr_ref(ptr_offset(slice_ptr((*c).v.s), i)) } }
fn main() -> Int {
    let a = [1, 2, 3];
    let c = C { v: V { s: array_view(&a), k: 0 }, n: 0 };
    let p = el(&c, 0usize);
    a = [7, 8, 9];
    *p
}
