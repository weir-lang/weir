// corpus.md §5.K.207 A-store-through-mut-a-call-answers ✅ R-Store: a borrow is stored through the `&mut` that a call answers, which points into what the caller lent it: `*slot(&mut *b) = m` lands in `*b`, as `*b.d = m` does
// Value 8.
//~ OUTCOME value 8
struct B<T: linear>: destruct { d: Box[home] T }
fn slot<T: linear, r: region>(b: &mut B<T>[r]) -> &mut T { &mut *b.d }
fn put(b: &mut B<&Int>[_], m: &Int) -> Unit { let p = slot<&Int>(&mut *b); *p = m }
fn main[al: Alloc]() -> Int {
    let x = 7;
    let y = 8;
    let b = B<&Int> { d: new[al] (&x) };
    put(&mut b, &y);
    let n = **b.d;
    destroy b;
    n
}
