// corpus.md §5.K.40 R-expansive-destroy-through-mut ❌ W-Type, R-Store, W-ExplicitDrop: `L<T>` holds `L<Option<T>>`; what an `&mut` of it names is walked once a declaration, so the refusal comes at once
// Before decision 16790 the walk of R-Spawn clause 15 (`Index::unnamed`) entered each instance, one larger than the last, and `weir check` did not end.
//~ ERROR W-Type @7
//~ ERROR R-Store @9
//~ ERROR W-ExplicitDrop @9
//~ ERROR W-Type @9
enum L<T: forget>: destruct { Nil, Cons(T, Rc[heap] L<Option<T>>) }
fn len<T: forget copy>[fr: Free[heap]](l: L<T>) -> Int {
    match l { Nil => 0, Cons(x, r) => { let z = &mut *r; destroy z; 1 } }
}
fn main[fr: Free[heap]]() -> Int { len<Int>[fr](Nil<Int>()) }
