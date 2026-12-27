// corpus.md §5.K.40 R-expansive-handed-to-an-op ❌ W-Type clause 13: a value of a type that grows in its own argument, handed to an operation, is refused at once, as one destroyed through an `&mut` is (R-expansive-destroy-through-mut)
//~ ERROR W-Type @5
effect Give<T: forget> { tail op give(x: T) -> Unit; }
handler G<T: forget> for Give<T> { tail give(x: T) { forget x } }
enum L<T: forget>: forget { Nil, Cons(T, Ref[heap] L<Option<T>>) }
fn give<T: forget>(l: L<T>) -> Int { with s = G<L<T>>() { s.give(l); 0 } }
fn main() -> Int { give<Int>(Nil<Int>()) }
