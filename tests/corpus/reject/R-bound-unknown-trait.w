// corpus.md §5.D.1 R-bound-unknown-trait ❌ W-Name: a `canon` or `reflect` bound names an effect that does not exist, on a function, a struct, an effect and a `canon` nothing uses
//~ ERROR W-Name @11
//~ ERROR W-Name @12
//~ ERROR W-Name @13
//~ ERROR W-Name @14
//~ ERROR W-Name @15
//~ ERROR W-Name @16
effect Eq<S> { tail op eq(a: &S) -> Int; }
handler H<T> for Eq<T> { tail eq(a: &T) { 1 } }

fn f<T: canon(Nope)>(x: &T) -> Int { 1 }
fn g<T: reflect(Nope)>(x: &T) -> Int { 1 }
struct S<T: canon(Nope)>: forget { a: T }
enum N<T: canon(Nope)>: forget { A(T) }
effect E<T: canon(Nope)> { tail op o(a: &T) -> Int; }
canon<T: canon(Nope)> Eq<T> = H<T>;

fn main() -> Int { 1 }
