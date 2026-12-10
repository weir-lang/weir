// R-Canon clause 1's note names the first earlier declaration a `canon` overlaps, in program
// order across a named `Self` head and a parameter one (`first_overlaps`, `merged`): `Eq`'s third
// declaration (line 11) meets `Foo`'s (line 9) before the parameter's (line 10), `Ord`'s (line
// 15) the parameter's (line 13) before `Foo`'s (line 14).
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
effect Ord<Self_> { tail op lt(__self: &Self_, o: &Self_) -> Bool; }
struct Foo: forget { x: Int }
handler H<T> for Eq<T> { tail eq(__self: &T, o: &T) { true } }
canon Eq<Foo> = H<Foo>;
canon<T> Eq<T> = H<T>;
canon Eq<Foo> = H<Foo>;
handler L<T> for Ord<T> { tail lt(__self: &T, o: &T) { false } }
canon<T> Ord<T> = L<T>;
canon Ord<Foo> = L<Foo>;
canon Ord<Foo> = L<Foo>;
fn main() -> Int { 0 }
