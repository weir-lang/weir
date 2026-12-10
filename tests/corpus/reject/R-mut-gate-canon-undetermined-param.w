// corpus.md §5.K.196 R-mut-gate-canon-undetermined-param ❌ R-Canon: `canon<T> G<S, T>` leaves `T` determined neither by `Self` (`S`) nor through a bound: `Self` determines a trait's other arguments (R-Canon clause 1)
// (kills `src/check/reflect.rs:1037:9: replace Checker<'p>::check_canon_determined with ()` and `src/check/reflect.rs:1039:57: replace && with || in Checker<'p>::check_canon_determined`, as of 84896eb4, under which the declaration was accepted, the second by taking every parameter for one `Self` names)
//~ ERROR R-Canon @7
effect G<Self_, A> { tail op get(__self: &mut Self_) -> Int row {}; }
struct S: destruct {}
handler Hs<T> for G<S, T> { tail get(__self: &mut S) { 1 } }
canon<T> G<S, T> = Hs<T>;
fn main() -> Int { 0 }
