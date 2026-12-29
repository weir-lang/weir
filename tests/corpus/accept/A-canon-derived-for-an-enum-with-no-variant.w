// corpus.md §5.K.208 A-canon-derived-for-an-enum-with-no-variant ✅ R-Canon: the derived `Clone` of an enum that has no variant (value 0)
// Found by breaking the self-hosted check: with a mutant of `edges` (row.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_;}
enum Shape: destruct {}
fn clone_of<T: reflect(Clone)>(x: &T) -> T {
    comptime match &*x {
        [v](p) => [v] { [f]: with h = canon Clone<f> { h.clone(&p.[f]) } },}
}
handler DeriveClone<T: reflect(Clone)> for Clone<T> {
    tail clone(__self: &T) { clone_of<T>(__self) }
}
canon Clone<Shape> = DeriveClone<Shape>;
fn main() -> Int { 0}
