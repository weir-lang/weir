// corpus.md §5.D.1 R-canon-unknown-region ❌ W-Name (clause 2): a region a `canon` declaration writes, in its effect's arguments or its handler's, is `_`, `heap` or one the declaration binds
// Accepted, `nowhere` matched any region, so a declaration meant for one place served every one.
//~ ERROR W-Name @11
//~ ERROR W-Name @12
//~ ERROR W-Name @13
effect Show<S> { tail op show(s: &S) -> Int; }
effect Less<S> { tail op less(s: &S) -> Int; }
effect Same<S> { tail op same(s: &S) -> Int; }
handler Boxed for Show<Box[_] Int> { tail show(s: &Box[_] Int) { **s } }
handler Any<T> for Less<T> { tail less(s: &T) { 0 } }
canon Show<Box[nowhere] Int> = Boxed;
canon Less<Box[_] Int> = Any<Box[nowhere] Int>;
canon Same<Box[home] Int> = SameBoxed;
handler SameBoxed for Same<Box[_] Int> { tail same(s: &Box[_] Int) { **s } }
fn main() -> Int { 1 }
