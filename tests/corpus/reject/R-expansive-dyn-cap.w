// corpus.md §5.K.34 R-expansive-dyn-cap ❌ W-Type clause 13: a capability in a `dyn fn` type is a use of its effect, as one in a `fn` type is, so an op taking `E1<Option<T>>`'s in either never stops growing
//~ ERROR W-Type @4
//~ ERROR W-Type @5
effect E1<T> { tail op m(cb: &Box[heap] dyn fn[e: E1<Option<T>>]() -> Int) -> Int; }
effect E2<T> { tail op m(cb: fn[e: E2<Option<T>>]() -> Int) -> Int; }
fn main() -> Int { 0 }
