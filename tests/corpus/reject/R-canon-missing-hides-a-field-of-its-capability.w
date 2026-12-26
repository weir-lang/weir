// corpus.md §5.K.208 R-canon-missing-hides-a-field-of-its-capability ❌ R-Canon: no `canon` declares a handler of `Tr`, so it is no trait; `h.go`, which names a capability as a struct, is in the body of that `with`, and nothing is told of it
// Found by breaking the self-hosted check: with a mutant of `canonical` (install.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @6
//~ UNCHECKED ill-formed
effect Tr<Self_> {}
fn main() -> Int { with h = canon Tr<Int> { h.go }; 0 }
