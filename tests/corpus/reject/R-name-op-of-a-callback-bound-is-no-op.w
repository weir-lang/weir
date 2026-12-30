// corpus.md §5.K.208 R-name-op-of-a-callback-bound-is-no-op ❌ W-Name: the bound of the callback's capability names `got`, which is no op of `Get`
// Found by breaking the self-hosted check: without what `fn_caps` (formed.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR W-Name @6
//~ UNCHECKED outcome
effect Get { tail op get() -> Int; }
fn f(g: fn[a: Get { got: tail }]() -> Int) -> Int { 0 }
fn main() -> Int { 0 }
