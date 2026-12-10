// corpus.md §5.K.203 R-foreign-model-attrs-differ ❌ W-Root clause 6: a model declares its linked handler's attributes, so the one capability `main` is checked with is the same whichever the root installs
// `GetLib` is `link shared`, its model `GetSim` exclusive: the root's signature for `Get` takes the linked handler's attributes (`foreign_bound`), which the model would not honour under the interpreter.
//~ ERROR W-Root @6
effect Get { tail op get() -> Int; }
handler GetLib for Get link shared { tail get() { 4 } }
handler GetSim for Get model { tail get() { 4 } }
fn main[p: Get]() -> Int { p.get() }
