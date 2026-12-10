// corpus.md §5.L.12 R-alias-redefined ❌ W-Name

// A user alias redefines the prelude's `realtime`, which would loosen every `within realtime` limit.
//~ ERROR W-Name @5
limit realtime = names only {Throw} ground {};
fn f[t: Throw]() -> Unit within realtime { t.throw("x") }
fn main[t: Throw]() -> Int { f[t](); 0 }
//| limit realtime = names only {Throw} ground {};
//| fn f[t: Throw]() -> Unit within realtime { t.throw("x") }
//| fn main[t: Throw]() -> Int { f[t](); 0 }
