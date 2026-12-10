// corpus.md §5.A R-decl-twice-install-cycle ❌ W-Name A handler declared twice (here beside the prelude's `LocalExecutor`) that installs itself: the installation cycles keyed the first declaration, the recheck the last, and checking overflowed the stack (decision 272)
//~ ERROR W-Name @4
effect Get { tail op get() -> Int; }
handler LocalExecutor for Get { tail get() { with io = LocalExecutor { 7 } } }
fn main() -> Int { 1 }
