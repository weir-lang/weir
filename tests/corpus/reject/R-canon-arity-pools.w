// corpus.md §5.D.1 R-canon-arity-pools ❌ W-TypeArity: a `canon` gives a generic handler no type arguments, and the handler destroys its parameter: the check of what an installation supplies has no argument to judge (`canon_pools`)
//~ ERROR W-TypeArity @5
effect Q<T> { tail op q(x: T) -> Unit row {Free}; }
handler H<T>[fr: Free] for Q<T> { tail q(x: T) { destroy x } }
canon Q<Int> = H;

fn main() -> Int { 1 }
