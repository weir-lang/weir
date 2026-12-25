// corpus.md §5.K.207 A-closure-assigns-from-inner-closures-borrow ✅ W-ClosureBorrow: a closure that assigns `n` reads through the borrow another closure answers, a borrow of what `q` points to
// Value 5.
//~ OUTCOME value 5
fn get(x: &Int) -> Int { *x }
fn apply(f: fn() -> Unit) -> Unit { f() }
fn h(q: &Int, n: Int) -> Int { let v = || -> &Int { q }; apply(|| -> Unit { n = get(v()) }); n }
fn main() -> Int { let x = 5; h(&x, 0) }
