// corpus.md §5.K.43 A-generic-fork-deep ✅ W-TypeArity, R-TypeBound: a type whose two parts are inside one field is walked once per instance
// `O<T>` reaches `T` twice inside one field, a tracked owner listing it twice, and `B<T>` through two boxes, 64 levels of each: a walk enters each (query, instance) pair once (decision 7276), where a walk by paths takes 2^64 steps (decision 620 kept results below such declarations instead). Destruction and needs-drop stop at an owner (`destr_in`, `needs_drop_in`), so of the walks only portability reads a release list, which `owners` never asks: A-generic-fork-deep-portable pins portability's walk of it. The result is 1.
//~ OUTCOME value 1
struct O<T>: destruct { t: Tracked[T, T] }
struct B<T>: destruct { a: Box[home] T, b: Box[home] T }
fn owners(x: &O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 1 }
fn boxes(x: &B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<B<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 2 }
fn main() -> Int { 1 }
