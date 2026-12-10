// corpus.md §5.K.56 A-generic-fork-deep-portable ✅ R-ShareCap: a handler field whose type reaches a type parameter twice through a tracked owner's release list, 64 levels deep, is asked whether it is portable once per instance
// `O<T>` reaches `T` twice inside one field, a tracked owner listing it twice. Destruction and needs-drop stop at an owner (`destr_in`, `needs_drop_in`), so of the type walks only portability reads its release list (R-RegionRef clause 6), here for the handler's field (`portable_state`). A walk enters each (query, instance) pair once (decision 7276); a walk by paths below `O` takes 2^64 steps. Value 1.
//~ OUTCOME value 1
struct O<T>: destruct { t: Tracked[T, T] }
effect Rd { tail op read() -> Int; }
handler H(x: &O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<O<Int>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>) for Rd { tail read() { 1 } }
fn main() -> Int { 1 }
