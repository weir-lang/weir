// corpus.md §5.V R-drops-alloc-precision ❌ R-DropRow: a known over-refusal (decision 7308): `f<T: drops {al}>` hands its `T` to `h`, whose pool holds that `Alloc`, at a struct whose glue takes the `Alloc` itself
// A `drops` bound's `Alloc` gives an instance only its `Free` (R-TypeBound clause 7), whatever holds its values: here only `h` destroys `GA`, with the `Alloc` itself, so the run is quiet and no monitor fires. Pinned so a change that recovers it shows as a verdict change; the program destroys `GA` in code holding the `Alloc` non-generically instead, or gives `GA` glue that needs only `Free`.
//~ ERROR R-DropRow @7
struct GA: destruct { n: Int } drop[a: Alloc] { () }
fn h<U: drops {a}>[a: Alloc](x: U) -> Int { destroy x; 0 }
fn f<T: drops {al}>[al: Alloc](x: T) -> Int { h<T>[al](x) }
fn main[al: Alloc]() -> Int { f<GA>[al](GA { n: 1 }) }
