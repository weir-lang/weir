// corpus.md §5.V A-generic-free-arg-any-home ✅ a homed generic struct's argument may be a type parameter whose `drops` bound names a `Free` of any region
// Was R-generic-drops-free-homed-default (decision 432): `H<T>` with `T: drops {f}`, `f: Free` not of `home`, was refused because the homed default `drops {Free}` admitted only `home`'s `free`. A struct's type parameter takes no `drops` bound now; an instance's drop row is computed from its arguments and checked where it is destroyed (decision 642).
// Forming `&H<T>` destroys nothing.
effect Lg { tail op log(m: Str) -> Unit; }
struct P: forget { x: Int }
struct H<T>: destruct { b: Box[home] P, v: T }
fn g<T: drops {f}>[f: Free](x: &H<T>) -> Int { 0 }
fn main() -> Unit { () }
