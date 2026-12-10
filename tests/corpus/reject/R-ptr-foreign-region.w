// corpus.md §5.V R-ptr-foreign-region ❌ W-Name, R-UnsafeScope: `foreign` is a raw pointer's or a view's region only, and reaching through a `Ptr[foreign]` is `unsafe`; unchecked, the read fires the `raw` monitor, since the interpreter holds no memory C owns (R-Provenance clause 4)
// No allocator serves `foreign`, so a `Box`, `Ref`, `Gen` or `Rc` in it would be a value no handler made and no `Free` gives back; W-Name at each. A `Ptr[foreign] Ptr[foreign] u8` (C's `char **`) and a `&Slice[foreign] u8` are well-formed. Each `Ptr[foreign]` vouches for its own `foreign` only: a `Ptr[foreign] Box[foreign] Int` is W-Name at the box (line 12).
// (decision 5095; kills `src/check/places.rs:878:34: replace -= with += in Checker<'p>::resolve_written` and `-= with /=`, as of 7ff68178, under which the pointer's count of `foreign`s it vouches for stayed at one or grew, so it vouched for the box too)
//~ ERROR W-Name @9
//~ ERROR W-Name @10
//~ ERROR W-Name @12
//~ ERROR R-UnsafeScope @17
//~ UNCHECKED violation raw
struct S: forget { b: Box[foreign] Int }
fn f(r: Ref[foreign] Int) -> Int { 0 }
fn g(p: Ptr[foreign] Ptr[foreign] u8, s: &Slice[foreign] u8) -> Int { 0 }
fn h(p: Ptr[foreign] Box[foreign] Int) -> Int { 0 }
fn main() -> Int {
    let p: Ptr[foreign] u8 = ptr_from_addr<u8>(4096usize);
    let q = ptr_offset(p, 2usize);
    let n = if ptr_is_null(q) { 1 } else { 0 };
    let v = ptr_read(q);
    n +% from<u8, Int>(v)
}
