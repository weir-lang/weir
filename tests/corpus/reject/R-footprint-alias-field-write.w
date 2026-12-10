// corpus.md §5.W.5 R-footprint-alias-field-write ❌ R-OverflowFact: a write through an alias of a parameter's field is a write of everything, not the alias's path taken under the parameter
// `w` borrows `s.i`, so `w.x` is `s.i.x`; the path after `w` is no path of `*s`, so `grow`'s footprint is everything and `s.m`'s fact dies. Footprint `{i, x}` (the `&mut s.i` borrow, then `w`'s path read as `s`'s) would keep it. R-footprint-alias-write writes through a reborrow of the whole pointee. (kills `src/check/footprint.rs:175:36: replace match guard *root == pf.local with true in Checker<'_>::note_write`)
//~ ERROR R-OverflowFact @11
struct I: forget copy { x: u32, y: u32 }
struct S: forget copy { i: I, m: u32 }
fn grow(s: &mut S) -> Unit { let w = &mut s.i; w.x = 4294967295u32; }
fn main() -> u32 {
    let s = S { i: I { x: 1u32, y: 1u32 }, m: 2u32 };
    if s.m < 10u32 {
        grow(&mut s);
        add_proved(s.m, 1u32)
    } else { 0u32 }
}
