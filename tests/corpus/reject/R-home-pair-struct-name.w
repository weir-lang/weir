// corpus.md §5.K.14 R-home-pair-struct-name ❌ W-Type

// R-Home pairs a callee region with an argument's only at the same homed struct: `M[b]` passed for `l: L[a]` is a type mismatch, not a clash between `get`'s region `a` and `b`. (kills `src/check/calls.rs:71:59: replace
// match guard n == m with true in region_pairs`) `M[b]` is no `L[_]`: R-Home pairs regions only between the same homed struct, so the mismatch is W-Type, not an R-Home clash between `get`'s region `a` and `m`'s `b`.
//~ ERROR W-Type @10
struct L: forget { to: Ref[home] Int }
struct M: forget { to: Ref[home] Int }
fn get(a: &Arena, l: L[a]) -> Int { *l.to }
fn main[al: Alloc]() -> Int {
    let a = arena[al](); let b = arena[al](); let m = M { to: alloc_ref(b, 1) }; get(&a, m)
}
//| fn get(a: &Arena, l: L[a]) -> Int { *l.to }
//| let m = M { to: alloc_ref(b, 1) }; get(&a, m)
//~ UNCHECKED violation region-identity
