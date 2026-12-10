// corpus.md §5.K.14 A-home-reserved-owner-param ✅ R-Home

// An owner parameter spelled `_` names no region of the callee: `L` is `L[_]`, which `l` fixes to `a`, and the owner argument `&b` does not take part (value 3). (kills `src/check/calls.rs:784:37:
// replace || with && in Checker<'p>::check_call`) An owner parameter spelled `_` names no region of `get`: `L` is `L[_]`, the ambient region, which `l` fixes to `a`; the owner argument `&b` does not.
//~ OUTCOME value 3
struct L: forget { to: Ref[home] Int }
fn get(_: &Arena, l: L) -> Int { *l.to }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = L { to: alloc_ref(a, 3) };
    get(&b, l)
}
//| fn get(_: &Arena, l: L) -> Int { *l.to }
//| get(&b, l)
