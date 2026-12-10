// corpus.md §5.K.14 A-home-owner-arg-borrows-other ✅ R-Home

// The owner argument `sel(q, x)` borrows `q` and `x`, but only `q` borrows an owner, so it names region `q`, which `m: L[q]` is in (value 3). (kills
// `src/check/calls.rs:98:5: replace binds_region -> bool with true`; `src/check/calls.rs:120:48: replace match guard binds_region(&l.ty) with true in owner_arg_region`)
//~ OUTCOME value 3
struct L: forget { to: Ref[home] Int }
fn pick(a: &Arena, l: L[a]) -> Int { *l.to }
fn sel(q: &Arena, x: &Int) -> &Arena { q }
fn mid(q: &Arena, x: &Int, m: L[q]) -> Int { pick(sel(q, x), m) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = L { to: alloc_ref(a, 3) };
    let n = 4;
    mid(&a, &n, l)
}
//| fn sel(q: &Arena, x: &Int) -> &Arena { q }
//| fn mid(q: &Arena, x: &Int, m: L[q]) -> Int { pick(sel(q, x), m) }
