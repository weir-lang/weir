// corpus.md §5.W.22 A-simd-add-trap ✅ R-PanicSite: `add[p]` on two vectors traps when any lane overflows, with the scalar's message; `saturating_add` clamps lane by lane
// Lane 1 of `[100, 120] + [1, 10]` passes `i8::MAX`; the saturating sum above it is `[101, 127]` and is never returned.
//~ OUTCOME halt "integer overflow"
//~ TRACE fatal:integer overflow
fn main[p: Panic]() -> Int {
    let a = simd_with_lane(simd_splat<Simd[2] i8>(100i8), 1usize, 120i8);
    let b = simd_with_lane(simd_splat<Simd[2] i8>(1i8), 1usize, 10i8);
    let s = saturating_add(a, b);
    let t = add[p](a, b);
    from<i8, Int>(simd_reduce_add(s +% t))
}
