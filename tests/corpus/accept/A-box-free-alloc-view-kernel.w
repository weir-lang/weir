// corpus.md §5.L.2 A-box-free-alloc-view-kernel ✅ R-Bound: a handler reclaiming a box through its `Alloc` parameter performs only that capability's `free`, so a user allocator whose `alloc` is `fallible` meets the handler's bound
// S6 R7, `supply_frees`' `view_as`: the reclaim sees `a` as a `Free`, so `H`'s `tail` clause takes no A edge from `UA`'s `fallible alloc` and inference leaves `al`'s `alloc` unconstrained. Pins `KW.check`'s `viewAs`, without which `KW.check` reported R-Bound at the inner `with` (fragment generator seed 11103). Trace `alloc, free`.
//~ OUTCOME value 3
//~ TRACE alloc, free
struct R: forget { f: Int }
effect E { tail op put(b: Box[_] R) -> Unit; }
handler H[al: Alloc] for E { tail put(b: Box[_] R) { destroy b } }
handler UA[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(m: Mem[_]) { event("free"); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
fn main[rt: Alloc]() -> Int {
    with a = UA[rt] { with h = H[a] { h.put(new[a] R { f: 3 }); 3 } }
}
