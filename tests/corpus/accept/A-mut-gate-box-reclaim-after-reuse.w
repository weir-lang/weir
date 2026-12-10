// corpus.md §5.K.196 A-mut-gate-box-reclaim-after-reuse ✅ R-DropRow clause 9: a box whose field's destructor makes and ends two structs in turn still has its storage reclaimed through the user `Free` clause after its fields are destroyed
// `destroy b` destroys `P`'s field `m` first, whose destructor makes `a` and, after `a` ends, `b`; then the box's storage is reclaimed, `free` (trace `alloc, noisy, free`). A box's slot is not reused when its contents are freed, since its storage outlives them: kills `src/interp/drop.rs:771:17` `&&` → `||` in `free_contents` (as of 84896eb4: the box's slot went back to the free list, `a` and `b` reused it in turn, and the reclaim read `a`'s tombstone, with no region, and freed nothing: trace `alloc, noisy`).
//~ OUTCOME value 1
//~ TRACE alloc, noisy, free
struct T: forget { x: Int }
struct Noisy: destruct { n: Int } drop { { let a = T { x: 1 }; () }; { let b = T { x: 2 }; () }; event("noisy"); () }
struct P: destruct { m: Noisy }
handler MyFree[up: Free] for Free region up { tail free(p: Mem[_]) { event("free"); up.free(p) } }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with f = MyFree[fr] { with a = MyAlloc[alloc] { let b = new[a] P { m: Noisy { n: 1 } }; destroy b; 1 } }
}
