// corpus.md §5.W.2 A-alloc-enum-align-unfit-halts ✅ R-UnsafeScope: a block 16 bytes past a 64-aligned one is large enough for a struct holding an enum whose payload has a `Simd[8] f32`, but not 32-aligned as that enum now is, and the run halts (decisions 668, 3873)
// `W` is aligned to its most aligned payload field (decision 3873), so `Holds` is 32-aligned and 128 bytes; the block `Off16` hands out is 16 bytes into a 64-aligned root block, an address 16 past a multiple of 64 in both runtimes, which fits `Holds` laid out 8-aligned (before decision 3873) and does not fit it now.
//~ OUTCOME halt "an allocator returned a block that does not fit its request"
enum W: forget copy { V(u8, Simd[8] f32), N(u8) }
struct Holds: forget { t: u8, w: W }
handler Off16[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) {
        let m = up.alloc(unsafe { layout_new(256usize, 64usize) });
        unsafe { mem_from_ptr(ptr_offset(mem_into_ptr(m), 16usize), 128usize) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[al: Alloc]() -> Int {
    with h = Off16[al] {
        let b = new[h] Holds { t: 1u8, w: N(2u8) };
        destroy b;
        7
    }
}
