// corpus.md §5.W.2 R-raw-alloc-cap-backing-moved ❌ R-Escape: `alloc_raw[o]` after the buffer `o`'s field borrows has been moved: the allocation runs `o`'s clause, which reads the moved-out buffer
// The repro of decision 661 (found by `just mutate 30`, mutant 24812 of A-alloc-blocks-adjacent-below). A capability argument's instance must still be owned with what it depends on, as at a call or `new[o]` (R-Escape, `recheck_caps`). The buffer is a field of `Store`, which is not `copy`: a byte array alone would be copied, not moved (decision 4865). Object-liveness monitor.
//~ ERROR R-Escape @17
//~ UNCHECKED violation object-liveness
handler Down(mut buf: &mut Array[64] u8, mut top: usize) for Alloc {
    tail alloc(l: Layout) {
        self.top = self.top -% l.size;
        unsafe { mem_from_ptr(ptr_offset(bytes_storage(&mut *self.buf), self.top), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let b = Store { b: array_repeat(0u8, 64) };
    with o = Down(&mut b.b, 16usize) {
        let m = b;
        let y = alloc_raw<u8>[o](8usize);
        1
    }
}
struct Store: forget { b: Array[64] u8 }
