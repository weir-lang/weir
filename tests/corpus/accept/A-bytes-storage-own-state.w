// corpus.md §5.K.148 A-bytes-storage-own-state ✅ R-Loan: an allocator over a buffer of its own state (a fixed-buffer allocator) makes `&mut self.buf` storage in every `alloc` and reads the field elsewhere; nothing writes it
// Decision 1280: the state lives as long as the instance, so its bytes may be the own region's storage; only a write would replace them (R-bytes-storage-state-replaced). Two allocations, one chunk.
//~ OUTCOME value 11
use std::alloc::{bump_alloc};
fn main() -> Int {
    with al = Fixed(array_repeat(0u8, 65536), 0usize) {
        let a = arena[al]();
        let r = alloc_ref(a, 5);
        let q = alloc_ref(a, 6);
        let s = *r +% *q;
        destroy a;
        s
    }
}
handler Fixed(mut buf: Array[65536] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let n = bytes_len(array_view(&self.buf));
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut self.buf), &mut self.used, &l), l.size) }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
