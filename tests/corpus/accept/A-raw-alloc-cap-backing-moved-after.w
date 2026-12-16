// corpus.md §5.W.2 A-raw-alloc-cap-backing-moved-after ✅ R-Escape: as R-raw-alloc-cap-backing-moved with the buffer moved once `o`'s `with` has ended: the allocation ran while `o` still borrowed it (value 64)
// Decision 661. The buffer is a field of `Store`, which is not `copy`, so `let m = b` moves it (decision 4865).
//~ OUTCOME value 64
handler Down(mut buf: &mut Slice u8, mut top: usize) for Alloc {
    tail alloc(l: Layout) {
        self.top = self.top -% l.size;
        unsafe { mem_from_ptr(ptr_offset(bytes_storage(&mut *self.buf), self.top), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main() -> Int {
    let b = Store { b: array_repeat(0u8, 64) };
    let n = with o = Down(array_view_mut(&mut b.b), 16usize) {
        let y = alloc_raw<u8>[o](8usize);
        64
    };
    let m = b;
    n
}
struct Store: forget { b: Array[64] u8 }
