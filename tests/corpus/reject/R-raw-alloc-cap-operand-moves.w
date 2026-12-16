// corpus.md §5.W.2 R-raw-alloc-cap-operand-moves ❌ R-Escape: as R-raw-alloc-cap-backing-moved with the move inside `alloc_raw`'s count operand, which runs before the allocation enters `o`
// Decision 661: the capability is checked again once the operand is evaluated (R-Owner clause 2). The buffer is a field of `Store`, which is not `copy` (decision 4865). Object-liveness monitor.
//~ ERROR R-Escape @16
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
        let y = alloc_raw<u8>[o]({ let m = b; 8usize });
        1
    }
}
struct Store: forget { b: Array[64] u8 }
