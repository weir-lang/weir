// corpus.md §5.K.53 R-raw-mem-operand-types ❌ W-Type: `bytes_storage` of a `&mut Int`, `mem_from_ptr` of a `Ptr[heap] Int` and `mem_into_ptr` of an `Int` are W-Type
// Each built-in names the operand type it takes and the one found; only an operand already of type error is not reported again. (kills `src/check/raw.rs:192:38: replace != with == in Checker<'p>::check_raw`, `287:51: replace != with == in Checker<'p>::check_raw` and `366:27: replace != with == in Checker<'p>::mem_addr`: each would report only an operand of type error)
//~ ERROR W-Type @9
//~ ERROR W-Type @15
//~ ERROR W-Type @16
use std::alloc::{bump_alloc};
handler Own(mut n: Int, mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        let s = unsafe { bytes_storage(&mut self.n) };
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
fn f(p: Ptr[heap] Int) -> Mem[heap] { unsafe { mem_from_ptr(p, 8usize) } }
fn g() -> Int { let p = unsafe { mem_into_ptr(5) }; 0 }
fn main() -> Int { 0 }
