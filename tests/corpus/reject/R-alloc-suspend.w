// corpus.md §5.A R-alloc-suspend ❌ R-AllocNoSuspend

//~ ERROR R-AllocNoSuspend @5
use std::alloc::{bump_alloc};
handler AsyncPool[io: Io](mut buf: &mut Bytes, mut used: usize) for Alloc { fallible alloc(l: Layout) { io.readable(); unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Unit { with io = LocalExecutor { let p_buf = bytes_new(4096); with p = AsyncPool[io](&mut p_buf, 0usize) { () } } }
//| handler AsyncPool for Alloc<r> {
//|     fallible fn alloc(&mut self, l: Layout) -> Step<RawPtr> { self.wait_for_space(); … }  // suspends
//| }
