// corpus.md §5.K.151 R-bytes-storage-pool-node ❌ W-Type, R-Store: `bytes_storage(&mut *[pn] self.g)` borrows into a pool node, which is region storage the handle names, not a field of `self` the instance holds for its life
// `storage_field` stops at a pool dereference, as `self_root_field` does (A-sharedstate-pool-node-write): `gen_free` may end the node while the arena keeps a chunk on it, so R-Store rejects the operand beside W-Type's borrow into a `Gen` node (decision 1540). (kills `src/check/handlers.rs` `replace match guard !caps.is_empty() with false` in `self_field_base`, which took the node for field `g`)
//~ ERROR W-Type @21
//~ ERROR R-Store @21
use std::alloc::{bump_alloc};
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, array_repeat(0u8, 4096));
    let s = with a = PoolBuf[pn](g, 0usize) {
        let ar = arena[a]();
        let r = alloc_ref(ar, 5);
        let s = *r;
        destroy ar;
        s
    };
    destroy q;
    s
}
handler PoolBuf[pn: Panic](g: Gen[_] Array[4096] u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *[pn] self.g), &mut self.used, &l), l.size) }
    }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
