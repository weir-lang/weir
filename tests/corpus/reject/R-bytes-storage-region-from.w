// corpus.md §5.K.48 R-bytes-storage-region-from ❌ R-UnsafeScope: `bytes_storage` in a clause of an allocator with `region up`, whose storage its capability gives
// (kills `src/check/handlers.rs:2612:44: replace && with || in Checker<'p>::check_clause`) an allocator with `region up` has the storage its capability gives, none of its own. Static only.
//~ ERROR R-UnsafeScope @5
handler Up[up: Alloc](mut buf: &mut Slice u8) for Alloc region up {
    fallible alloc(l: Layout) { let p = unsafe { bytes_storage(&mut *self.buf) }; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main() -> Int { 0 }
