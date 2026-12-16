// corpus.md §5.K.48 R-bytes-storage-plain-handler ❌ R-UnsafeScope: `bytes_storage` in a clause of a handler that is no allocator: it has no region of its own to make storage of
// (kills `src/check/handlers.rs:2612:44: replace && with || in Checker<'p>::check_clause`) only a clause of an allocator without `region` has storage of its own (`own_storage`). Static only.
//~ ERROR R-UnsafeScope @5
effect E { tail op f(b: &mut Slice u8) -> Unit; }
handler H for E { tail f(b: &mut Slice u8) { let p = unsafe { bytes_storage(b) }; () } }
fn main() -> Int { let b: Array[4] u8 = array_repeat(0u8, 4); with h = H { h.f(array_view_mut(&mut b)) }; 0 }
