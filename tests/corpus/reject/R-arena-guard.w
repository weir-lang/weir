// corpus.md §5.H.1 R-arena-guard ❌ R-RegionRef(arena)

// --- shared setup ---
struct FlagReset: destruct { flag: &mut Int } drop { *self.flag = 0 }
// --- case ---
// `FlagReset`'s drop row is empty, but `needs_drop` is true. Effect-free ≠ destructible: the drop row is empty, but `needs_drop` is true.
//~ ERROR R-RegionRef @8
fn main[al: Alloc]() -> Unit { let busy = 1; let r = arena[al](); let g = alloc_ref(r, FlagReset { flag: &mut busy }); () }
//| struct FlagReset<'a> { flag: &'a Cell<bool> }
//| impl Drop for FlagReset { fn drop(&own self) { self.flag.set(false) } }
//| let r = arena();  r.alloc_ref(FlagReset { flag: &busy });
