// corpus.md §5.H.1 R-arena-leak-guard ❌ R-Forget (`FlagReset` is `destruct`)

// --- shared setup ---
struct FlagReset: destruct { flag: &mut Int } drop { *self.flag = 0 }
// --- case ---
//~ ERROR R-Forget @7
fn main[al: Alloc]() -> Unit { let busy = 1; let r = arena[al](); let g = leak_ref(r, FlagReset { flag: &mut busy }); () }
//| r.leak_ref(FlagReset { flag: &busy });
