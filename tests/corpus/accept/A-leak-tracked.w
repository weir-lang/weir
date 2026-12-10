// corpus.md §5.K.2 A-leak-tracked ✅ R-Forget

// `leak_ref` skips the destructor, so releasing the tracked region does not run it.
//~ OUTCOME value ()
//~ TRACE released
struct Noisy: forget { n: Int } drop { event("noisy") }
fn main[al: Alloc]() -> Unit { let r = tracked_arena[al](); let a = leak_ref(r, Noisy { n: 1 }); destroy r; event("released") }
//| let r = tracked_arena(); let a = leak_ref(r, Noisy { n: 1 }); destroy r; event("released")
