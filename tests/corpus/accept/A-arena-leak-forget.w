// corpus.md §5.H.1 A-arena-leak-forget ✅ an explicitly forgettable type is skipped on purpose


//~ OUTCOME value ()
//~ TRACE
struct Stats: forget { hits: Int } drop { event("stats") }
fn main[al: Alloc]() -> Unit { let r = arena[al](); let s = leak_ref(r, Stats { hits: 0 }); () }
//| struct Stats: Forget { hits: Cell<u64> }
//| impl Drop for Stats { fn drop(&own self) { … } }
//| r.leak_ref(Stats::new());
