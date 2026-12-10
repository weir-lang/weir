// corpus.md §5.K.3 R-arena-queue ❌ R-RegionRef

// a queue owns continuations (needs_drop), so an arena cannot hold it.
//~ ERROR R-RegionRef @5
fn main[al: Alloc]() -> Unit { let a = arena[al](); let r = alloc_ref(a, queue()); () }
//| let a = arena(); let r = alloc_ref(a, queue())
