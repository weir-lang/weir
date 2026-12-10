// corpus.md §5.M.5 A-region-free-cap-arg ✅ `s.free` passes an owner's `Free` capability like any other; the callee frees through it (value ())


//~ OUTCOME value ()
struct P: forget { x: Int }
fn rel[f: Free](b: Box[_] P) -> Unit { destroy b }
fn main[al: Alloc]() -> Unit { let s = arena[al](); with s { let b = new[s.alloc] P { x: 1 }; rel[s.free](b) } }
