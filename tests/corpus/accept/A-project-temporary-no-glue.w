// corpus.md §5.L.16 A-project-temporary-no-glue ✅ W-ExplicitDrop

// A destruct temporary with no drop body and no field needing destruction loses nothing when the rest of it dies (value 3).
//~ OUTCOME value 3
struct Q: destruct { v: Int, w: Int }
fn make() -> Q { Q { v: 3, w: 4 } }
fn main() -> Int { make().v }
//| make().v   // Q: destruct { v: Int, w: Int }, no drop
