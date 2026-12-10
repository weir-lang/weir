// corpus.md §5.K.14 A-drop-glue-destruct-field ✅ A drop body need not destroy a `destruct` field

// field glue runs after the body, so only linear fields are owed there. (kills `src/check/edges.rs:20:26: replace == with != in Checker<'p>::owes`)
//~ TRACE outer, inner
struct Inner: destruct {} drop { event("inner") }
struct Outer: destruct { i: Inner } drop { event("outer") }
fn main() -> Unit { let o = Outer { i: Inner {} }; destroy o }
//| struct Inner: destruct {} drop { event("inner") }
//| struct Outer: destruct { i: Inner } drop { event("outer") }
//| fn main() -> Unit { let o = Outer { i: Inner {} }; destroy o }
