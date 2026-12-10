// corpus.md §5.K.49 R-layout-pointee-stored ❌ W-Type: a pointee type holding a `Layout` stores it, while a borrow of one stores nothing
// (kills `src/check/mod.rs:749:12: delete ! in Checker<'p>::check_ty_wf_in`) `Ptr[_] Layout` points at stored `Layout` bytes, W-Type at the parameter (decision 653); `&Layout` borrows the request the caller holds and is accepted. The mutant reports the borrow and admits the pointer. Static only.
//~ ERROR W-Type @4
fn keep(p: Ptr[_] Layout) -> Int { 0 }
fn look(l: &Layout) -> usize { l.size }
fn main() -> Int { 0 }
