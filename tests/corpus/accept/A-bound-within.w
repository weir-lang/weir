// corpus.md §5.J A-bound-within ✅ `within realtime { … }` around a call of an unlimited helper that only computes, in a `main` holding the root `Alloc`, which it supplies outside the block
// `within B { … }` is checked as a call of a local function within `B` (R-Residual): the block's residual is empty and it uses no capability, so the root `Alloc` in scope is not handed to it; `main` supplies it to `spare` after the block (R-UnusedCap).
//~ OUTCOME value 3
fn inc(n: Int) -> Int { n +% 1 }
pub fn spare[reserve a: Alloc]() -> Int { 0 }
fn main[a: Alloc]() -> Int { let n = within realtime { inc(2) }; n +% spare[a]() }
