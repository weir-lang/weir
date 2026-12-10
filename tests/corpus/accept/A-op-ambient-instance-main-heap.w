// corpus.md §5.K.48 A-op-ambient-instance-main-heap ✅ R-Home: an instance whose `_` nothing fixes, installed in `main`, has `main`'s ambient region `heap`: its op takes a `Box[heap]` for `Box[_]` (value 3)
// (kills `src/check/handlers.rs:805:19: delete ! in Checker<'p>::check_with`) a non-allocator instance whose `_` nothing fixes takes the installer's ambient region, `heap` in `main`, so `t.take` accepts the `Box[heap] R`.
//~ OUTCOME value 3
struct R: forget { n: Int }
effect Take { tail op take(b: Box[_] R) -> Int; }
handler T for Take { tail take(b: Box[_] R) { let n = b.n; forget b; n } }
fn main[al: Alloc]() -> Int { with t = T { let b = new[al] R { n: 3 }; t.take(b) } }
