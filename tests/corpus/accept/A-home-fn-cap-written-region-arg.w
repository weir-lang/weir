// corpus.md §5.K.6 A-home-fn-cap-written-region-arg ✅ R-home-op-fn-cap-unwritten-region's neighbour: a callback whose type writes its capability region `heap` is passed for a parameter whose capability region is the callee's `_`, beside a `Box[heap]` argument
// Decision 3180 (mutation pass): a written capability region pairs with the callee's region as written, so `user`'s `_` is `heap` for both arguments; only the caller's `_` stands for its ambient region. Value 1.
//~ OUTCOME value 1
struct P: forget { x: Int }
fn user[fr: Free](f: fn[x: Alloc]() -> Int, b: Box[_] P) -> Int { destroy[fr] b; 1 }
fn g[h: Alloc[heap], fr: Free[heap]](f: fn[x: Alloc[heap]]() -> Int) -> Int { let b = new[h] P { x: 1 }; user[fr](f, b) }
fn main[al: Alloc, fr: Free]() -> Int { g[al, fr](fn[x: Alloc] || -> Int { 1 }) }
