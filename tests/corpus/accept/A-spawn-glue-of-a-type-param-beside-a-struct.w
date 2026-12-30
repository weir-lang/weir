// corpus.md §5.K.208 A-spawn-glue-of-a-type-param-beside-a-struct ✅ the same where the borrow is a field of a struct handed beside the value (value 1)
// Found by breaking the self-hosted check: without what `Walk::meets` (beside.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 1
struct K: forget copy { v: Int }
struct Q: forget { n: Int }
struct H: forget { q: &Q }
struct D: destruct { y: Ref[home] K } drop { let y = self.y; y.v = 99; }
fn end<T: destruct>(h: T, m: H) -> Int { destroy h; m.q.n }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); let q = Q { n: 1 }; end<D[a]>(D { y: y }, H { q: &q }) }
