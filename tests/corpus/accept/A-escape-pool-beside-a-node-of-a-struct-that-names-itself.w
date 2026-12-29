// corpus.md §5.K.208 A-escape-pool-beside-a-node-of-a-struct-that-names-itself ✅ R-Escape: a value that holds a pool and its own `Gen` goes through a generic identity into a box, beside an empty option of another instance, and the node is read (value 0)
// Found by breaking the self-hosted check: with a mutant of `is_apart` (nodes.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
struct N: forget copy { x: Int }
struct WP: destruct { r: Gen[home] N, p: Pool }
struct Self1<T>: destruct {}
struct Mix<T>: destruct { v: T, w: Option<Box[heap] Self1<T>> }
fn id<T>(x: T) -> T { x }
fn main[al: Alloc, pn: Panic]() -> Int { let p1 = pool[al](); let g1 = gen_new(p1, N { x: 1 }); let w1 = WP { r: g1, p: p1 }; let l = Mix<WP[p1]> { v: w1, w: None<Box[heap] Self1<WP[p1]>> }; let m = new[al] (id<Mix<WP[p1]>>(l)); let n = (*[pn] (*m).v.r).x; destroy m; 0}
