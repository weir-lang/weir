// corpus.md §5.K.208 R-store-through-a-handle-of-a-moved-struct ❌ R-Store, W-Move: `(*(*w).r).q = &y2` stores a borrow of a local behind a handle that the caller holds too
// Found by breaking the self-hosted check: without what `handle` (path.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Store @12
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
struct P: forget copy { x: Int, q: &Int }
struct WA: forget { r: Ref[home] P, a: Arena }
struct S1<T>: forget { v: T, n: Int }
fn id<T>(x: T) -> T { x }
fn f<r: region>[al: Alloc](o: S1<WA[r]>, c: Bool) -> Int { let bx = new[al] (0);
    let y2 = 5;
    let v3 = loop { if c { let u4 = o; let w = &u4.v; (*(*w).r).q = &y2; u4  } else { let u5 = id<S1<WA[r]>>(o); let q6w = u5.v; let x7 = S1<WA[r]> { v: q6w, n: 1 }; x7  } };}
fn main[al: Alloc]() -> Int {
    let z = 7; let a = arena[al](); let r = alloc_ref(a, P { x: 2, q: &z }); let w = WA { r: r, a: a };
    let wv = S1<WA[a]> { v: w, n: 1 };
    f[al](wv, true)
}
