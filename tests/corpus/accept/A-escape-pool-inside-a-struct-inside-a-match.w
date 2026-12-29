// corpus.md §5.K.208 A-escape-pool-inside-a-struct-inside-a-match ✅ R-Escape: a value that holds a pool and its node goes into a struct, that into a generic one, and a match takes it apart and writes the node (value 0)
// Found by breaking the self-hosted check: with a mutant of `Prog::settle_owned` (decl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
struct P: forget copy { x: Int, q: &Int }
struct WA: destruct { a: Pool, r: Gen[home] P }
struct H: destruct { w: WA, k: Int }
struct G<T>: destruct { v: T, k: Int }
fn main[al: Alloc, pn: Panic]() -> Int { let y0 = 7; let a = pool[al](); let h1 = gen_new(a, P { x: 2, q: &y0 }); let w0 = WA { r: h1, a: a }; let v3 = H { w: w0, k: 1 }; let v4 = G<H[a]> { v: v3, k: 1 }; match v4 { G(q6, k) => { (*[pn] q6.w.r).x = 3; destroy q6;} }; 0}
