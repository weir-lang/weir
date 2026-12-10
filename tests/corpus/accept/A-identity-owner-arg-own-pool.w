// corpus.md §5.D.1 A-identity-owner-arg-own-pool ✅ R-identity-owner-arg-other-pool's neighbours: the handle lies in the pool passed, borrowed, with the brand a region parameter (`&Pool[r; N]`) or `_` (`&Pool[_; N]`), and a callee whose brand alone names `r`
// Decision 12886's fix pairs each written brand with the owner passed, which every argument here agrees with (value 3).
//~ OUTCOME value 3
struct N: forget copy { v: Int }
fn val<r: region>[pn: Panic](o: &Pool[r; N], g: Gen[r] N) -> Int { gen_get[pn](g).v }
fn amb[pn: Panic](o: &Pool[_; N], g: Gen[_] N) -> Int { gen_get[pn](g).v }
fn take<r: region>(o: Pool[r; N]) -> Int { destroy o; 1 }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let n = val[pn](&p, g) +% amb[pn](&p, g);
    n +% take(p)
}
