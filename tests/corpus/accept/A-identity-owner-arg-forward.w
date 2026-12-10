// corpus.md §5.D.1 A-identity-owner-arg-forward ✅ a function forwarding its branded owner parameter and the handles typed in its brand to a callee written the same way: `&Pool[r; N]`, `&Pool[_; N]`, `&Arena[s]` with a `Box[s]`
// Decision 13016 (the review's L1): a body binds an owner parameter whose type writes a region parameter or `_` to that region, which the call paired with the owner passed (R-Home clause 6), so `o` and `g` name one region in `twice` as in its caller. Value 6.
//~ OUTCOME value 6
struct N: forget copy { v: Int }
struct P: forget { x: Int }
fn val<r: region>[pn: Panic](o: &Pool[r; N], g: Gen[r] N) -> Int { gen_get[pn](g).v }
fn twice<r: region>[pn: Panic](o: &Pool[r; N], g: Gen[r] N, h: Gen[r] N) -> Int { val[pn](o, g) +% val[pn](o, h) }
fn amb[pn: Panic](o: &Pool[_; N], g: Gen[_] N) -> Int { gen_get[pn](g).v }
fn amb_fwd[pn: Panic](o: &Pool[_; N], g: Gen[_] N) -> Int { amb[pn](o, g) }
fn read_box<r: region>(o: &Arena[r], b: Box[r] P) -> Int { let n = b.x; forget b; n }
fn read_fwd<s: region>(o: &Arena[s], b: Box[s] P) -> Int { read_box(o, b) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let h = gen_new(p, N { v: 2 });
    let n = twice[pn](&p, g, h) +% amb_fwd[pn](&p, g);
    destroy p;
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 2 } };
    let m = read_fwd(&a, b);
    destroy a;
    n +% m
}
