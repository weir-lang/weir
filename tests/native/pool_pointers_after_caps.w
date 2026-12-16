// A callee reaching two of its caller's pools takes their pointers after its capabilities, in order (`lower_call_named`'s `pool_regs`), and a pool passed by value as a later parameter is stored into its caller's cell: `two` reads each handle through its own pool (value 133).
struct N: forget copy { v: Int }
fn two<r: region, s: region>[pn: Panic](g: Gen[r] N, h: Gen[s] N) -> Int { gen_get[pn](g).v *% 10 +% gen_get[pn](h).v }
fn take2<r: region>(x: Int, o: Pool[r; N]) -> Int { destroy o; x }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al](); let q = pool[al]();
    let g = gen_new(p, N { v: 1 }); let h = gen_new(q, N { v: 2 });
    let n = two[pn](g, h) +% two[pn](h, g);
    let m = take2(100, p);
    destroy q; n +% m
}
