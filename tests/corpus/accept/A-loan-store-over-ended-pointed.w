// corpus.md §5.L.4 A-loan-store-over-ended-pointed ✅ R-Loan clause 28: `r.m = &mut r.n` written twice through `r = &mut h`: the second store replaces the first borrow, which its own take ended. So through a pointer to a field and a pointer in a struct
// Refused before decision 16537, though the store through `h` itself was not.
//~ OUTCOME value 34
struct H: forget { m: &mut Int, n: Int }
struct O: forget { i: H, k: Int }
struct G: forget { h: &mut H }

fn main() -> Int {
    let a = 0;
    let b = 0;
    let c = 0;
    let h = H { m: &mut a, n: 3 };
    let r = &mut h;
    r.m = &mut r.n;
    *r.m = 10;
    r.m = &mut r.n;
    *r.m = *r.m +% 1;
    let o = O { i: H { m: &mut b, n: 0 }, k: 0 };
    let q = &mut o.i;
    q.m = &mut q.n;
    q.m = &mut q.n;
    *q.m = 11;
    let j = H { m: &mut c, n: 0 };
    let g = G { h: &mut j };
    g.h.m = &mut g.h.n;
    g.h.m = &mut g.h.n;
    *g.h.m = 12;
    r.n +% q.n +% g.h.n
}
