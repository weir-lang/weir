// corpus.md §5.K.33 A-loan-result-pointer-other-part ✅ R-loan-result-pointer-own-part's neighbour: the loans a pointer out of a call's result is read through stay when it is used: `r.h`'s own, and one of storage beside `h`; and the loan of `h.n` that `h` holds is written through while `h` is not used whole
//~ OUTCOME value 8
struct H: forget { m: &mut Int, n: Int }
struct G: forget { h: &mut H }
fn id(g: &mut G) -> &mut G { g }
fn both(h: &mut H) -> Int { *h.m = 1; h.n = 5; *h.m }
fn set(m: &mut Int) -> Unit { *m = 3 }
fn main() -> Int {
    let i = 0;
    let j = 7;
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    let r = id(&mut g);
    r.h.m = &mut j;
    let a = both(r.h);
    let b = both(&mut *r.h);
    r.h.m = &mut r.h.n;
    *r.h.m = 11;
    set(&mut *r.h.m);
    let q = &mut *r.h.m;
    *q = *q +% 1;
    let c = r.h.n;
    let k = 0;
    r.h.m = &mut k;
    a +% b +% c +% r.h.n -% 2
}
