// corpus.md §5.K.33 A-loan-pointer-at-other-struct-part ✅ R-loan-result-pointer-own-part's neighbour: `h` points at a part of `k`, another struct, and is used whole, itself and behind `g`'s pointer: the use reaches `k.n` through that loan alone (R-Loan clause 15)
//~ OUTCOME value 6
struct H: forget { m: &mut Int, n: Int }
struct G: forget { h: &mut H }
fn both(h: &mut H) -> Int { *h.m = 1; h.n = 5; *h.m }
fn bothg(g: &mut G) -> Int { both(&mut *g.h) }
fn main() -> Int {
    let i = 0;
    let j = 0;
    let k = H { m: &mut j, n: 7 };
    let h = H { m: &mut i, n: 3 };
    let g = G { h: &mut h };
    g.h.m = &mut k.n;
    let a = both(g.h);
    let b = bothg(&mut g);
    a +% b +% g.h.n -% k.n
}
