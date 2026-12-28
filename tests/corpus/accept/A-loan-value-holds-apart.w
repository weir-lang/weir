// corpus.md §5.L.4 A-loan-value-holds-apart ✅ R-Loan clause 32: R-loan-value-holds-both's neighbours: a borrow through another `&mut`, a sibling field's too, beside `&mut w`; two borrows used here, never in one value; the borrow taken once the value is spent; and a struct made to point into itself through its own `&mut`
//~ OUTCOME value 30
struct H: forget { a: &mut Int, b: &mut Int }
struct K: forget { z: &mut &mut Int, w: &Int }
fn take(k: K) -> Int { **k.z = 5; *k.w }
fn field(h: H) -> Int { take(K { z: &mut h.a, w: &*h.b }) }
fn here(w: &mut Int) -> Int { let z = &mut w; let p = &*w; let v = *p; **z = 6; v }
fn after(w: &mut Int, c: &Int) -> Int { let v = take(K { z: &mut w, w: c }); let p = &*w; v +% *p }
struct L: forget { m: &mut Int, n: Int }
struct G: forget { l: &mut L }
fn id(g: &mut G) -> &mut G { g }
fn main() -> Int {
    let o = 1; let q = 7; let c = 3; let v = &mut o; let u = &mut q;
    let a = take(K { z: &mut v, w: &*u });
    let e = after(&mut o, &c) +% here(&mut o);
    let i = 0; let l = L { m: &mut i, n: 3 }; let g = G { l: &mut l };
    let r = id(&mut g); let t = r.l; t.m = &mut t.n;
    a +% field(H { a: &mut o, b: &mut q }) +% e +% *t.m
}
