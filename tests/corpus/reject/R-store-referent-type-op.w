// corpus.md §5.K.184 R-store-referent-type-op ❌ R-Escape: R-Store clause 4, the boundary of A-store-referent-type-apart, the store made by a clause whose op declares the parameter `keep`
// A perform crosses such an argument (R-HandOut clause 4) and lands it as a call does.
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
struct P: forget { src: &Bool, n: Int }
effect Put { tail op put(p: &mut P, t: keep &Tok) -> Unit; }
handler H for Put { tail put(p: &mut P, t: &Tok) { (*p).src = &(*t).b; } }
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    with c = H {
        { let t = Tok { b: false, x: 4 }; c.put(&mut p, &t) };
        if *p.src { 1 } else { 0 }
    }
}
