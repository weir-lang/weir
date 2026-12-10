// corpus.md §5.W.5 R-footprint-closure-alias-shape ❌ R-Loan: a closure aliasing a captured `&mut` parameter may change a shape
// Found by mutation: `reset`'s closure writes `h.opt` through a copy of `h`; the footprint is everything, so `p` dies at `reset(&mut h)`.
//~ ERROR R-Loan @27
//~ UNCHECKED violation shape
struct P: forget copy {
    x: Int,
}

struct H: forget copy {
    count: u32,
    opt: Option<P>,
}

fn reset(h: &mut H) -> Unit {
    let mzf2 = || -> Unit {
        let mza3 = h;
        mza3.opt = None<P>();
    };
    mzf2();
}

fn main() -> Int {
    let h = H { count: 0u32, opt: Some<P>(P { x: 6 }) };
    match &h.opt {
        Some(p) => {
            reset(&mut h);
            p.x
        },
        None => 0,
    }
}
