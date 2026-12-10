// corpus.md §5.W.5 A-footprint-payload-kept ✅ R-Footprint: a call writing another field keeps a payload borrow
// `bump` writes `h.count` only, an integer, so it changes no shape behind `h`, and `p`, a borrow into `h.opt`'s payload, survives it.
//~ OUTCOME value 6
struct P: forget copy { x: Int }
struct H: forget copy { count: u32, opt: Option<P> }
fn bump(h: &mut H) -> Unit { h.count = h.count +% 1u32; }
fn main() -> Int {
    let h = H { count: 0u32, opt: Some<P>(P { x: 6 }) };
    match &h.opt {
        Some(p) => { bump(&mut h); p.x },
        None => 0
    }
}
