// corpus.md §5.W.5 R-footprint-payload-retired ❌ R-Loan: a call writing the enum field ends the payload borrow
// `reset` assigns `h.opt`, an enum, so it changes a shape behind `h`: `p` is dead after it; run unchecked, the payload is gone.
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
struct P: forget copy { x: Int }
struct H: forget copy { count: u32, opt: Option<P> }
fn reset(h: &mut H) -> Unit { h.opt = None<P>; }
fn main() -> Int {
    let h = H { count: 0u32, opt: Some<P>(P { x: 6 }) };
    match &h.opt {
        Some(p) => { reset(&mut h); p.x },
        None => 0
    }
}
