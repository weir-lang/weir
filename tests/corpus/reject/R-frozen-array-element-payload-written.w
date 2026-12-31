// corpus.md §5.S.2 R-frozen-array-element-payload-written ❌ R-Loan: a `match` binds the payload of an array element's field `opt`, a call writes that field, the payload is read
// The neighbour of A-frozen-array-element-payload-beside-written-field (decision 17164).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct P: forget copy { x: Int }
struct H: forget copy { count: u32, opt: Option<P> }
fn bump(h: &mut H) -> Unit { h.opt = Some<P>(P { x: 7 }); }
fn main() -> Int {
    let h = [H { count: 0u32, opt: Some<P>(P { x: 6 }) }];
    let e = array_mut(&mut h, 0usize);
    match &(*e).opt {
        Some(p) => { bump(&mut *e); p.x },
        None => 0,
    }
}
