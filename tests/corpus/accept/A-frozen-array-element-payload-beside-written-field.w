// corpus.md §5.S.2 A-frozen-array-element-payload-beside-written-field ✅ value 6: a `match` binds the payload of an array element's field `opt`, a call writes the element's field `count`, the payload is read
// The same through a binder, which no monitor of an array's elements had noted as a borrow (decision 17164). A-footprint-payload-kept is the call without the array.
//~ OUTCOME value 6
struct P: forget copy { x: Int }
struct H: forget copy { count: u32, opt: Option<P> }
fn bump(h: &mut H) -> Unit { h.count = 1u32; }
fn main() -> Int {
    let h = [H { count: 0u32, opt: Some<P>(P { x: 6 }) }];
    let e = array_mut(&mut h, 0usize);
    match &(*e).opt {
        Some(p) => { bump(&mut *e); p.x },
        None => 0,
    }
}
