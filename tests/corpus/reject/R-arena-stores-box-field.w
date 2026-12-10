// corpus.md §5.O.3 R-arena-stores-box-field ❌ R-RegionRef

// As R-arena-stores-box with the box inside a `forget` struct, `alloc_ref(a, H { b: new[a.alloc] P { x: 1 } })`. Region-liveness monitor. The box is inside a `forget` struct: `must_destroy` looks through fields.
//~ ERROR R-RegionRef @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct H: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a { alloc_ref(a, H { b: new[a.alloc] P { x: 1 } }) };
    r.b.x
}
