// corpus.md §5.D R-region-mismatch ❌ R-Home, R-UnusedCap

//~ ERROR R-Home @11
//~ ERROR R-UnusedCap @6
struct V: forget { x: Int }
fn set_v[a: Alloc](v: &mut Box[_] V, x: Int) -> Unit { v.x = x }
fn main[al: Alloc]() -> Unit {
    let a = arena[al]();
    let v = with a { new[a.alloc] V { x: 0 } };
    let b = arena[al]();
    with b { set_v[b.alloc](&mut v, 1) };
    destroy v
}
//| let a = arena();  let v: Vec<i32> in a = with a { Vec::new() };
//| let b = arena();  with b { v.push(1) };
