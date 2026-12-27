// corpus.md §5.D.1 A-escape-stored-beside-mut ✅ value 14: a store of what a local holds beside its `&mut`, whole or through a call, ties it to nothing, so it moves on: `d.a = d.b`, `d.a = id(d.b)` (R-Escape clause 4; decision 16739)
//~ OUTCOME value 14
struct D: forget { a: &Int, b: &Int, w: &mut Int }
fn id(x: &Int) -> &Int { x }
fn done(d: D) -> Int { *d.w = 9; *d.a +% *d.b }
fn main() -> Int {
    let x = 1;
    let y = 2;
    let z = 3;
    let d = D { a: &x, b: &y, w: &mut z };
    d.a = d.b;
    let e = D { a: &x, b: &y, w: &mut z };
    e.a = id(e.b);
    let n = done(e);
    n +% z +% x
}
