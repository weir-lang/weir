// corpus.md §5.S.6 A-rc-holder-other-field-replaced ✅ value 1: `s = &*x.h` lends `x` at path `h`, so replacing the field `x.g` beside it ends nothing (decision 7820)
//~ OUTCOME value 1
struct S: destruct { h: Rc[heap] Int, g: Rc[heap] Int }
fn main[al: Alloc]() -> Int {
    let x = S { h: rc[al](1), g: rc[al](2) };
    let s = &*x.h;
    let o = replace(&mut x.g, rc[al](7));
    destroy[al] o;
    let v = *s;
    destroy[al] x;
    v
}
