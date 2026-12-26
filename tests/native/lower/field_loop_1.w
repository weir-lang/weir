// Field and variant loops natively (systems.md §12.8):
// Replaces tests/native.rs `field_loop_differential`.
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
enum Shape: forget copy { Dot, Pair(Int, Bool), Tri(Int, Int, Int) }
struct S: forget copy { a: Int, b: Bool, c: Int }
fn names<T: reflect>[o: Out](x: &T) -> Unit {
    o.put(type_name<T>());
    comptime for v in variants<T>() {
        match &*x {
            [v](p) => {
                o.put(v.name);
                comptime for f in v.fields() {
                    if f.index == 1usize { continue } else { () };
                    o.put(f.name);
                    o.put(type_name<f>());
                    if f.index == 2usize { break } else { () };
                };
            },
            _ => o.put("not"),
        }
    }
}
fn main() -> Unit {
    let a = Tri(1, 2, 3);
    let b = Pair(4, true);
    let s = S { a: 1, b: false, c: 2 };
    with o = Print {
        names<Shape>[o](&a);
        names<Shape>[o](&b);
        names<S>[o](&s);
        let d = Dot(); names<Shape>[o](&d)
    }
}

//> outcome: value ()
//> trace: Shape, not, not, Tri, 0, Int, 2, Int, Shape, not, Pair, 0, Int, not, S, S, a, Int, c, Int, Shape, Dot, not, not
