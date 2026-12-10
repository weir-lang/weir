// corpus.md §5.W.21 A-float-values ✅ floats are `copy` scalars: struct fields, `Option<f64>` payloads, generic type arguments, a `const` and a borrow's referent
// `norm(&p)` reads two `f64` fields through `&P`; `pick` is generic and gets an `f32`; `HALF` is a `const` of type `f64`; `Some(x)` carries an `f64` matched out. `3 * 3 + 4 * 4 = 25`, `sqrt 25 = 5`, `+ 0.5 + 2.0 = 7.5`. Value 7.5 (systems.md §1.7, decision 3863).
//~ OUTCOME value 7.5
const HALF: f64 = fmul(0.25, 2.0);
struct P: forget { x: f64, y: f64 }
fn norm(p: &P) -> f64 { fsqrt(fadd(fmul(p.x, p.x), fmul(p.y, p.y))) }
fn pick<T: copy>(a: T, b: T, first: Bool) -> T { if first { a } else { b } }
fn main() -> f64 {
    let p = P { x: 3.0, y: 4.0 };
    let o = Some<f64>(norm(&p));
    let n = match o { Some(x) => x, None => 0.0 };
    let w = from<f32, f64>(pick<f32>(2.0f32, 1.0f32, true));
    fadd(fadd(n, HALF), w)
}
//| fn norm(p: &P) -> f64 { (p.x * p.x + p.y * p.y).sqrt() }
