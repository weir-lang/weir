// corpus.md §5.K.208 A-shape-lent-on-from-a-payload-to-a-closure ✅ R-ShapeStable: what an `&mut` in a payload leads to goes to a callback in a struct, which points past the enum and not into it
//~ OUTCOME value 7
struct In: forget copy { u: Int, v: Int }
struct S: forget { p: &Int, w: &mut In }
enum O: forget { V(&Int, &mut In), Z }
fn mks(p: &Int, w: &mut In) -> S { S { p: p, w: w } }
fn runs(f: fn(S) -> Int, s: S) -> Int { f(s) }
fn go(x1: &mut S, x2: O) -> Int { match &mut x2 { V(p1, w2) => runs(|q: S| -> Int { q.w.u = 4; *q.p }, mks(x1.p, &mut **w2)), Z => 0 } }
fn main() -> Int {
    let a = In { u: 1, v: 2 };
    let c = In { u: 1, v: 2 };
    let n = 3;
    let s = S { p: &n, w: &mut a };
    let k = go(&mut s, V(&n, &mut c));
    k +% c.u
}
