// corpus.md §5.D.1 A-sig-origin-field-storage ✅ value 17: R-sig-origin-field-storage's neighbours: the result read before the write, and one of a field that is a borrow, `-> &{v.r} Int` of storage holding no `Int`, which borrows only what that field does (decision 16734)
//~ OUTCOME value 17
struct P: forget { x: Int, y: Int }
struct Pair: forget { r: &Int, s: &Int }
fn pickx(p: &P) -> &{p.x} Int { &p.x }
fn first(v: &Pair) -> &{v.r} Int { v.r }
fn go(p: &mut P) -> Int { let r = pickx(&*p); let n = *r; p.x = 5; n +% p.x }
fn turn(v: &mut Pair) -> Int { let r = first(&*v); v.r = v.s; *r }
fn main() -> Int {
    let w = P { x: 1, y: 2 };
    let a = 4;
    let b = 7;
    let v = Pair { r: &a, s: &b };
    let n = go(&mut w) +% turn(&mut v);
    let r = { let u = Pair { r: &b, s: &a }; first(&u) };
    n +% *r
}
