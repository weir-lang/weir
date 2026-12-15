// `via` hands its `T` to a parameter of its own (`f: fn(T) -> Int`), which may write through it: the call of `via` writes through argument 1.
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut Pt, p: &Int }
fn via<T: forget>(x: T, f: Option<fn(T) -> Int>) -> T { forget f; x }
fn take(k: K) -> Int { (*k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    take(K { w: via<&mut Pt>(&mut o, None<fn(&mut Pt) -> Int>), p: p })
}
