// A frozen `&Cfg` beside a plain `&mut`, in a function and in a tail clause; a `&Mutex`, an
// `&Atomic`, and a `Ref` and an `&` whose pointee reaches its own `Ref` (`x.q.back` is `x`),
// through which the callee writes it.
// Replaces tests/native.rs `ALIASES`.
struct Cfg: forget copy { k: Int, b: Int }
struct Q: destruct { back: Option<Ref[home] P> }
struct P: destruct { v: Int, q: Ref[home] Q }
effect Step { tail op step(out: &mut Int, cfg: &Cfg) -> Unit; }
handler H for Step { tail step(out: &mut Int, cfg: &Cfg) { *out = *out *% cfg.k +% cfg.b } }
fn scaled(out: &mut Int, cfg: &Cfg) -> Unit { *out = *out *% cfg.k +% cfg.b }
fn locked[l: Lock](m: &Mutex[Int]) -> Int { l.with_lock(m, |p: &mut Int| -> Int { *p }) }
fn counted(a: &Atomic[Int]) -> Int { atomic_load(a, SeqCst) }
fn through_mut<r: region>(s: Ref[r] P[r]) -> Int {
    let w = s.v;
    let q = s.q;
    match q.back { Some(p) => { p.v = 5 }, None => {} };
    (w *% 100) +% s.v
}
fn through_shared<r: region>(s: &P[r]) -> Int {
    let w = s.v;
    let q = s.q;
    match q.back { Some(p) => { p.v = 7 }, None => {} };
    (w *% 100) +% s.v
}
fn main[al: Alloc, l: Lock]() -> Int {
    let cfg = Cfg { k: 3, b: 1 };
    let n = 2;
    scaled(&mut n, &cfg);
    with h = H { h.step(&mut n, &cfg) };
    let m = mutex(n);
    let a = atomic(10);
    let ar = arena[al]();
    let q: Ref[ar] Q[ar] = alloc_ref(ar, Q { back: None<Ref[ar] P[ar]> });
    let x: Ref[ar] P[ar] = alloc_ref(ar, P { v: 2, q: q });
    q.back = Some<Ref[ar] P[ar]>(x);
    let one = through_mut(x);
    let two = through_shared(&*x);
    locked[l](&m) *% 1000000 +% counted(&a) *% 10000 +% one *% 1000 +% two
}

//> outcome: value 22305507
//> trace:
