// Floats where layout and calling conventions place them: user enum payloads beside narrower
// fields, a `Mutex` payload through closures, raw pointer reads and writes, a handler's state and
// op, a frame across a suspension, a closure's parameter and result.
// Replaces tests/native/floats.rs `float_places_differential`.
enum Shape: forget copy { Dot, Circle(f32, f64), Pair(u8, f32) }
effect Scale { tail op scale(x: f64) -> f64; }
handler By(k: f64) for Scale { tail scale(x: f64) { fmul(x, self.k) } }
fn area(s: Shape) -> f64 {
    match s { Dot => 0.0, Circle(r, pi) => fmul(pi, from<f32, f64>(fmul(r, r))), Pair(n, w) => fmul(from<u8, f64>(n), from<f32, f64>(w)) }
}
fn susp[io: Io](x: f64, y: f32) -> f64 { let z = fadd(x, 1.0); io.readable(); fadd(z, from<f32, f64>(y)) }
fn main[al: Alloc, fr: Free, l: Lock]() -> f64 {
    let a = arc[al](mutex(1.5));
    l.with_lock(&*a, |p: &mut f64| -> Unit { *p = fmul(*p, 2.0) });
    let m = l.with_lock(&*a, |p: &mut f64| -> f64 { *p });
    destroy a;
    let raw = alloc_raw<f32>[al](2usize);
    let r = unsafe { ptr_write(raw, 0.25f32); ptr_write(ptr_offset(raw, 1usize), 0.5f32); fadd(ptr_read(raw), ptr_read(ptr_offset(raw, 1usize))) };
    unsafe { free_raw[fr](raw, 2usize) };
    let s = if coin() { Circle(2.0f32, 3.141592653589793) } else { Pair(3u8, 0.1f32) };
    let sc = with b = By(0.5) { b.scale(area(s)) };
    let q = with io = LocalExecutor { susp[io](0.125, 2.5f32) };
    let f = |x: f64| -> f64 { fmul(x, 3.0) };
    fadd(fadd(fadd(m, from<f32, f64>(r)), sc), fadd(q, f(0.1)))
}

//> outcome: value 7.825000002235174
//> trace:
