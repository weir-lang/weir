// corpus.md §5.K.208 A-spawn-lock-behind-the-type-of-an-outer-handler ✅ R-Spawn clause 13: `go` writes under its lock what the `Rc` it is handed holds, and `Hg` reaches that only by what a perform hands it
//~ OUTCOME value 9
struct S: destruct { w: &mut Int, n: Int }
effect Do<Self_> { tail op go(__self: &Self_) -> Unit row {Lock}; }
handler Do__Rc<__s0: region>[Lock: Lock] for Do<Rc[__s0] Mutex[&mut S]> { tail go(__self: &Rc[__s0] Mutex[&mut S]) { Lock.with_lock(&**__self, |t: &mut &mut S| -> Unit { *(**t).w = 9; }) } }
canon Do<Rc[_] Mutex[&mut S]> = Do__Rc;
effect Og<T> { tail op hg(v: &T) -> Unit; }
handler Hg<T: canon(Do)>[Lock: Lock] for Og<T> { tail hg(v: &T) { with __h1 = canon Do<T>[Lock] { __h1.go(v) } } }
fn f<T>[Og: Og<T>](x: &mut T) -> Unit { Og.hg(&*x) }
fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let x = 1;
    let s = S { w: &mut x, n: 0 };
    let m = mutex<&mut S>(&mut s);
    let v = rc[Alloc](m);
    with __h1 = Hg<Rc[_] Mutex[&mut S]>[Lock] { f<Rc[_] Mutex[&mut S]>[__h1](&mut v) };
    destroy v;
    x
}
