// corpus.md §5.K.155 A-store-unseen-one-borrow ✅ R-Store clause 18: code not seen here (a `fn` parameter, a callback's body) handed on an `&mut` to a value that holds one borrow at each level (`&mut S`, `Mutex[S]`, `&mut &mut S`) stores in no part of it what another part brings, so the closure that hands it on stores nothing (W-ClosureBorrow), nor does drop glue (R-Store)
//~ OUTCOME value 12
struct S: forget { r: &mut Int }
struct D: destruct { s: &mut S } drop { let _n = call(|x: &mut S| -> Int { *(*x).r = 4; 0 }, &mut *self.s); () }
fn call(g: fn(&mut S) -> Int, x: &mut S) -> Int { g(x) }
fn cell(g: fn(&mut Mutex[S]) -> Int, x: &mut Mutex[S]) -> Int { g(x) }
fn deep(g: fn(&mut &mut S) -> Int, x: &mut &mut S) -> Int { g(x) }
fn via(g: fn(&mut S) -> Int, x: &mut S) -> Int { call(|y: &mut S| -> Int { g(&mut *y) }, x) }
fn via_cell(g: fn(&mut Mutex[S]) -> Int, x: &mut Mutex[S]) -> Int { cell(|y: &mut Mutex[S]| -> Int { g(&mut *y) }, x) }
fn via_deep(g: fn(&mut &mut S) -> Int, x: &mut &mut S) -> Int { deep(|y: &mut &mut S| -> Int { g(&mut *y) }, x) }
fn main() -> Int {
    let n = 1;
    let s = S { r: &mut n };
    let e = D { s: &mut s };
    destroy e;
    let a = via(|x: &mut S| -> Int { *(*x).r = 2; 1 }, &mut s);
    let m = mutex(s);
    let b = via_cell(|x: &mut Mutex[S]| -> Int { 3 }, &mut m);
    let t = 0;
    let u = S { r: &mut t };
    let p = &mut u;
    let d = via_deep(|x: &mut &mut S| -> Int { *(**x).r = 2; 1 }, &mut p);
    n = 5;
    a +% b +% d +% n +% t
}
