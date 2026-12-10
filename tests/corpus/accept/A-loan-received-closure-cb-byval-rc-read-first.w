// corpus.md §5.S.2 A-loan-received-closure-cb-byval-rc-read-first ✅ value 0: R-loan-received-closure-cb-byval-rc's neighbour, the closure reads the `Int` the `Rc`'s payload holds through `x.h`, then writes it in place
// A handle's own payload stays writable in place through any copy (decision 82): `(*x.h).v = 5` dereferences no `&mut`. Before decision 7711 the payload held `&mut n` and the closure wrote through it, which is now W-Type (R-loan-received-closure-cb-byval-rc). Value 0.
//~ OUTCOME value 0
struct S2: forget { v: Int }
struct S: forget { h: &Rc[heap] S2 }
fn app(g: fn(S) -> Int, x: S) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let b = rc[al](S2 { v: 0 });
    let v = app(|x: S| -> Int {
        let k = (*x.h).v;
        (*x.h).v = 5;
        k
    }, S { h: &b });
    destroy b;
    v
}
//| struct S2: forget { v: Int }
//| struct S: forget { h: &Rc<S2> }
//| fn app(g: fn(S) -> Int, x: S) -> Int {
//|     g(x)
//| }
//| fn main() -> Int with Alloc {
//|     let b = rc(S2 { v: 0 });
//|     app(|x: S| { let k = x.h.v; x.h.v = 5; k }, S { h: &b })
//| }
