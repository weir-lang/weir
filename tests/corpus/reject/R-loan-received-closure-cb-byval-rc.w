// corpus.md §5.S.2 R-loan-received-closure-cb-byval-rc ❌ W-Type, R-Spawn: a closure handed to `app` receives by value an `S { h: &Rc[heap] S2 }`, writes through the `&mut` the `Rc` holds, then reads it through `x.h` (hole 7132: G4)
// A closure literal's parameters are received as a function's are (decision 7130). W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report: R-Loan's at the read, the write ending the loan `x.h` held from its caller, went with decision 7770. Run by name the same body was already rejected on the argument's real nodes; handed on, it was checked with a fixed-depth stand-in and accepted. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/s-cb-vRc.w (cell G4, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Spawn @12
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S: forget { h: &Rc[heap] S2 }
fn app(g: fn(S) -> Int, x: S) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = app(|x: S| -> Int {
        *(*x.h).r = 5;
        *(*x.h).r
    }, S { h: &b });
    destroy b;
    v
}
//| struct S2: forget { r: &mut Int }
//| struct S: forget { h: &Rc<S2> }
//| fn app(g: fn(S) -> Int, x: S) -> Int {
//|     g(x)
//| }
//| fn main() -> Int with Alloc {
//|     let n = 0;
//|     let b = rc(S2 { r: &mut n });
//|     app(|x: S| { *x.h.r = 5; *x.h.r }, S { h: &b })
//| }
