// corpus.md §5.S.2 A-loan-received-state-rc-read-first ✅ value 0: R-loan-received-state-rc's neighbour, the clause reads the `Int` the `Rc`'s payload holds through `self.h`, then writes it in place
// A handle's own payload stays writable in place through any copy (decision 82): `(*self.h).v = 5` dereferences no `&mut`. Before decision 7711 the payload held `&mut n` and the clause wrote through it, which is now W-Type (R-loan-received-state-rc). Value 0.
//~ OUTCOME value 0
struct S2: forget { v: Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() {
        let k = (*self.h).v;
        (*self.h).v = 5;
        k
    }
}
fn main[al: Alloc]() -> Int {
    let b = rc[al](S2 { v: 0 });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
//| struct S2: forget { v: Int }
//| effect Poke {
//|     fn poke() -> Int;
//| }
//| handler HP(mut h: &Rc<S2>) for Poke {
//|     fn poke() {
//|         let k = self.h.v;
//|         self.h.v = 5;
//|         k
//|     }
//| }
//| fn main() -> Int with Alloc {
//|     let b = rc(S2 { v: 0 });
//|     with HP(&b) { poke() }
//| }
