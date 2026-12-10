// corpus.md §5.D.1 R-spawn-state-ref-field-written-by-value ❌ R-Spawn: a `Ref` handed by value beside a borrow into its payload, written by a field assignment
// Neighbour of R-spawn-state-ref-payload-beside-handle: the `Ref` is handed by value and the callee assigns a field (decision 8266).
//~ ERROR R-Spawn @13
//~ UNCHECKED violation noalias
struct P: forget { x: Int }
fn g<r: region>(a: Ref[r] P, b: &Int) -> Int {
    let k = *b;
    (*a).x = 5;
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP<r: region>(h: Ref[r] P) for Rn {
    tail run() { g(self.h, &(*self.h).x) }
}
fn main[al: Alloc]() -> Int {
    let ar = arena[al]();
    let v1 = alloc_ref(ar, P { x: 1 });
    with c = HP(v1) { c.run() }
}
