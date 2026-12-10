// corpus.md §5.D.1 R-spawn-state-ref-payload-beside-handle ❌ R-Spawn: a region-generic handler's `Ref` beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle with a `Ref[r]`, written by `replace` (decision 8266).
//~ ERROR R-Spawn @12
//~ UNCHECKED violation noalias
fn g<r: region>(a: &Ref[r] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP<r: region>(h: Ref[r] Int) for Rn {
    tail run() { g(&self.h, &(*self.h)) }
}
fn main[al: Alloc]() -> Int {
    let ar = arena[al]();
    let v1 = alloc_ref(ar, 1);
    with c = HP(v1) { c.run() }
}
