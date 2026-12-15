// corpus.md §5.S.2 A-loan-received-clause-shared-rc-read-only ✅ value 4: R-loan-received-clause-shared-rc's neighbour, the handle's `&mut` only read (decision 7130); refused by R-Spawn clause 15 from decision 14623, accepted again since the op's `S2.r: &mut Int` points at an `Int`, which `b`'s `Rc[heap] S2` payload holds nowhere in place (decision 14860)
//~ OUTCOME value 4
// Nothing is written through the shared positions the clause holds.
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(x: & &Rc[heap] S2) -> Int; }
handler HP for Poke {
    tail poke(x: & &Rc[heap] S2) {
        let k = *(**x).r;
        k +% *(**x).r
    }
}
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = with c = HP { c.poke(&rb) };
    destroy b;
    v
}
