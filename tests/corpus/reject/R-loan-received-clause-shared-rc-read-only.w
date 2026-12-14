// corpus.md §5.S.2 R-loan-received-clause-shared-rc-read-only ❌ R-Spawn: R-loan-received-clause-shared-rc's neighbour, the handle's `&mut` only read, accepted until R-Spawn clause 15 judged each position: the op's `S2.r: &mut Int` position holds a borrow and does not name the `heap` its view writes, so `&rb`'s origins, which reach `b: Rc[heap] S2`, are handed apart from it (a precision loss, race-free; decision 14623)
//~ ERROR R-Spawn @16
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
