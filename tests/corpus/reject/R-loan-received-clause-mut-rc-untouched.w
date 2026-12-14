// corpus.md §5.S.2 R-loan-received-clause-mut-rc-untouched ❌ R-Spawn: A-loan-received-fn-mut-rc-untouched as a clause, accepted until R-Spawn clause 15 judged each position: `poke`'s view writes `heap` through the `Rc`, and `S2.r: &mut Int` is a position not naming `heap` holding a borrow, so `&mut rb`'s origins, which reach `b: Rc[heap] S2`, are handed apart from `heap` (a precision loss, race-free; decision 14623)
//~ ERROR R-Spawn @13
// The clause only reads through the handle's `&mut`; its exit judging every stand-in below `x` (decision 7147) is pinned by the fn form.
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(x: &mut &Rc[heap] S2) -> Int; }
handler HP for Poke {
    tail poke(x: &mut &Rc[heap] S2) { *(**x).r }
}
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = with c = HP { c.poke(&mut rb) };
    destroy b;
    v
}
