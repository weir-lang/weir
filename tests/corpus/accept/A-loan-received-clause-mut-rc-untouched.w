// corpus.md §5.S.2 A-loan-received-clause-mut-rc-untouched ✅ value 2: A-loan-received-fn-mut-rc-untouched as a clause, whose exit judges every stand-in below `x` as a function's does (decision 7147); refused by R-Spawn clause 15 from decision 14623, accepted again since `S2.r: &mut Int` points at an `Int`, which `b`'s `Rc[heap] S2` payload holds nowhere in place, so `heap` is not handed there (decision 14860)
//~ OUTCOME value 2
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
