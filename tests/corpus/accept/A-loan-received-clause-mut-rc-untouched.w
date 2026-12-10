// corpus.md §5.S.2 A-loan-received-clause-mut-rc-untouched ✅ value 2: A-loan-received-fn-mut-rc-untouched as a clause, whose exit now judges every stand-in below `x` as a function's does: the entry loan of `**x` it holds is the perform site's own (decision 7147)
// The clause only reads through the handle's `&mut`. Value 2.
//~ OUTCOME value 2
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
