// corpus.md §5.S.2 A-loan-received-clause-mm-read-first ✅ value 0: R-loan-received-clause-mm's neighbour, `**v` read before the write (decision 7130)
// `v`'s last use precedes the write, so the write ends no live loan. Value 0.
//~ OUTCOME value 0
effect Poke { tail op poke(x: &mut &mut Int) -> Int; }
handler HP for Poke {
    tail poke(x: &mut &mut Int) {
        let v = &*x;
        let k = **v;
        **x = 5;
        k
    }
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    with c = HP { c.poke(&mut m) }
}
