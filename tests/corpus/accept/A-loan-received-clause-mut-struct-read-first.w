// corpus.md §5.S.2 A-loan-received-clause-mut-struct-read-first ✅ value 0: R-loan-received-clause-mut-struct's neighbour, `**y` read before the write (decision 7130)
// `y` is dead at the write. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(x: &mut S2) -> Int; }
handler HP for Poke {
    tail poke(x: &mut S2) {
        let y = &(*x).r;
        let k = **y;
        *(*x).r = 5;
        k
    }
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    with c = HP { c.poke(&mut s2) }
}
