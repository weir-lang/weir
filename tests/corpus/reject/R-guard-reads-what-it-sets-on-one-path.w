// corpus.md §5.G R-guard-reads-what-it-sets-on-one-path ❌ R-Bound: the guard sets `x` where `z < 3` alone and then reads it, so where it is not the read is of the state of a `with` that the abort ended
//~ ERROR R-Bound @17
//~ UNCHECKED violation object-liveness
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
fn eat[c: Ex]() -> Int {
    let z = 5;
    let x = &z;
    let i = { with b = P(9) { x = b.peek(); if 4 < z { c.boom() } else { () }; x = &z; 1 } } on_abort {
        if z < 3 { x = &z; } else { () };
        let y = *x; ()
    };
    1
}
fn main() -> Int { with c = Catch { eat[c]() } }
