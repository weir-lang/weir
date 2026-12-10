// corpus.md §5.V R-binder-self-closure ❌ W-Name A local closure spelled `self` in drop glue: the interpreter's `self.n` then projects the closure (decision 271; ill-formed run)
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
struct G: destruct {
    n: Int,
} drop {
    let self = || -> Int { self.n };
    self.n = 0;
    event("drop")
}
fn main() -> Unit {
    let g = G { n: 1 };
    destroy g
}
