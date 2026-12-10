// corpus.md §5.O.1 R-loop-body-tail-linear-abort ❌ R-Linear

// As R-loop-body-tail-linear in a loop left only by an abort to a `Catch`: `loop { if coin() { t.throw("stop") } else { L { x: 1 } } }`, where the `if` joins `!` with `L`. Linear monitor.
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear
struct L: linear { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        loop { if coin() { t.throw("stop") } else { L { x: 1 } } }
    }
}
