// corpus.md §5.U R-return-match-arm-linear ❌ R-Linear
//~ ERROR R-Linear @10
//~ UNCHECKED violation linear

// `return 5` leaves a `match` arm while its linear binder `t` is unconsumed: the exit ends the arm's scope, which has no block of its own (R-Linear at the binder, noted at the exit).
enum E: linear { A(Tx), B(Int) }
struct Tx: linear {}
fn g(e: E) -> Int {
    match e {
        A(t) => { return 5 },
        B(n) => n,
    }
}
fn main() -> Int { g(A(Tx {})) }
