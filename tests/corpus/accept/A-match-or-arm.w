// corpus.md §5.T A-match-or-arm ✅ W-Match: an arm may name several variants when it binds only `_` (`B(_) | C => …`), by value and through a borrow; its body runs for each

// One body serves `B` and `C`; the by-value `_` drops a `copy` payload, and the borrowing arm
// takes none (decision 566). `f(A(1)) + f(B(5)) + f(C) + g(C) + g(B(7))` is
// `1 + 10 + 10 + 100 + 7`.
//~ OUTCOME value 128
enum E: forget copy { A(Int), B(Int), C }
fn f(e: E) -> Int {
    match e {
        A(x) => x,
        B(_) | C => 10,
    }
}
fn g(e: E) -> Int {
    match &e { C | A(_) => 100, B(p) => *p }
}
fn main() -> Int { f(A(1)) +% f(B(5)) +% f(C) +% g(C) +% g(B(7)) }
//| fn f(e: E) -> Int { match e { A(x) => x, B(_) | C => 10 } }
//| fn g(e: E) -> Int { match &e { C | A(_) => 100, B(p) => *p } }
