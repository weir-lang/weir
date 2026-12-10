// corpus.md §5.W.16 R-const-fact-bool ❌ W-Const

// A `const` in a fact term is an integer constant of the fact fragment; `FLAG` is a `Bool`, so `requires i < FLAG` names no integer (W-Const clause 3). Static only.
//~ ERROR W-Const @6
const FLAG: Bool = true;
fn g(i: usize) -> usize requires i < FLAG { i }
fn main() -> usize { g(0usize) }
//| const FLAG: Bool = true;
//| fn g(i: usize) -> usize requires i < FLAG { i }
