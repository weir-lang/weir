// corpus.md §5.G A-rt-extern-body-clause-closure ✅ as A-rt-extern-body-clause, the clause calling the undeclared extern from a closure it writes and calls
// The closure is the clause's code, installed and run inside the extern's simulated body, its foreign code (R-NoAmbient clause 1; decision 4960).
//~ OUTCOME value 1
extern "C" fn log_c(n: Int) -> Int { n }
effect Tick { tail op tick() -> Int; }
handler Loud for Tick { tail tick() { let g = || -> Int { log_c(1) }; g() } }
extern "C" fn drive() -> Int with {} { with t = Loud { t.tick() } }
fn rt() -> Int within realtime { drive() }
fn main() -> Int { rt() }
