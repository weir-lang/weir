// corpus.md §5.G A-rt-extern-body-clause ✅ an extern with a declared row installs a handler whose clause calls an extern with none, from `realtime` code
// As A-rt-extern-body-glue for a clause: the handler is installed and performed on inside the extern's simulated body, its foreign code (R-NoAmbient clause 1; decision 4959).
//~ OUTCOME value 1
extern "C" fn log_c(n: Int) -> Int { n }
effect Tick { tail op tick() -> Int; }
handler Loud for Tick { tail tick() { log_c(1) } }
extern "C" fn drive() -> Int with {} { with t = Loud { t.tick() } }
fn rt() -> Int within realtime { drive() }
fn main() -> Int { rt() }
