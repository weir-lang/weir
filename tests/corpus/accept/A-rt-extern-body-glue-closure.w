// corpus.md §5.G A-rt-extern-body-glue-closure ✅ as A-rt-extern-body-glue, the glue calling the undeclared extern from a closure it writes and calls
// The closure is the glue's code, which runs as the extern's simulated body, so the extern's declared row vouches for its call (R-NoAmbient clause 1); the `effect-row` monitor charges a closure to the code that made it (decision 4960; found by `just mutate-set`, mutants 67547 and 77837).
//~ OUTCOME value 0
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { let g = || -> Unit { log_c(self.n); }; g(); () }
extern "C" fn sink(v: Noisy) -> Int with {} { destroy v; 0 }
fn rt(x: Int) -> Int within realtime { sink(Noisy { n: x }) }
fn main() -> Int { rt(1) }
