// corpus.md §5.G A-rt-extern-body-glue ✅ an extern with a declared row destroys a value whose glue calls an extern with none, from `realtime` code
// The glue runs as the extern's simulated body, which its declared row vouches for (R-NoAmbient clause 1), so `rt` is not charged `foreign`, and neither is the `effect-row` monitor's run (decision 4959: it once charged an extern a glue frame calls).
//~ OUTCOME value 0
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
extern "C" fn sink(v: Noisy) -> Int with {} { destroy v; 0 }
fn rt(x: Int) -> Int within realtime { sink(Noisy { n: x }) }
fn main() -> Int { rt(1) }
