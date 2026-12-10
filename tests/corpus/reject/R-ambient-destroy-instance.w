// corpus.md §5.G R-ambient-destroy-instance ❌ R-Residual: `realtime` code destroys a struct whose glue calls an extern, directly, through a generic function, a generic pass-through and a generic handler's `finally` (decision 680)
// A generic destroy runs the glue of what its instance is given, so the code instantiating it is charged (R-NoAmbient clause 2): `consume<Noisy>` at `rt`, `pass<Noisy>` at `rt2` (whose summary destroys `U`, as it hands `U` to `consume`), `Keep<Noisy>`'s clause row at `rt3`'s `with`; `rt4`'s own destroy is charged as before. Unchecked, `effect-row` fires where `rt`'s destroy runs the glue's extern call (`foreign`).
//~ ERROR R-Residual @15
//~ ERROR R-Residual @16
//~ ERROR R-Residual @17
//~ ERROR R-Residual @18
//~ UNCHECKED violation effect-row
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
effect Rd { tail op read() -> Int; }
handler Keep<T: destruct>(v: T) for Rd { tail read() { 1 } finally { let v = self.v; destroy v } }
fn consume<T>(x: T) -> Unit { destroy x }
fn pass<U>(x: U) -> Unit { consume<U>(x) }
// --- case ---
fn rt() -> Int within realtime { consume<Noisy>(Noisy { n: 1 }); 1 }
fn rt2() -> Int within realtime { pass<Noisy>(Noisy { n: 1 }); 1 }
fn rt3() -> Int within realtime { with h = Keep<Noisy>(Noisy { n: 1 }) { h.read() } }
fn rt4() -> Int within realtime { let x = Noisy { n: 1 }; destroy x; 1 }
fn main() -> Int { rt() +% rt2() +% rt3() +% rt4() }
//| fn consume<T>(x: T) { }
//| fn pass<U>(x: U) { consume(x) }
//| fn rt() -> Int within realtime { consume(Noisy { n: 1 }); 1 }   // R-Residual: `Noisy`'s glue runs `foreign`
//| fn rt2() -> Int within realtime { pass(Noisy { n: 1 }); 1 }      // R-Residual
