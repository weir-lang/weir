// corpus.md §5.K.207 R-residual-given-effect-includes-the-excluded ❌ R-Residual: under `names except {Free}` a handler is installed over an `Alloc`, which includes `Free`: a capability is charged by every op its holder may be handed
// Found among generated programs, beside the self-hosted check.
//~ ERROR R-Residual @8
//~ UNCHECKED outcome
handler B(mut n: usize) for Alloc { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { discard m } tail resize(m: &mut Mem[_], l: Layout) { () } }
handler Fr[u: Free] for Free region u { tail free(m: Mem[_]) { u.free(m) } }
limit Y = names except {Free};
fn a() -> Int within Y { with b = B(0usize) { with y = Fr[b] { () } }; 0 }
fn main() -> Int { a() }
