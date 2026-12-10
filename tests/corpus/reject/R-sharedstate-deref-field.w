// corpus.md §5.K.48 R-sharedstate-deref-field ❌ R-SharedState: a write through `*self.p`, alone on its line, writes field `p`, which the handler must declare `mut`
// (kills `src/check/handlers.rs:90:37: replace match guard !caps.is_empty() with true in self_root_field`, `src/check/handlers.rs:90:37: delete ! in self_root_field`) a plain dereference `*self.p` writes field `p` (R-SharedState clauses 1–2); only a pool dereference stops `self_root_field`. Static only.
//~ ERROR R-SharedState @6
effect E { tail op f() -> Unit; }
handler H(p: &mut Int) for E {
    tail f() { *self.p = 2; }
}
fn main() -> Int { let n = 0; with h = H(&mut n) { h.f() }; n }
