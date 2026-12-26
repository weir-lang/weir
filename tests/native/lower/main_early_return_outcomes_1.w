// Replaces tests/native.rs `main_early_return_outcomes_differential`.
enum E: forget copy { A(Int), B }
effect Tick { tail op ping() -> Unit; }
handler H for Tick { tail ping() { event("ping") } finally { event("fin") } }
fn main() -> E {
    with h = H {
        h.ping();
        if coin() { return A(7) } else { B }
    }
}

//> outcome: value B
//> trace: ping, fin
