// corpus.md §5.Q A-finally-aborts-dead-with-body ✅ `handler Fin[o: Oops] for Nap { tail nap() { () } finally { o.oops() } }`, `with o = Catch { let x = Res {}; with n = Fin[o] { f.fatal("stop") + { destroy x; 1 } } }`

// `n`'s body is `!` and no abort ends at its `with`, so the `with` never completes and `finally` never runs after it; weir's dead flow relates nothing to it. `check₂` took `finally`'s abort points from the context after
// the body, where `x` is owned, and rejected the program until decision 130; it now gives them only to a `with` that can complete. Halt "stop". `n`'s body is `!` and no abort ends at its `with`, so the `with` never
// completes and `Fin`'s `finally`, which aborts to `o`, never runs after it. The proved W₂ checker (§9) took `finally`'s abort points from the context after the dead body and rejected the program until decision 130.
//~ OUTCOME halt "stop"
//~ TRACE fatal:stop
struct Res: destruct {} drop { event("drop") }
effect Oops { raise op oops() -> !; }
handler Catch for Oops { raise oops() { 7 } }
effect Nap { tail op nap() -> Unit; }
handler Fin[o: Oops] for Nap { tail nap() { () } finally { o.oops() } }
fn main[f: Fatal]() -> Int {
    with o = Catch {
        let x = Res {};
        with n = Fin[o] { f.fatal("stop") +% { destroy x; 1 } }
    }
}
