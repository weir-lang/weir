// corpus.md §5.K.151 R-callback-abort-finally-token-hold ❌ R-Envelope: a callback's abort would run `Fin`'s `finally`, which suspends on `run`'s own `ex` while later code holds it: the trial fails, so `cb` may not abort
// `run`'s token hold across `ex`'s own migration is the caller's to check (`holds_tokens`, decision 1500) only outside a trial: inside `callback_edges`' abort trial it is a failure, which takes A from `cb` (decision 1540). Static only: `Inline` does not migrate. (kills both `src/check/edges.rs` mutants of `Checker::defer_token_hold`'s `quiet`, `self.mute == 0 || …` and `… || self.under.is_empty()`, which deferred the hold inside the trial)
//~ ERROR R-Envelope @14
effect Exec { linear op pause() -> Unit; }
effect Nop { tail op nop() -> Unit; }
effect Fail { fallible op fail() -> Unit; }
handler Inline(mut n: Int) for Exec { linear pause() cont k { self.n = self.n +% 1; resume k(()) } }
handler Fin[ex: Exec] for Nop shared { tail nop() { () } finally { ex.pause() } }
handler Quit for Fail { fallible fail() { abort(()) } }
fn run[ex: Exec](cb: fn() -> Unit) -> Unit { with w = Fin[ex] { cb() }; ex.pause() }
fn main() -> Int {
    with ex = Inline(0) {
        with f = Quit {
            run[ex](|| -> Unit { f.fail() })
        }
    };
    0
}
