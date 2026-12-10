// corpus.md §5.K.24 R-callback-pin-fact-next-round ❌ R-Migrate
// `f` holds `h` across its call of `cb`. In the first round `H`'s facts are the optimistic ones (no plain state write), so the pin's fact is `t`'s portability alone, empty for `WorkStealing`; the next round adds `H`'s plain write, with the same message. A pin's fact is part of `CallbackSummary`'s equality, so `main` is checked again and the migrating closure is R-Migrate. (kills `src/check/eff.rs:1216:83: replace && with || in <impl PartialEq for CallbackSummary>::eq`)
//~ ERROR R-Migrate @11
effect C { tail op bump() -> Unit; }
handler H(mut n: Int) for C shared { tail bump() { self.n = self.n +% 1 } }
fn f(cb: fn() -> Unit) -> Unit {
    with h = H(0) { cb(); h.bump() }
}
fn main() -> Int {
    with io = WorkStealing {
        f(|| -> Unit { io.readable() })
    };
    0
}
