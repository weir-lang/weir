// corpus.md §5.O.5 A-migrate-inline-clause-inst-portable ✅ R-Migrate, R-ShareCap: a handler whose `tail` clause suspends on a `WorkStealing` of its own may be held across its own perform when its Δ_inst is portable

// As R-migrate-inline-clause-inst-token with `Catch` declared `shared`: `t` is portable, so `h` is, and the second perform throws through it on the thread the first moved the task to. Value 0.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row {Throw}; }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler DecInt[t: Throw] for Decode<Int> shared {
    fallible decode(n: usize) {
        if n == 0usize { t.throw("zero") } else { wait() };
        1
    }
}
// --- case ---
//~ OUTCOME value 0
handler Catch for Throw shared { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        with h = DecInt[t] {
            let a = h.decode(1usize);
            let b = h.decode(0usize);
            a +% b
        }
    }
}
//| handler Catch: shared for Throw { raise fn throw(m: Str) { 0 } }
//| with Catch { with DecInt { let a = decode(1); let b = decode(0); a +% b } }
