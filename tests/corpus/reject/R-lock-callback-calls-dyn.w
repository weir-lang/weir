// corpus.md §5.V R-lock-callback-calls-dyn ❌ R-Envelope
// A `with_lock` callback calls a `dyn` box: its body is unseen at the call, and R-Dyn clause 4 lets it reach a scheduling point (a handler it installs and suspends under), which no type shows, so the callback may reach one under the lock (R-Envelope clause 8, R-Unseen; decision 3640). The box here does not, so this is the rule's precision cost; an extern's body is checked, and calling one under the lock is accepted.
//~ ERROR R-Envelope @8
fn main[alloc: Alloc, fr: Free, l: Lock]() -> Int {
    let k = 1;
    let d = dyn[alloc] |x: Int| -> Int { x +% k };
    let m = mutex(0);
    let r = l.with_lock(&m, |p: &mut Int| -> Int { d(*p) });
    destroy d;
    r
}
