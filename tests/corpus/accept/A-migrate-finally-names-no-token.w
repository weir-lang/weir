// corpus.md §5.O.8 A-migrate-finally-names-no-token ✅ R-Migrate: a pending `finally` that reads a field uses none of the capabilities its handler was given, so a `pub fn` that installs it need not say `l: Log portable`
// The task moves by `ex` itself, whose token nothing uses after. What the fields borrow is held for the `finally`; `l`, which only the clause names, is not.
//~ OUTCOME value 1
//~ TRACE log
effect Log { tail op log() -> Unit; }
effect Dev { once op nap() -> Unit; }
handler Says for Log { tail log() { event("log") } }
handler H[l: Log](n: &Int) for Dev strict {
    once nap() cont k { l.log(); resume k(()) }
    finally { let x = *self.n; () }
}
pub fn f[l: Log]() -> Int {
    let v = 1;
    with ex = H[l](&v) { ex.nap() };
    v
}
fn main() -> Int { with l = Says { f[l]() } }
