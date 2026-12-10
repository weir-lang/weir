// corpus.md §5.K.19 A-bound-raise-terminal-no-inline ✅ `fn g[t: T2, l: Lg](n: Int) -> Int { let x = h[t](n); l.log("after"); x }` holds the exclusive `l` across a call whose callee performs `raise` op `t.boom`, supplied `C`, whose `terminal` clause migrates while it reads its borrow argument

// A `raise` op does not migrate inline (decision 139), so `t` keeps the default bound, which still records `boom` as holding its arguments and admits `C`. Value 1, trace `after`. (kills `src/check/eff.rs:237:40: replace && with || in CapBound::top`) `g` holds the exclusive `l` across `h[t](n)`: a `raise` op does not migrate inline (decision 139), so `t` stays at the default bound, which admits `C`, whose `terminal` clause migrates while it reads its borrow argument (`holds_args`).
//~ OUTCOME value 1
//~ TRACE after
effect T2 { raise op boom(x: &Int) -> !; }
effect Lg { tail op log(m: Str) -> Unit; }
handler L for Lg { tail log(m: Str) { event(m) } }
handler C[pr: Process] for T2 { terminal boom(x: &Int) { with io = WorkStealing { io.readable() }; let y = *x; pr.abort() } }
fn h[t: T2](n: Int) -> Int { if n > 9 { let z = n; t.boom(&z) } else { n } }
fn g[t: T2, l: Lg](n: Int) -> Int { let x = h[t](n); l.log("after"); x }
fn main[pr: Process]() -> Int { with l = L { with t = C[pr] { g[t, l](1) } } }
