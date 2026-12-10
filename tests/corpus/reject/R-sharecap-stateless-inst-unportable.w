// corpus.md §5.L.6 R-sharecap-stateless-inst-unportable ❌ R-Bound: a handler with no fields whose Δ_inst token is not portable keeps its own token on one thread (decision 6125)
// `Fail` has no state, but its clause performs on `c`, an exclusive `Counter` with state, wherever its token goes, so its token is not portable (R-ShareCap clause 1: every token of Δ_inst portable). `write` holds `t` across `io`'s migrating S edge, so its inferred bound asks `portable`, which `Fail[c]` does not meet (R-Bound); unchecked, `c` is used on another thread (migration monitor).
//~ ERROR R-Bound @9
effect Log { tail op log(x: Int) -> Unit; }
handler Counter(mut n: Int) for Log { tail log(x: Int) { self.n = self.n +% x } }
handler Fail[l: Log] for Throw<Int> { raise throw(e: Int) { l.log(e); e } }
fn write[t: Throw<Int>, io: Io migrates](n: Int) -> Int { io.readable(); t.throw(n) }
fn main() -> Int {
    with c = Counter(0) { with t = Fail[c] { with io = WorkStealing { write[t, io](7) } } }
}
//| handler Fail for Throw<Int> with l: Log { raise fn throw(e: Int) { l.log(e); e } }
//| fn write(n: Int) -> Int with t: Throw<Int>, io: Io migrates { io.readable(); t.throw(n) }
