// corpus.md §5.A A-effect-include-two-parents ✅ `effect Host : Clock + Files`, both of which include `Base`: a `Host` capability is supplied for `c: Clock`, `f: Files` and `b: Base`, and one `Sim` handler answers the ops of all three, `Base`'s once (W-Cap clause 7; value 3, trace `base, base, now, read, log`)
// Decision 4176: inclusion takes several parents, as a server's executor serves `Net` and `Fs` with one table (`effect Net : Tasks + Fs`). `Host`'s ops are `base`, `now`, `read` (each parent's in turn, `Base`'s from `Clock` alone), then `log`. `Logged : Host + Base` names `Base` again, which `Host` brought already: it brings no op and is admitted (decision 4177).
//~ OUTCOME value 3
//~ TRACE base, base, now, read, log
// --- shared setup ---
effect Base { tail op base() -> Unit; }
effect Clock : Base { tail op now() -> Int; }
effect Files : Base { tail op read(n: Int) -> Int; }
effect Host : Clock + Files { tail op log() -> Unit; }
effect Logged : Host + Base {}
handler Sim(t: Int) for Host {
    tail base() { event("base") }
    tail now() { event("now"); self.t }
    tail read(n: Int) { event("read"); n }
    tail log() { event("log") }
}
fn root[b: Base]() -> Unit { b.base() }
fn tick[c: Clock]() -> Int { c.base(); c.now() }
fn fetch[f: Files](n: Int) -> Int { f.read(n) }
fn main() -> Int {
    with io = Sim(3) {
        root[io]();
        let t = tick[io]();
        let r = fetch[io](t);
        io.log();
        r
    }
}
//| effect Host : Clock + Files { fn log(); }
//| fn tick() -> Int with Clock { Clock.base(); Clock.now() }
//| fn main() -> Int { with Sim(3) { root(); let t = tick(); let r = fetch(t); log(); r } }
