// corpus.md §5.K.62 A-guard-clause-escape-before-move ✅ W-GuardMoved: a `fallible` clause raises through the `Throw` its handler was given at `h.decode()`, before the body moves `p`: the guard around the `with` reads `p` there, still owned
// The clause runs on its perform site, so its escape is checked there (`CapInfo::escapes`, decision 724), on the state before `let q = p`. At decision 723 the `with` took it, on the state its body leaves, where `p` may be moved: W-GuardMoved on a program whose abort never runs the guard after the move. Trace `guard, caught`.
//~ OUTCOME value 0
//~ TRACE guard, caught
struct P: forget { x: Int }
effect D { fallible op decode() -> Int; }
handler Dec[t: Throw] for D { fallible decode() { t.throw("x"); 1 } }
handler Catch for Throw { raise throw(m: Str) { event("caught"); 0 } }
fn main() -> Int {
    let p = P { x: 5 };
    with t = Catch {
        { with h = Dec[t] { let n = h.decode(); let q = p; q.x +% n } } on_abort { event("guard"); let z = p.x; forget z; }
    }
}
