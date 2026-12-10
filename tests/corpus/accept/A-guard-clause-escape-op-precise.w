// corpus.md §5.K.62 A-guard-clause-escape-op-precise ✅ W-GuardMoved: `Wrap`'s clause performs `d.peek()` of the `Dec` instance it was given, whose `peek` clause escapes with nothing: the guard around `Dec`'s `with`, which reads the moved `p`, runs for no abort
// `Wrap`'s escapes at its `with` take, per A edge through a Δ_inst capability, only the escapes of the ops its causes name (`site_eff`): `peek`'s, none, not `decode`'s through `t`. So no abort crosses the outer guard, which is checked where it is written, before `p` moves (decision 724). Taking every op's escapes would run it at `g.get()`, after the move: W-GuardMoved. Value 7.
//~ OUTCOME value 7
struct P: forget { x: Int }
effect D { fallible op decode() -> Int; fallible op peek() -> Int; }
effect W { fallible op get() -> Int; }
handler Dec[t: Throw] for D { fallible decode() { t.throw("x"); 1 } fallible peek() { 2 } }
handler Wrap[d: D] for W { fallible get() { d.peek() } }
handler Catch for Throw { raise throw(m: Str) { event("caught"); 0 } }
fn main() -> Int {
    let p = P { x: 5 };
    with t = Catch {
        { with h = Dec[t] { let q = p; with g = Wrap[h] { g.get() +% q.x } } } on_abort { let z = p.x; forget z; }
    }
}
