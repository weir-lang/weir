// corpus.md §5.V A-effect-op-beside-generic-glue ✅ W-Name
// The prelude declares no `Op` and no `Forward` (decision 5030): a program's own `effect Op` sits beside an effect-generic handler's elaboration, written out, whose `Forward` effect and op record `Info` are the program's here as `std::effect`'s are in a surface program. `T__Op`'s clause installs the forwarding handler and calls the generic `each`, which traces the op's name and performs it on the next `Op` out (value 42).
//~ OUTCOME value 42
//~ TRACE step, step
effect Op { tail op step(n: Int) -> Int; }
effect Forward<A: linear, R: linear> { once op forward(args: A) -> R; }
struct Info: forget copy { effect: Str, name: Str, index: usize }
fn each<A, R>[e: Forward<A, R>](o: Info, args: A) -> R {
    event(o.name);
    e.forward(args)
}
handler Calc for Op shared { tail step(n: Int) { n +% 1 } }
handler T__Op__step[e: Op] for Forward<Int, Int> shared { tail forward(a: Int) { e.step(a) } }
handler T__Op[e: Op] for Op shared {
    tail step(n: Int) {
        with f = T__Op__step[e] { each<Int, Int>[f](Info { effect: "Op", name: "step", index: 0usize }, n) }
    }
}
fn main() -> Int {
    with c = Calc { with t = T__Op[c] { t.step(20) +% t.step(20) } }
}
