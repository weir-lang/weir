// corpus.md §5.K.60 A-guard-canon-escape-at-perform ✅ R-OnAbort: a canonical handler escapes through the `Throw` it was given: the guard around its `with` runs for an abort at `h.decode(a)`
// `DecInt`'s clause raises through `t`, which `canon Decode<Int>[t]` gave it, and runs on its perform site, so the abort is taken at `h.decode(a)`, as any handler's inline clause's (`CapInfo::escapes`, R-Conform clause 3; decision 724; until then the `with h = canon …` took it, decision 721). The control-conformance oracle reads the run there. Renamed from A-guard-canon-escape-at-with. Trace `guard, caught`.
//~ OUTCOME value 0
//~ TRACE guard, caught
effect Decode<Self_> {
    fallible op decode(n: Int) -> Self_ row {Throw};
}
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: Int) { t.throw("zero") }
}
canon Decode<Int> = DecInt;
handler Catch for Throw {
    raise throw(m: Str) { event("caught"); 0 }
}
fn main() -> Int {
    with t = Catch {
        let a = with h = canon Decode<Int>[t] { 1 };
        { with h = canon Decode<Int>[t] { h.decode(a) } } on_abort { event("guard") }
    }
}
