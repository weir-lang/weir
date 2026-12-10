// corpus.md §5.W.4 A-destroy-generic-body-caps-both ✅ R-DropRow clause 9: in a generic body, `destroy[lg, fr] o` of a concrete type hands `Out`'s glue `lg` and the nested `In`'s glue `fr`, each the first of `caps` of its effect
// A-destroy-generic-body-positional's neighbour. Was W-Arity while `caps` went positionally to `Out`'s one-parameter `drop` (decision 1126); one lookup order for every glue makes the instance and the generic body place `caps` alike (decision 2160).
//~ OUTCOME value ()
//~ TRACE log, in
effect Log { tail op log(n: Int) -> Unit; }
handler L for Log { tail log(n: Int) { event("log") } }
struct In: destruct { x: Int } drop[f: Free] { event("in") }
struct Out: destruct { i: In } drop[l: Log] { l.log(1) }
fn kill<T: copy>[fr: Free, lg: Log](t: T) -> Unit {
    let o = Out { i: In { x: 1 } };
    destroy[lg, fr] o
}
fn main[fr: Free]() -> Unit {
    with lg = L { kill<Int>[fr, lg](1) }
}
