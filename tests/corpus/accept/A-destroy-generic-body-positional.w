// corpus.md §5.W.4 A-destroy-generic-body-positional ✅ R-DropRow clause 9: in a generic body, `destroy[lg] o` of a concrete type gives `Out`'s glue `lg` and the nested `In`'s glue the `fr` in scope, at run time as in the checker
// `kill` is generic, but `o: Out` is not. The run time pooled every `destroy[caps]` in a generic body and found no `Free` for `In` in `[lg]` (`violation[ambient]`, decision 1124); decision 1126 gave it the checker's placement of the site, and decision 2160 one placement for every site: `caps` first, then scope.
//~ OUTCOME value ()
//~ TRACE log, in
effect Log { tail op log(n: Int) -> Unit; }
handler L for Log { tail log(n: Int) { event("log") } }
struct In: destruct { x: Int } drop[f: Free] { event("in") }
struct Out: destruct { i: In } drop[l: Log] { l.log(1) }
fn kill<T: copy>[fr: Free, lg: Log](t: T) -> Unit {
    let o = Out { i: In { x: 1 } };
    destroy[lg] o
}
fn main[fr: Free]() -> Unit {
    with lg = L { kill<Int>[fr, lg](1) }
}
