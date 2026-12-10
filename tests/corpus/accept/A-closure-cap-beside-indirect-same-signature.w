// corpus.md §5.K.112 A-closure-cap-beside-indirect-same-signature ✅ W-FnValue: a closure with a capability parameter, called by name, beside an indirect call of a callback whose signature lowers to its own
// `g`'s function exists only per direct call (decision 410), and `each` calls its parameter indirectly with one pointer argument, as `g[u]()` passes `u`. Only `each`'s literal reaches that call (decision 880; the signature test refused this program before). Trace `q, seven`.
//~ OUTCOME value 0
//~ TRACE q, seven
struct P: forget { x: Int }
effect Use { tail op use_it(v: Int) -> Unit; }
handler Ev for Use { tail use_it(v: Int) { if v == 7 { event("seven") } else { event("other") } } }
fn each(f: fn(&P) -> Unit, p: &P) -> Unit { f(p) }
fn main() -> Int {
    let p = P { x: 7 };
    let g = fn[u: Use] || -> Unit { u.use_it(7) };
    each(|q: &P| -> Unit { if q.x == 7 { event("q") } else { () } }, &p);
    with u = Ev { g[u]() };
    0
}
