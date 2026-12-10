// corpus.md §5.K.59 A-clause-callback-keeps-payload ✅ R-ShapeStable: a clause calls its callback parameter under a payload borrow of its `&mut` parameter
// Both parameters reach the perform site's frame, but a callback parameter changes no shape there: the perform's handing check kept what it writes apart from `o` (`code_runs` retires only for a closure or an instance; decision 665). (kills `replace !atoms.is_empty() ...tes_variant(&l.ty)) with true` and `replace !atoms.is_empty() ...tes_variant(&l.ty)) with (!atoms.is_empty())` at src/check/expr.rs:2262)
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
effect Visit { tail op visit(o: &mut Opt, f: fn() -> Unit) -> Int; }
handler V for Visit {
    tail visit(o: &mut Opt, f: fn() -> Unit) {
        match &mut *o {
            Full(p) => { f(); *p },
            Empty => 0,
        }
    }
}
fn main() -> Int {
    let e = Full(4);
    let k = 0;
    with v = V { v.visit(&mut e, || -> Unit { k = 1 }) }
}
