// corpus.md §5.J A-residual-arena-box-destroy-bounded ✅ R-Residual: a `dyn` box allocated in an arena is destroyed inside `within names only {} ground {halt}`, which charges nothing: a box carries no backing (decisions 10903, 11381; value 12)
// A box's body uses only the capabilities each call supplies and its captures hold no owner (R-Dyn clauses 2-3), so what it carries (R-BoundSupply clause 2) is no backing, and destroying one in an arena frees nothing (R-DropRow clause 9): the release charges no owner use. Refused, `Free`, until decision 11381.
//~ OUTCOME value 12
limit quiet = names only {} ground {halt};
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let k = 3;
        let g = dyn[a.alloc] |x: Int| -> Int { x *% k };
        let r = g(4);
        within quiet { destroy g };
        r
    }
}
