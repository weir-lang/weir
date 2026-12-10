// corpus.md §5.K.48 R-dyn-param-region-unnamed ❌ W-Name: a `dyn` closure's parameter type naming a region not in scope
// (kills `src/check/dynbox.rs:62:50: replace && with || in Checker<'p>::check_dyn`) a `dyn` literal's parameter types are checked for both well-formedness and named regions; `zz` is not a region in scope.
//~ ERROR W-Name @5
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] |b: &Box[zz] Int| -> Int { **b };
    destroy f;
    1
}
