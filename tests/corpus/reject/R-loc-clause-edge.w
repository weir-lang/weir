// corpus.md §5.L.13 R-loc-clause-edge ❌ R-Conform; Core W reports R-Bound

// An edge escaping a clause is reported at the call that carries it. Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. An edge escaping a clause is reported at the call that carries it, not at the clause header.
//~ ERROR R-Bound @13
effect Config { tail op get(key: Str) -> Str; }
fn read_file[t: Throw](key: Str) -> Str { t.throw("missing") }
handler FileConfig[t: Throw] for Config {
    tail get(key: Str) {
        let k = key;
        read_file[t](k)
    }
}
fn main[t: Throw]() -> Str { with c = FileConfig[t] { c.get("x") } }
