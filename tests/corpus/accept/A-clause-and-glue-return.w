// corpus.md §5.U A-clause-and-glue-return ✅ R-Clause
//~ OUTCOME value 11
//~ TRACE fin, glue

// `return e` inside a handler clause returns the op's result from the clause, `return` inside `finally` returns from `finally`, and `return` inside drop glue returns early from the destructor body.
struct G: destruct { n: Int } drop {
    if self.n > 0 { event("glue"); return } else { () };
    event("unreachable")
}
effect E { tail op add(x: Int) -> Int; }
handler H for E {
    tail add(x: Int) {
        if x > 0 { return x +% 10 } else { () };
        0
    }
    finally {
        event("fin");
        return
    }
}
fn main() -> Int {
    let g = G { n: 1 };
    let r = with h = H { h.add(1) };
    destroy g;
    r
}
