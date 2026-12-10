// corpus.md §5.W.18 A-dyn-extern-declared-row ✅ R-Dyn: a boxed closure calls an extern whose declared row is its capability parameter's effect (decision 667)
// The extern's declared row `{ Alloc }` is within the type's row, the effects of `c̄` (R-Dyn clause 2), and each call supplies the `Alloc`. Value 1, trace `in C`.
//~ OUTCOME value 1
//~ TRACE in C
extern "C" fn grab_c(a: Int) -> Int with { Alloc } {
    event("in C");
    a
}

fn run[al: Alloc](f: &Box[_] dyn fn[a: Alloc](Int) -> Int) -> Int { f[al](1) }

fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] fn[a: Alloc] |x: Int| -> Int { grab_c(x) };
    let v = run[al](&f);
    destroy f;
    v
}
