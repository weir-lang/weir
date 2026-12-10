// corpus.md §5.W.18 R-dyn-bound-row-extern ❌ R-Dyn: a boxed closure whose capability parameter's bound declares `row { block }` calls an extern whose declared row is `{ block }` (decision 674)
// A call of the box charges only the effects of its capability parameters (R-Dyn clause 2), never a row their bounds declare, so `run`'s row under `soft` would miss the extern's `block`. Unchecked, `effect-row` fires where the extern call runs inside the alias-limited `run`.
extern "C" fn grab_c(a: Int) -> Int with { block } { a }
effect Rd { tail op read() -> Int; }
handler Pure for Rd { tail read() { 1 } }
limit soft = names only {Rd} ground {diverge};
fn run[c: Rd](f: &Box[_] dyn fn[r: Rd row { block }](Int) -> Int) -> Int within soft { f[c](1) }
fn main[al: Alloc, fr: Free]() -> Int {
//~ ERROR R-Dyn @11
//~ UNCHECKED violation effect-row
    let f = dyn[al] fn[r: Rd row { block }] |x: Int| -> Int { grab_c(x) };
    let v = with c = Pure { run[c](&f) };
    destroy f;
    v
}
