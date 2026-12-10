// corpus.md §5.W.18 R-dyn-extern-row-helper ❌ R-Dyn: a boxed closure calls a function that calls an extern whose declared row is `{ block }`; a function under an alias admitting `diverge` calls the box (decision 671)
// The extern's declared atoms propagate to the helper's callers (R-NoAmbient clause 1), so the body's residual has `block`, outside the box type's row, the effects of its capability parameters (R-Dyn clause 2). Unchecked, `effect-row` fires where the extern call runs inside the alias-bounded `run`.
extern "C" fn grab_c(a: Int) -> Int with { block } {
    event("in C");
    a
}

fn helper(x: Int) -> Int { grab_c(x) }

limit soft = names only {Signal, Panic, Fatal, Process} ground {diverge};

fn run(f: &Box[_] dyn fn(Int) -> Int) -> Int within soft { f(1) }

fn main[al: Alloc, fr: Free]() -> Int {
//~ ERROR R-Dyn @17
//~ UNCHECKED violation effect-row
    let f = dyn[al] |x: Int| -> Int { helper(x) };
    let v = run(&f);
    destroy f;
    v
}
//| extern "C" fn grab_c(a: Int) -> Int with { block } {
//|     event("in C");
//|     a
//| }
//|
//| fn helper(x: Int) -> Int { grab_c(x) }
//|
//| limit soft = names only {Signal, Panic, Fatal, Process} ground {diverge};
//|
//| fn run(f: &Box<dyn Fn(Int) -> Int>) -> Int within soft {
//|     f(1)
//| }
//|
//| fn main() -> Int with Alloc, Free {
//|     let f: Box<dyn Fn(Int) -> Int> = |x| helper(x);
//|     run(&f)
//| }
