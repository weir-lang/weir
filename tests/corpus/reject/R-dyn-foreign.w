// corpus.md §5.W.18 R-dyn-foreign ❌ R-Dyn: a boxed closure calls an extern with no declared row; a function under an alias admitting `diverge` calls the box (decision 667)
// A call reads only the box type's row, the effects of its capability parameters, and `diverge` (R-Dyn clause 8), so the body's residual is within them (R-Dyn clause 2); `foreign` is in no row (R-NoAmbient clause 1). Unchecked, `effect-row` fires where the extern call runs inside the alias-bounded `run`.
extern "C" fn grab_c(a: Int) -> Int {
    event("in C");
    a
}

limit soft = names only {Signal, Panic, Fatal, Process} ground {diverge};

fn run(f: &Box[_] dyn fn(Int) -> Int) -> Int within soft { f(1) }

fn main[al: Alloc, fr: Free]() -> Int {
//~ ERROR R-Dyn @15
//~ UNCHECKED violation effect-row
    let f = dyn[al] |x: Int| -> Int { grab_c(x) };
    let v = run(&f);
    destroy f;
    v
}
//| extern "C" fn grab_c(a: Int) -> Int {
//|     event("in C");
//|     a
//| }
//|
//| limit soft = names only {Signal, Panic, Fatal, Process} ground {diverge};
//|
//| fn run(f: &Box<dyn Fn(Int) -> Int>) -> Int within soft {
//|     f(1)
//| }
//|
//| fn main() -> Int with Alloc, Free {
//|     let f: Box<dyn Fn(Int) -> Int> = |x| grab_c(x);
//|     run(&f)
//| }
