// corpus.md §5.M.1 R-builtin-arity-unit-result ❌ W-Arity, W-Type: `push` given one argument still has its result type, `Unit`, which the `let` refuses as an `Int`
// A built-in whose result is `Unit` whatever its operands (`push`, `drop_empty`) keeps that type past its arity error, so a use the type refuses is reported too; one whose result depends on its operands has the error type there, which reports nothing further.
//~ ERROR W-Arity @8
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
fn main() -> Int {
    let q: Queue[Int, once] = queue();
    let x: Int = push(q);
    drop_empty(q);
    x
}
