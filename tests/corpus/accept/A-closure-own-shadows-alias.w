// corpus.md §5.K.203 A-closure-own-shadows-alias ✅ W-ClosureBorrow × name resolution: a closure body run where it is called resolves a name to its own binding before the literal's binding of the same name the caller now shadows
// `g` is run at `g()`, where `x` is the later `5`: its literal's `x` (`true`) is an alias of the call's layer, and the body's own `let x = 7` is innermost of all. `h`'s literal inside the body sees that `x`, an `Int`, not the alias, a `Bool`. Value 12.
//~ OUTCOME value 12
fn main() -> Int {
    let x = true;
    let g = || -> Int { let x = 7; let h = || -> Int { x }; h() };
    let x = 5;
    g() +% x
}
