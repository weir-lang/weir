// corpus.md §5.V A-local-like-builtin-call ✅ A closure local spelled like the built-in `coin` and a parameter spelled like `add`: a call whose callee is a built-in's name is the built-in whatever binder is in scope, so `coin()` is the choice point (false on the default path), not the closure, in checker and interpreter alike (decision 3913)
//~ OUTCOME value 0
fn twice(add: Int) -> Int { add +% add }
fn main() -> Int {
    let coin = || -> Bool { true };
    if coin() { twice(1) } else { 0 }
}
