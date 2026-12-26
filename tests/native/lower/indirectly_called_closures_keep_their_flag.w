// An indirect call may run any function whose address escapes with its arity, so each closure
// stored in a closure value keeps the `{ ptr, τ }` result it is called with, while `guard`,
// whose indirect call reaches only closures that cannot unwind, is plain.
// Replaces tests/native.rs `indirectly_called_closures_keep_their_flag`.
// corpus.md §5.C A-closure-recursive-cap-template-root ✅ R-Call: a closure literal whose body hands its own function another literal, called under the root's `Panic`: natively the literal's template is reached again while its function is built
// `guard` calls `f` with the `Panic` it was handed and recurses with a literal `L` whose body calls `guard` with a second literal; `guard`'s instance for that one is made while `L`'s function is built and makes `L` again, the same template (decision 1780). Natively the template named its function only once built, so that instance's `L` named none, and clang refused `call @()` (decision 1846). Value 7.
//~ OUTCOME value 7
fn guard[pp: Panic](f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let v = f[pp]();
    if n > 0 { v +% guard[pp](fn[p: Panic] || -> Int { guard[p](fn[q: Panic] || -> Int { 1 }, 0) }, n -% 1) } else { v }
}
fn main[pp: Panic]() -> Int { guard[pp](fn[p: Panic] || -> Int { 5 }, 2) }

//> outcome: value 7
//> trace:
