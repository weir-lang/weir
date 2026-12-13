// corpus.md §5.M.4 A-inline-hints-const ✅ (grammar) An inline hint before a `const fn` and a `pub const fn`, which a `const` initialiser runs: the evaluation reads no hint, so the `const`'s value is the unhinted program's

// `const fn` is outside Kernel W, so this case is apart from A-inline-hints, which is inside it. `N` is `double(3) +% 1` = 7, and `main` adds 7 to it.
//~ OUTCOME value 14
#[inline(always)]
const fn double(x: Int) -> Int { x +% x }
#[inline(never)]
pub const fn next(x: Int) -> Int { double(x) +% 1 }
const N: Int = next(3);
#[inline] fn main() -> Int { N +% next(3) }
