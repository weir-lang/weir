// corpus.md §5.W.16 R-const-name-twice ❌ W-Name
// A function declared twice is W-Name, which stops every instance check, so no initialiser's reach checked clean: `X` is not evaluated and reports nothing more (R-Comptime clause 2), where it ran over the unchecked body of `f` and reported a false internal error.
//~ ERROR W-Name @5
fn g() -> Int { 2 }
fn g() -> Int { 3 }
fn f() -> Int { a }
const X: Int = f();
fn main() -> Int { X }
