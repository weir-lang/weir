// corpus.md §5.K.24 A-decl-type-glue-calls-two ✅ a signature's type argument is a struct whose drop glue calls two functions: the glue is checked while the declarations are, before any instance exists
// Checking `k`'s parameter type `S<W>` checks that `W` may be a type argument (its drop row), which checks `W`'s glue body and reads the summaries of `g` and `h` before the driver has made any instance: each read numbers its unit after the instances made so far (`inst_id`, decision 347). Value 0. (kills `src/check/driver.rs:988:21: replace + with - in Checker<'p>::inst_id`)
//~ OUTCOME value 0
struct W: destruct { v: Int } drop { let a = g(); let b = h(); () }
fn g() -> Int { 1 }
fn h() -> Int { 2 }
struct S<T>: forget { n: Int }
fn k(s: S<W>) -> Int { s.n }
fn main() -> Int { 0 }
