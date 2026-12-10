// corpus.md §5.K.43 R-walk-memo-declared-nested ❌ R-TypeBound, R-Linear: two undecided glue fields whose deciding walks reach each other's struct at other instances: the walk deciding one reads the other as not consumed, so no decision nests
// (found by mutation: deleting `inside: None` from `consumed_inside`'s deciding `Walk`, decision 7289, overflowed the stack) `S2<T>`'s `f0: Box[home] S2<L>` and `f1: Box[home] S0<T>` were each linear only if the glue did not consume them (decision 678's paradox), so both stayed undecided (`decide_consumed`). Deciding `f0` inside `S2<L>` walked `S0<T>` into `S2<Int>`, an instance the asking walk was not inside; a deciding walk that decided `S2<Int>`'s fields there would walk `S2<L>` again, and so on without end. Since decision 7327 `S2<L>`, whose argument is linear, runs no glue and is linear, so `f0` is linear whatever the arguments and `f1` is not linear: nothing is undecided (the reported set unchanged). `S2<L>` violates `T: destruct`, and the glue does not consume the linear `f0`.
//~ ERROR R-TypeBound @7
//~ ERROR R-Linear @7
struct L: linear { v: Int }
struct S0<T>: destruct { f0: T, f1: Box[home] S2<Int>[home] }
struct S2<T>: destruct { f0: Box[home] S2<L>[home], f1: Box[home] S0<T>[home] } drop {}
fn main() -> Int { 1 }
