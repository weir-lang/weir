// `Widest` installed inside a function that holds `Isa` (`cpu.rs`
// `widest_folds_what_its_level_holds`): `mid` has an instance per level, and in each the inner
// installation tests only the features its level lacks.
fn inner[i: Isa](k: i64) -> Int { from<i64, Int>(k) }
fn mid[i: Isa](k: i64) -> Int { with j = Widest() { inner[j](k) } }
fn main() -> Int { with i = Widest() { mid[i](3i64) } }
