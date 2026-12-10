// corpus.md §5.K.43 R-walk-memo-answer-bounds ❌ W-Move, R-TypeBound, W-ExplicitDrop: a type walk's answer under type parameters is the answer under their bounds, never one kept for the type alone: `O<T>` is `copy` and portable under `a`'s and `c`'s `T`, not under `b`'s, and `P<T>` may hold a box under `b`'s, `d`'s and `e`'s
// Each function declares its own `T`, and `a`, `b` and `c` ask the same walks of the same types in turn (`Index::asked`, decisions 8820, 8824: an answer is kept only when no type parameter is in scope): an answer kept by the type alone would give `b` the answers of `a` (no W-Move, R-TypeBound or W-ExplicitDrop of `p` at line 12) and `c` those of `b`; one kept without the bounds would give `e` the answer of `d`.
//~ ERROR W-Move @12
//~ ERROR R-TypeBound @12
//~ ERROR W-ExplicitDrop @12
//~ ERROR W-ExplicitDrop @14
//~ ERROR W-ExplicitDrop @15
enum O<T>: forget copy { S(T), N }
enum P<T>: destruct { PS(T), PN }
fn need<T: portable forget>(x: T) -> Unit { forget x }
fn a<T: copy portable forget>(x: O<T>, p: P<T>) -> Int { let y = x; let z = x; need<O<T>>(x); 1 }
fn b<T: forget>(x: O<T>, p: P<T>) -> Int { let y = x; let z = x; need<O<T>>(z); 1 }
fn c<T: copy portable forget>(x: O<T>, p: P<T>) -> Int { let y = x; let z = x; need<O<T>>(x); 1 }
fn d<T>(p: P<T>) -> Unit { }
fn e<T: forget>(p: P<T>) -> Unit { }
fn main() -> Int { 1 }
