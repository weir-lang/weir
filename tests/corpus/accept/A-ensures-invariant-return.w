// corpus.md §5.W.3 A-ensures-invariant-return ✅ R-EnsureFact: `level` returns the field of a `Level` a `pub` helper made, bounded only by the struct's invariant `lvl <= 3`, so its declared `result <= 3` holds; the caller indexes a 4-element array by it with no test
// A returned value is read with what its type's range and its struct's invariant say of it, as any use reads it (R-Invariant).
//~ OUTCOME value 2
struct Level: forget copy invariant lvl <= 3usize { lvl: usize }
pub fn make() -> Level { Level { lvl: 2usize } }
fn level() -> usize ensures result <= 3 { let l = make(); l.lvl }
fn main() -> usize {
    let a = array_repeat(2usize, 4usize);
    array_get(&a, level())
}
