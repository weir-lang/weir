// corpus.md §5.K.34 R-closure-fact-lent-index ❌ R-EntryFact: as R-closure-fact-lent-before, the fact an index's bound: compiled, the access read past the array
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = [1, 2, 3, 4]; let i = 0usize;
    let r = &mut i;
    ap(|| -> Int { if i < 4usize { *r = 4000000000usize; array_get(&a, i) } else { 0 } })
}
