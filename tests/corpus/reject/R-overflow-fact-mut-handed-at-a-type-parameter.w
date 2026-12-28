// corpus.md §5.W.3 R-overflow-fact-mut-handed-at-a-type-parameter ❌ R-OverflowFact: `apply` is given `&mut i` as a value of its type parameter, and its callback writes `i`
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main() -> Int {
    let i = 0;
    let n = apply<&mut Int>(&mut i, |p: &mut Int| -> Int { *p = 9223372036854775807; 0 });
    let j = add_proved(i, 1);
    j
}
