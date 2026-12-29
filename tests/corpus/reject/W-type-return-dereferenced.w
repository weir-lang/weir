// corpus.md §5.K.17 W-type-return-dereferenced ❌ W-Type: `*(return 4).r` dereferences what has no value (decision 16992)
//~ ERROR W-Type @4
fn low() -> Int {
    let x = *( return 4).r;
    5
}
fn main() -> Int { low() }
