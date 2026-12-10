// corpus.md §5.W.24 R-prefetch-operand ❌ W-Type: `prefetch` takes a reference to a sized place or a raw pointer (decision 9423): an integer is neither, and a slice view is two words, an address and a length, with no one place to fetch
//~ ERROR W-Type @6
//~ ERROR W-Type @7
fn main() -> Int {
    let a = [1, 2, 3];
    prefetch(5);
    prefetch(array_view(&a));
    0
}
