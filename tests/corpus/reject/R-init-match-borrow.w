// corpus.md §5.W.8 R-init-match-borrow ❌ R-Init: a by-borrow `match` on an uninitialised local
// `match &o` reads `o`'s variant, which no write has set.
//~ ERROR R-Init @6
fn main() -> Int {
    let o: Option<Int> = uninit;
    match &o {
        Some(x) => *x,
        None => 0,
    }
}
