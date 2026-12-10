// corpus.md §5.P R-bound-unreachable ❌ R-Linear

// `fn dead() -> Int { let l = L {}; 1 }` is never called and still checked. Every function is checked, called or not: `dead` drops a linear value.
//~ ERROR R-Linear @7
struct L: linear {}
fn dead() -> Int {
    let l = L {};
    1
}
fn main() -> Int { 2 }
