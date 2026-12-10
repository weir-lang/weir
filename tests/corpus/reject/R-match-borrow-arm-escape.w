// corpus.md §5.T R-match-borrow-arm-escape ❌ R-Escape
//~ ERROR R-Escape @11
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
enum E: forget { V(Int), W }
fn main() -> Int {
    let y = 1;
    let q = &y;
    {
        let s = V(5);
        match &s { V(p) => q = p, W => () }
    };
    *q
}
