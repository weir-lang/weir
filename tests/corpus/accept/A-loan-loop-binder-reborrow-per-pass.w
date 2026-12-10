// corpus.md §5.K.152 A-loan-loop-binder-reborrow-per-pass ✅ value 3: R-loan-loop-binder-reborrow-kept rewritten as Rust would have it: each pass writes through its own binder inside the arm, so no copy of a binder outlives its `match` (decision 7943)
//~ OUTCOME value 3
enum E: forget { V(Int), N }
fn main() -> Int {
    let x = V(1);
    let i = 0;
    loop {
        if i < 2 {
            match &mut x { V(a) => { *a = *a +% 1; }, N => () };
            i = add_proved(i, 1);
        } else { break }
    };
    match x { V(v) => v, N => 0 }
}
