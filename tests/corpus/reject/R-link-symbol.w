// corpus.md §5.W.27 R-link-symbol ❌ W-Link: a linked symbol is a C identifier other than `main`, and externs of one symbol have one C type
// `c_abs` and `c_abs2` give `abs` an `i32` and an `Int`, which C takes in different ways: both are reported, whichever comes first (decision 4948). An empty or spaced string, or one starting with a digit, is no symbol. `weir_…`, the runtime's, is refused by `weir build`, which links it, and not here (decision 16464).
//~ ERROR W-Link @9
//~ ERROR W-Link @10
//~ ERROR W-Link @11
//~ ERROR W-Link @12
//~ ERROR W-Link @13
//~ ERROR W-Link @14
extern "C" fn c_abs(x: i32) -> i32 with {} link "abs" { x }
extern "C" fn c_abs2(x: Int) -> Int with {} link "abs" { x }
extern "C" fn c_empty(x: i32) -> i32 with {} link "" { x }
extern "C" fn c_spaced(x: i32) -> i32 with {} link "a b" { x }
extern "C" fn c_main(x: i32) -> i32 with {} link "main" { x }
extern "C" fn c_digit(x: i32) -> i32 with {} link "2abs" { x }
fn main() -> Int {
    let a = c_abs(1i32) +% c_empty(1i32) +% c_spaced(1i32) +% c_main(1i32) +% c_digit(1i32);
    from<i32, Int>(a) +% c_abs2(1)
}
