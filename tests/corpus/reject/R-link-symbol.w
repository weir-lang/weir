// corpus.md §5.W.27 R-link-symbol ❌ W-Link: a linked symbol is a C identifier, not `main` nor the runtime's `weir_…`, and linked by one extern only
// Native code declares each symbol once with the extern's signature, so two externs of `abs` would declare it twice: both are reported, whichever comes first (decision 4948); an empty or spaced string, or one starting with a digit, is no symbol, and `main` and `weir_rt_heap_alloc` are defined by the program and its runtime.
//~ ERROR W-Link @10
//~ ERROR W-Link @11
//~ ERROR W-Link @12
//~ ERROR W-Link @13
//~ ERROR W-Link @14
//~ ERROR W-Link @15
//~ ERROR W-Link @16
extern "C" fn c_abs(x: i32) -> i32 with {} link "abs" { x }
extern "C" fn c_abs2(x: i32) -> i32 with {} link "abs" { x }
extern "C" fn c_empty(x: i32) -> i32 with {} link "" { x }
extern "C" fn c_spaced(x: i32) -> i32 with {} link "a b" { x }
extern "C" fn c_main(x: i32) -> i32 with {} link "main" { x }
extern "C" fn c_rt(x: Int) -> Int with {} link "weir_rt_heap_alloc" { x }
extern "C" fn c_digit(x: i32) -> i32 with {} link "2abs" { x }
fn main() -> Int {
    let a = c_abs(1i32) +% c_abs2(1i32) +% c_empty(1i32) +% c_spaced(1i32) +% c_main(1i32) +% c_digit(1i32);
    from<i32, Int>(a) +% c_rt(1)
}
