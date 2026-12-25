// corpus.md §5.W.27 R-export-form ❌ W-Export, W-Link: an export is no `main`, test or generic function, and its symbol is a C identifier no other item defines and every extern of it types alike
// C could choose no type for `id`. `f` and `g` would define `twin` twice, and the extern of `own` would pass a 64-bit number where the export takes an `i32`: each item of such a symbol is reported.
//~ ERROR W-Export @9
//~ ERROR W-Export @10
//~ ERROR W-Export @11
//~ ERROR W-Export @12
//~ ERROR W-Export @13
//~ ERROR W-Link @14
export "C" fn id<T: forget copy>(p: Ptr[foreign] T) -> Ptr[foreign] T { p }
export "C" fn start() -> Int link "main" { 0 }
export "C" fn f() -> Int link "twin" { 1 }
export "C" fn g() -> Int link "twin" { 2 }
export "C" fn own(n: i32) -> Int { 3 }
extern "C" fn c_own(n: Int) -> Int with {} link "own" { 3 }
fn main() -> Int { f() +% g() +% c_own(1) }
