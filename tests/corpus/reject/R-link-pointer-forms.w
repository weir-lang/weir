// corpus.md §5.W.27 R-link-pointer-forms ❌ W-Link: `link *p` names the extern's first parameter, a `Ptr[foreign] u8`, and has authority whatever it calls; `fn_addr` takes the symbol of a function C could call (clause 7)
//~ ERROR W-Link @7
//~ ERROR W-Link @8
//~ ERROR W-Link @9
//~ ERROR W-Link @12
//~ UNCHECKED ill-formed
extern "C" fn second(n: Int, f: Ptr[foreign] u8) -> Int with { block } link *f;
extern "C" fn wide(f: Ptr[foreign] Int, n: Int) -> Int with { block } link *f;
extern "C" fn pure(f: Ptr[foreign] u8, n: Int) -> Int with {} link *f { n }
fn own(n: Int) -> Int { n }
fn main() -> Int {
    let p = fn_addr("own");
    if ptr_is_null(p) { own(1) } else { 0 }
}
