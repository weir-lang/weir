// corpus.md §5.S.2 R-loan-handle-rc-callback-holder-write ❌ W-Type, R-Spawn: a callback given `h: &Rc[heap] S2` writes through the payload's `&mut n`, then reads through `h` (hole 6724)
// W-Type rejects the callback's write through the payload's `&mut n` (W-Type clause 15), the one report; R-Loan's at the read, where the parameter lent its referent as a function's did (`param_loan`) and the write ended that loan, went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR R-Spawn @11
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn apph(g: fn(&Rc[heap] S2) -> Int, b: &Rc[heap] S2) -> Int { g(b) }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = apph(|h: &Rc[heap] S2| -> Int { *(*h).r = 5; *(*h).r }, &b);
    destroy b;
    x
}
