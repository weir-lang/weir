// corpus.md §5.S.2 R-loan-handle-rc-clause-holder-write ❌ W-Type, R-Spawn: a clause given `h: &Rc[heap] S2` writes through the payload's `&mut n`, then reads through `h` (hole 6724)
// W-Type rejects the clause's write through the payload's `&mut n` (W-Type clause 15), the one report; R-Loan's at the read, where the write ended the parameter's loan of its referent (`param_loan`), went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(h: &Rc[heap] S2) -> Int; }
handler HP for Poke { tail poke(h: &Rc[heap] S2) { *(*h).r = 5; *(*h).r } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP { c.poke(&b) };
    destroy b;
    x
}
