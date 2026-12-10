// corpus.md §5.K.33 R-gen-get-panic-writes ❌ R-Loan: `gen_get[c]` may run `c`'s clause, which writes `o` while a payload borrow of it is held
// A stale handle enters `P`, whose clause sets `*self.r = Empty`; `p` depends on `o`'s variant (R-ShapeStable), and since decision 6580 entering `c` ends `p`'s loan of `o`, which `c`'s state writes through `&mut o` (R-Loan clause 15): the ended loan explains the lost dependency first, so its use after the site is R-Loan, no longer R-Escape. The `panic_writes → ()` mutant it was written to kill now survives it (the loan ends in `entry_check` all the same); R-gen-get-panic-writes-race kills it.
//~ ERROR R-Loan @12
enum Opt: forget copy { Full(Int), Empty }
struct Node: forget copy { v: Int }
handler P(mut r: &mut Opt) for Panic { raise panic(m: Str) { *self.r = Empty; 0 } }
fn main[al: Alloc]() -> Int {
    let pl = pool[al]();
    let g = gen_new(pl, Node { v: 1 });
    let o = Full(4);
    let v = with c = P(&mut o) {
        match &o { Full(p) => { let n = gen_get[c](g); *p +% n.v }, Empty => 0 }
    };
    destroy pl;
    v
}
