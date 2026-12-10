// corpus.md §5.S.2 R-loan-handle-field-borrow-state-rc ❌ W-Type: in a clause, `y = &(*self.h).r` of the field of an `Rc` the handler's state borrows, `*(*self.h).r = 5`, `**y` (decision 7210)
// A handle past handler state: W-Type rejects the write through the payload's `&mut` (W-Type clause 15), the one report; R-Loan's at `**y`, which reborrowed the stand-in the entry kernel built for it (`receive_self`), where the write landed (`handle_reach`), went with decision 7770. Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke { tail poke() { let y = &(*self.h).r; *(*self.h).r = 5; **y } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let x = with c = HP(&q) { c.poke() };
    destroy q;
    x
}
