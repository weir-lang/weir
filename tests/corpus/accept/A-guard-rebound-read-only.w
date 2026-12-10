// corpus.md §5.L.4 A-guard-rebound-read-only ✅ R-guard-rebound-replace-then-use's neighbour
// The guard only reads through the re-pointed `m`: nothing it does ends the loan `&m.hp`, a reborrow through `m` (decision 705). R-guard-rebound-read-only takes `&b2.hp` instead, which ends `m`'s loan (decision 7190).
//~ OUTCOME value 0
struct GE: forget { hp: Int, atk: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, f: Free]() -> Int {
    let b1 = new[al] GE { hp: 1, atk: 0 };
    let b2 = new[al] GE { hp: 2, atk: 0 };
    let s = 0;
    let r = &s;
    let m = &mut b1;
    with c = Catch {
        { m = &mut b2; r = &m.hp; c.throw("x") } on_abort { let w = m.hp; let v = *r; () };
    };
    destroy b1;
    destroy b2;
    0
}
