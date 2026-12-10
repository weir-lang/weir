// corpus.md §5.L.4 A-guard-rebound-replace-use-other ✅ R-guard-rebound-replace-then-use's neighbour
// The guard replaces through the re-pointed `m`, and `r` borrows `b3`, which neither `b1` nor `b2` is (decision 705).
//~ OUTCOME value 0
struct GE: forget { hp: Int, atk: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, f: Free]() -> Int {
    let b1 = new[al] GE { hp: 1, atk: 0 };
    let b2 = new[al] GE { hp: 2, atk: 0 };
    let b3 = new[al] GE { hp: 4, atk: 0 };
    let s = 0;
    let r = &s;
    let m = &mut b1;
    with c = Catch {
        { m = &mut b2; r = &b3.hp; c.throw("x") } on_abort { let o = replace(m, new[al] GE { hp: 3, atk: 0 }); destroy o; let v = *r; () };
    };
    destroy b1;
    destroy b2;
    destroy b3;
    0
}
