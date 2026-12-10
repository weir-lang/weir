// corpus.md §5.K.15 A-region-destroy-after-owned-halt ✅ `w` is destroyed before `destroy a` releases its region, and `b` takes `a`'s region by `let`, so nothing owed names a released region where the path halts
//~ OUTCOME halt "abort"
//~ TRACE w
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    {
        let a = arena[al](); let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        let c = arena[al](); let v = with c { W { b: new[c.alloc] P { x: 2 } } };
        let b = c;
        destroy w; destroy a; pr.abort()
    };
    1
}
