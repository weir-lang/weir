// corpus.md §5.S.2 R-handle-mut-op-result-capability-param ❌ W-Type, R-Spawn: `r = c.get()`, an `&Rc[heap] S2` op result of a capability parameter whose clauses `f` does not know, is written through its payload's `&mut` and read after (WriteHunt finding 4)
// The write dereferences an `&mut` past the handle: W-Type (decision 82, K1; decision 7713), whatever the clause that lent `r`. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-op-result-payload-in-place. R-Spawn: `c`'s op result does not name `heap`, which `f` writes, and `c` is installed over `&b` (R-Spawn clause 25).
//~ ERROR W-Type @9
//~ ERROR R-Spawn @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect G { tail op get() -> &Rc[heap] S2; }
handler H(h: &Rc[heap] S2) for G { tail get() { self.h } }
fn f[c: G]() -> Int { let r = c.get(); *(*r).r = 5; *(*r).r }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = with c = H(&b) { f[c]() }; destroy b; v }
