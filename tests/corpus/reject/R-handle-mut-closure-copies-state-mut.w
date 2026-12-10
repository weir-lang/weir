// corpus.md §5.S.2 R-handle-mut-closure-copies-state-mut ❌ W-Type: a closure handed on in a clause copies the `&mut` out of the payload of the `Rc` its state holds, `q = (*self.h).r`, and writes through the copy; the clause reads through `self.h` after (WriteHunt finding 3)
// Copying an `&mut` out of storage reached past a handle is W-Type (decision 82, K1; decision 7713), at the copy. Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-closure-reborrows-state-mut.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect E { tail op go() -> Int; }
handler H(h: &Rc[heap] S2) for E { tail go() { run0(|| -> Unit { let q = (*self.h).r; *q = 5; }); *(*self.h).r } }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = with c = H(&b) { c.go() }; destroy b; v }
