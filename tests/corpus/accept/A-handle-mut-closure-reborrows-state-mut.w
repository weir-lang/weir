// corpus.md §5.S.2 A-handle-mut-closure-reborrows-state-mut ✅ value 3: R-handle-mut-closure-copies-state-mut's neighbour, the closure reborrowing `&*(*self.h).r` and only reading
// A reborrow `&*` of an `&mut` past a handle is a read (decision 82, K1; decision 7713): nothing is copied out.
//~ OUTCOME value 3
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect E { tail op go() -> Int; }
handler H(h: &Rc[heap] S2) for E { tail go() { run0(|| -> Unit { let q = &*(*self.h).r; let t = *q; }); *(*self.h).r } }
fn main[al: Alloc]() -> Int { let n = 3; let b = rc[al](S2 { r: &mut n }); let v = with c = H(&b) { c.go() }; destroy b; v }
