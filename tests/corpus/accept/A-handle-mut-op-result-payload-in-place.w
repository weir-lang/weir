// corpus.md §5.S.2 A-handle-mut-op-result-payload-in-place ✅ value 5: R-handle-mut-op-result-capability-param with the `Int` in the payload, written in place through the op result, `(*r).v = 5`
// A handle's payload is written in place through any copy (decision 82; decision 7713).
//~ OUTCOME value 5
struct S2: forget { v: Int }
effect G { tail op get() -> &Rc[heap] S2; }
handler H(h: &Rc[heap] S2) for G { tail get() { self.h } }
fn f[c: G]() -> Int { let r = c.get(); (*r).v = 5; (*r).v }
fn main[al: Alloc]() -> Int { let b = rc[al](S2 { v: 0 }); let v = with c = H(&b) { f[c]() }; destroy b; v }
