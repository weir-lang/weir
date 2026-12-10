// corpus.md §5.D.1 A-handler-region-param-with-site-owner ✅ W-Type
// `H<r: region>`'s field `k: Ref[r] P` names `H`'s binder in its `finally`, never the owner `r` in scope at the `with`. Before decision 241 the `with`'s check of `finally` resolved the field's `r` to that owner (`expected Ref[t] P, found Ref[r] P`).
//~ OUTCOME value 3
//~ TRACE three
struct P: forget { x: Int }
effect Rd { tail op read() -> Int; }
handler H<r: region>(k: Ref[r] P) for Rd {
    tail read() { self.k.x }
    finally { let w: Ref[r] P = self.k; if w.x == 3 { event("three") } else { event("other") } }
}
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = arena[al]();
    let v = with m = H(alloc_ref(t, P { x: 3 })) { m.read() };
    destroy r;
    v
}
