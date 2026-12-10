// corpus.md §5.D.1 R-effect-op-owner-param-region ❌ W-Name, W-Type
// `tail op mk(a: Arena) -> Ref[a] P` names its owner parameter's region, but a perform does not instantiate it as a call does (R-Home clause 6): the clause renamed its parameter `b` and returned the handler's `Ref[b] P` field, which a region parameter spelled `a` matched by spelling (here `b`, which leaves a W-Type), which escaped the `with` past `destroy t` (decision 243; region-liveness monitor).
//~ ERROR W-Name @7
//~ ERROR W-Type @8
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Mk { tail op mk(a: Arena) -> Ref[a] P; }
handler H<b: region>(k: Ref[b] P) for Mk { tail mk(b: Arena) { self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let k = alloc_ref(t, P { x: 3 });
    let r = with m = H(k) { m.mk(arena[al]()) };
    destroy t;
    r.x
}
