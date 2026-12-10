// corpus.md §5.D.1 R-effect-op-region-unbound ❌ W-Name, W-Type
// An effect binds no region, so `tail op mk() -> Ref[a] P` names a region nothing binds: a handler's region parameter spelled `a` matched it by spelling (here `b`, which leaves a W-Type), and `m.mk()` had type `Ref[a] P`, a region no binder at the perform owns, which escaped the `with` past `destroy t` (decision 243; region-liveness monitor).
//~ ERROR W-Name @7
//~ ERROR W-Type @8
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Mk { tail op mk() -> Ref[a] P; }
handler H<b: region>(k: Ref[b] P) for Mk { tail mk() { self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.mk() };
    destroy t;
    r.x
}
