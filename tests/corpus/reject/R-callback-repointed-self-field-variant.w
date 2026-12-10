// corpus.md §5.K.70 R-callback-repointed-self-field-variant ❌ R-Escape: R-spawn-repointed-referent-variant through a handler field and a callback: `c` writes `*self.q`, then writes through `r`, re-pointed into `*self.q`'s payload after `c` was made
// What `self`'s fields borrow is one storage node of any type, so it holds a shape for every route that asks (R-ShapeStable clause 3, decision 757): the re-point gives `r` its variant node, which the body's `*self.q = Empty` retires, as for a parameter's referent. Before, the re-point route alone typed that node as `Unit` and gave it none, so only the call site's `argument 1` reported it. Shape monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Escape @19
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
effect G { tail op go() -> Int; }
fn call(f: fn() -> Unit) -> Int { f(); 0 }
handler H(mut q: &mut E) for G {
    tail go() {
        let d = N { x: 0 };
        let r = &mut d.x;
        let c = || -> Unit {
            *self.q = Empty;
            *r = 0;
        };
        match &mut *self.q { Full(p) => { r = &mut p.x; () }, Empty => () };
        call(c)
    }
}
fn main() -> Int {
    let e = Full(N { x: 1 });
    with h = H(&mut e) { h.go() }
}
