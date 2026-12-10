// corpus.md §5.D.1 R-effect-op-home-region ❌ W-Name
// `home` is bound only where `self` lives in it (a homed struct's drop glue): `N`'s glue handed its `Ref[home] Leaf` to an op whose signature spelled `home` too, and the handler kept it in a field typed `Ref[home]` past `destroy t` (decision 243; region-liveness monitor).
//~ ERROR W-Name @9
//~ ERROR W-Name @10
//~ ERROR W-Name @11
//~ ERROR W-Name @16
//~ UNCHECKED violation region-liveness
struct Leaf: forget { v: Int }
effect Put { tail op put(x: Ref[home] Leaf) -> Unit; tail op get() -> Int; }
handler H(mut k: Option<Ref[home] Leaf>) for Put {
    tail put(x: Ref[home] Leaf) { self.k = Some<Ref[home] Leaf>(x) }
    tail get() { match &self.k { Some(r) => r.v, None => 0 } }
}
struct N: destruct { t: Ref[home] Leaf } drop[p: Put] { p.put(self.t) }
fn main[al: Alloc]() -> Int {
    with p = H(None<Ref[home] Leaf>()) {
        { let t = arena[al](); let a = alloc_ref(t, Leaf { v: 1 }); let n = N { t: a }; destroy[p] n; destroy t };
        p.get()
    }
}
