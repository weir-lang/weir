// corpus.md §5.K.80 R-shape-cap-state-result-payload ❌ R-HandOut, R-ShapeStable: a function's result may not borrow into a payload of a capability parameter's state
// Kills `src/check/places.rs:927:13: delete match arm LocalKind::SelfState | LocalKind::State | LocalKind::Frame in Checker<'p>::variant_storage`. `g.peek()` borrows `g`'s state, a `State` node with no type; `p`, a payload binder of it, depends on that node's variant node only because handler state always may hold a shape (R-ShapeStable clause 3). The result reaches it, and no write in the caller would end it (clause 6; `g` is no borrow parameter, so the exception does not apply). Without the arm `p` took no variant node and `pick` was accepted. Inside a clause the same borrow also reaches `*self` (a Δ_inst state depends on it), whose variant node the `Referent` arm keeps.
//~ ERROR R-HandOut @8
//~ ERROR R-ShapeStable @10
enum Opt: forget copy { Full(Int), Empty }
effect G { tail op peek() -> &Opt; tail op zero() -> &Int; tail op clear() -> Unit; }
handler GH(mut e: Opt, z: Int) for G {
    tail peek() { &self.e } tail zero() { &self.z } tail clear() { self.e = Empty }
}
fn pick[g: G]() -> &Int { let o = g.peek(); match &*o { Full(p) => p, Empty => g.zero() } }
fn main() -> Int {
    with g = GH(Full(4), 0) { let r = pick[g](); *r }
}
