// corpus.md §5.K.203 R-canon-held-twice-frame-cycle ❌ R-Canon: a second `with canon` of a trait inside a `held` closure is no frame-graph edge either, so `step` is on no frame cycle
// (kills `src/check/index.rs:2963:63: replace && with || in call_graph`; decision 6230) Both installations of `Sp<Int>` sit in closures `spawn`'s `held` parameter receives, so neither is an edge of R-FrameAlloc's frame graph (clause 5): `step` → `SpInt` → `helper` → `step` is a cycle of the divergence graph only, and `helper`'s suspending call of `step` takes no frame. `SpInt` reaches a scheduling point outside its trait bound (R-Canon clause 3), the one error. The mutant listed the second installation's handlers in the frame graph, adding R-FrameAlloc at `helper`'s call (line 10). Static only.
//~ ERROR R-Canon @9
// --- shared setup ---
effect Ex2 { once op run(u: Int) -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Sink for Ex2 { once run(u: Int) cont k { resume k(()) } tail spawn(f: fn() -> Unit) { () } }
effect Sp<Self_> { tail op go(__self: &Self_) -> Unit; }
handler SpInt for Sp<Int> { tail go(__self: &Int) { helper() } }
canon Sp<Int> = SpInt;
fn helper() -> Unit { with ex = Sink() { step[ex](0) } }
fn step[r: Ex2](i: Int) -> Unit {
    r.run(i);
    r.spawn(|| -> Unit { let x = 1; with h = canon Sp<Int> { h.go(&x) } });
    r.spawn(|| -> Unit { let y = 2; with h = canon Sp<Int> { h.go(&y) } })
}
fn main() -> Int { helper(); 0 }
