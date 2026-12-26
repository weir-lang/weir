// corpus.md §5.K.207 R-guard-fact-finally-writes ❌ R-OverflowFact: the `finally` of a `with` that an abort crosses zeroes `y.v`, by which the guard around the `with` divides
// The exit of a `with` runs between the guards inside it and those around it (R-OnAbort clause 7), and writes what its `finally` does.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct Node: forget copy { v: Int }
effect Go { tail op go() -> Unit; }
handler F(p: Ref[_] Node) for Go { tail go() { () } finally { let q = self.p; q.v = 0; } }
fn main[al: Alloc]() -> Unit { let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); with t = Catch { { if y.v == 1 { with f = F(y) { f.go(); t.throw("x") } } else { () } } on_abort { let q = div_proved(10, y.v); () } } }
