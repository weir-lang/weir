// corpus.md §5.K.207 R-guard-fact-glue-writes ❌ R-OverflowFact: the inner of two guards destroys `g`, whose glue zeroes `y.v`, by which the outer one divides
// A guard that only ends values runs their glue, which may write behind a handle, before the one around it runs (R-OnAbort clause 7).
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct Node: forget copy { v: Int }
struct G: destruct { p: Ref[home] Node } drop[] { let q = self.p; q.v = 0; }
fn main[al: Alloc]() -> Unit { let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); with t = Catch { if y.v == 1 { { let g = G { p: y }; { t.throw("x") } on_abort { destroy g }; destroy g } on_abort { let q = div_proved(10, y.v); () } } else { () } } }
