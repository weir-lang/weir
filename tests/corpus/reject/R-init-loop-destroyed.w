// corpus.md §5.W.8 R-init-loop-destroyed ❌ W-Move, R-Escape: a loop destroys what its body initialised, through `&out` and field by field: the next turn would initialise a destroyed local
// The loop's head kept the local unset as its entry left it (R-Init clause 3, decision 15985). A store of the whole value is accepted, as after any `destroy`.
//~ ERROR W-Move @11
//~ ERROR R-Escape @11
//~ ERROR W-Move @12
//~ ERROR W-Move @13
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct S: forget { x: Int }
fn init(p: &out S) -> Unit { p.x = 1 }
fn by_out() -> Unit { let o: S = uninit; for i in 0..2 { init(&mut o); destroy o } }
fn by_field() -> Unit { let o: S = uninit; for i in 0..2 { o.x = 1; destroy o } }
fn on_a_path(b: Bool) -> Unit { let o: S = uninit; if b { o = S { x: 1 }; destroy o } else { () }; init(&mut o) }
fn whole() -> Unit { let o: S = uninit; for i in 0..2 { o = S { x: i }; destroy o } }
fn main() -> Int { by_out(); by_field(); on_a_path(true); whole(); 1 }
