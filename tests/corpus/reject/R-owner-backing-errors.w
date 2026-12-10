// corpus.md §5.D.1 R-owner-backing-errors ❌ R-Escape, W-Arity, W-Cap, W-Name, W-Type, R-UnusedCap
// `arena` and `tracked_arena` require one backing `Alloc` capability (W-Arity, W-Cap); structs cannot declare region parameters and only `Alloc`/`Free` capabilities take a region index (W-Type); declared result origins and capability regions must resolve (W-Name, W-Type).
//~ ERROR R-Escape @22
//~ ERROR R-UnusedCap @20
//~ ERROR R-UnusedCap @21
//~ ERROR W-Arity @26
//~ ERROR W-Cap @27
//~ ERROR W-Name @18
//~ ERROR W-Name @21
//~ ERROR W-Name @22
//~ ERROR W-Name @23
//~ ERROR W-Type @16
//~ ERROR W-Type @20
//~ ERROR W-Type @24
//~ UNCHECKED ill-formed
struct BadReg<r: region>: forget { x: Int }
effect Log { tail op log(m: Str) -> Unit; }
fn bad_use<r: region>(x: r) -> Int { 0 }
struct Pair: forget { a: Int, b: Int }
fn bad_cap[l: Log[heap]]() -> Int { 0 }
fn bad_cap_reg[a: Alloc[nope]]() -> Int { 0 }
fn bad_orig_name(x: &Int) -> &{y} Int { x }
fn bad_orig_field(p: &Pair) -> &{p.c} Int { &p.a }
fn bad_orig_scalar(x: &Int) -> &{x.f} Int { x }
fn main[fr: Free]() -> Unit {
    let a = arena();
    let t = tracked_arena[fr]();
    destroy t
}
