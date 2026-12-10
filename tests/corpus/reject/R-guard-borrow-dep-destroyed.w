// corpus.md §5.L.3 R-guard-borrow-dep-destroyed ❌ R-Escape

// The guard reads through `r`, whose referent the guarded block destroys before it throws (object-liveness monitor). The guard reads through `r`, whose referent `y` the guarded block destroys before it throws.
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct Y: forget { n: Int }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Unit {
    with t = Catch {
        let y = Y { n: 1 };
        let r = &y;
        { destroy y; if coin() { t.throw("x") } else { () } } on_abort { let z = r.n; event("g") };
        ()
    }
}
//| let r = &y;
//| { destroy y; if coin() { t.throw("x") } else { () } } on_abort { let z = r.n; event("g") };
