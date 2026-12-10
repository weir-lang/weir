// corpus.md §5.K.34 R-reflect-binder-shadowed ❌ W-Name: `let f` inside `comptime for f` binds `f` as a value too; unchecked, `f.name` names no binder
// A field binder is in the type namespace, so `let f` binds the name twice in `main` (W-Name). Unchecked, `f.name` reads the innermost `f`, the value, which is no `comptime for` binder. (kills `src/check/walk.rs:328:13: delete match arm ExprKind::FieldLoop{var, var_span, ..} in binders_in_block` and `src/interp/env.rs:76:30: replace match guard *x == name with false in refl`)
//~ ERROR W-Name @8
//~ UNCHECKED ill-formed
struct Point: forget copy { x: Int, y: Int }
fn main() -> Unit {
    comptime for f in fields<Point>() {
        let f = 3;
        event(f.name);
    }
}
