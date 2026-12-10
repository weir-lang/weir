// corpus.md §5.K.34 R-name-variant-view-binder-cap ❌ W-Name, R-UnusedCap: a variant view's binder `al` is spelled like the capability `al`
// The binder of `[v](al)` is a value of `main`, which already binds `al` as a capability (W-Name). (kills `src/check/walk.rs:329:13: delete match arm ExprKind::VariantMatch{binder:Some((p, s)), ..} in binders_in_block`)
//~ ERROR R-UnusedCap @6
//~ ERROR W-Name @9
enum E: forget copy { A(Int), B(Int) }
fn main[al: Alloc]() -> Int {
    let x = A(1);
    comptime for v in variants<E>() {
        match &x { [v](al) => (), _ => () }
    };
    0
}
