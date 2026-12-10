// corpus.md §5.K.201 R-fieldloop-binder-shadows-region-param ❌ W-Name: a field binder named like a region parameter is a type inside its loop, reported once at the binder
// `f` names `each`'s region parameter and the loop's field binder (W-Name at the binder); inside the loop `None<f>` is the binder's type: the name index finds the region parameter first, and the scan of the type parameters finds the binder, so no second W-Name. (kills `src/check/mod.rs:1169:21: replace && with || in Checker<'p>::check_ty_wf_walk`: a name whose first parameter is no type's would be unknown, a W-Name at `None<f>` too)
//~ ERROR W-Name @6
struct Point: forget copy { x: Int, y: Int }
fn each<T: reflect struct, f: region>() -> Unit {
    comptime for f in fields<T>() {
        let o = None<f>;
        destroy o;
    }
}
fn main() -> Unit {
    each<Point>()
}
