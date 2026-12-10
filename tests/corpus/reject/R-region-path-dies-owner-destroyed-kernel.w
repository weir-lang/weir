// corpus.md §5.K.68 R-region-path-dies-owner-destroyed-kernel ❌ W-ExplicitDrop, R-Escape: `t.throw(…)` ends the path with `b: Box[o] R` still owed after `o2`, its region's owner, was destroyed
// Where a path dies at a value of type `!`, each local still owned and owed whose type names a region whose binder ended on the path is an R-Escape there (`path_dies`, decision 3569): no scope end will judge it.
//~ ERROR W-ExplicitDrop @11
//~ ERROR R-Escape @11
struct R: destruct { f0: Int }
fn main[rt4: Alloc, t: Throw]() -> Int {
    let o = arena[rt4]();
    let b = with o { new[o.alloc] R { f0: 3 } };
    let o2 = o;
    destroy o2;
    t.throw("stop")
}
