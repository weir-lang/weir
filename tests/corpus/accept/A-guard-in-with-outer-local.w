// corpus.md §5.Q A-guard-in-with-outer-local ✅ `struct L: linear {}`, `handler Give for Try { fallible get() { abort(0) } }`, `let r = L {}; let v = with t = Give { t.get() on_abort { () } }; discard r; v`

// The abort crosses the guard and ends at `t`'s `with`; `r`, bound outside that `with`, survives it (R-Edge per target), so weir accepts. Value 0. The class is new in W₂,
// where an abort may end short of the root. The proved checker (§9) rejected it until decision 799: it ran a guard in a view that owns only the guard's locals and let every
// crossing abort arrive with what that view left, so the abort owed nothing anywhere. Since decision 799 it runs the guard on the abort's own record, which keeps `r` owned, and
// asks R-Edge only down to `t`'s `with`, so it accepts too (outside `kw_check_sound` while `synOK` excludes guards in `with` bodies).
//~ OUTCOME value 0
struct L: linear {}
effect Try { fallible op get() -> Int; }
handler Give for Try { fallible get() { abort(0) } }
fn main() -> Int {
    let r = L {};
    let v = with t = Give { t.get() on_abort { () } };
    discard r;
    v
}
