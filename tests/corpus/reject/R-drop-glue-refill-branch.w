// corpus.md §5.B R-drop-glue-refill-branch ❌ W-ExplicitDrop: in drop glue, a store over a field moved on only one path drops the old value on the other; it was judged only where every path still owned the field, and the run stopped at explicit-drop
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct S: destruct { n: Str } drop { event(self.n) }
struct Q: destruct { a: S, k: Int }
drop {
    if self.k == 1 { let x = self.a; destroy x } else { () };
    // On the path `k == 0` the field is still there.
    self.a = S { n: "new" }
}
fn main() -> Unit { let q = Q { a: S { n: "a" }, k: 0 }; destroy q }
