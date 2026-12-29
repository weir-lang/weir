// corpus.md §5.B R-drop-glue-refill-loop ❌ W-ExplicitDrop: drop glue that moves a field out before a loop and stores to it in the loop, on every path or on one, leaves the first store's value to the second; of a local the same is refused
//~ ERROR W-ExplicitDrop @10
//~ ERROR W-ExplicitDrop @15
//~ UNCHECKED violation explicit-drop
struct S: destruct { n: Str } drop { event(self.n) }
struct Q: destruct { a: S, k: Int }
drop {
    let x = self.a;
    destroy x;
    for i in 0..self.k { self.a = S { n: "new" } }
}
struct P: destruct { a: S, k: Int } drop {
    let x = self.a;
    destroy x;
    for i in 0..self.k { if i < 5 { self.a = S { n: "new" } } else { () } }
}
fn main() -> Unit {
    let q = Q { a: S { n: "a" }, k: 3 };
    destroy q;
    let p = P { a: S { n: "a" }, k: 3 };
    destroy p
}
