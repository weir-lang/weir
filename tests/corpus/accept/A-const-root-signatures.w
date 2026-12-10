// corpus.md §5.W.16 A-const-root-signatures ✅ R-Comptime, R-Bound: an initialiser is checked under the compile-time root's signatures

// The compile-time root's `alloc` is `tail` and its `panic` `terminal`, so neither the second `new[Alloc]` nor the `unwrap` may abort past the live box `a` (W-ExplicitDrop); its handlers are `shared`, so `Alloc` satisfies `two`'s declared `a: Alloc shared` (R-Bound). Value 1 + 2 + 3 = 6.
// --- shared setup ---
struct P: forget { x: Int }
fn first(o: Option<Int>) -> Option<Int> { o }
fn two[a: Alloc shared]() -> Int { let q = new[a] P { x: 2 }; let n = q.x; destroy[a] q; n }
// --- case ---
//~ OUTCOME value 6
const X: Int = {
    let a = new[Alloc] P { x: 1 };
    let b = new[Alloc] P { x: two[Alloc]() };
    let n = unwrap<Int>[Panic](first(Some<Int>(a.x +% b.x)));
    destroy a;
    destroy b;
    n +% 3
};
fn main() -> Int { X }
