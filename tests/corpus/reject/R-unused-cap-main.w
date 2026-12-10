// corpus.md §5.W.29 R-unused-cap-main ❌ R-UnusedCap clause 4: `main`'s root grant is judged too: a `Panic` it never uses is authority the program asks the root for and does not need
// Nothing calls `main`, so deleting the parameter changes no run; `al` is used by the `new` and the `destroy`.
//~ ERROR R-UnusedCap @5
struct P: forget { x: Int }
fn main[al: Alloc, p: Panic]() -> Int { let b = new[al] P { x: 4 }; let n = b.x; destroy[al] b; n }
//| fn main() -> Int with Panic {
//|     4
//| }
