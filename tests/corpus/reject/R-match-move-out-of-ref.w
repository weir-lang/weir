// corpus.md §5.T R-match-move-out-of-ref ❌ W-Move
//~ ERROR W-Move @10
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
enum E: forget { A(N), B }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, A(N { x: 5 }));
    let x = match *r { A(n) => n.x, B => 0 };
    match *r { A(n) => x +% n.x, B => x }
}
