// corpus.md §5.T R-match-move-out-of-field ❌ W-Move
//~ ERROR W-Move @10
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
struct S: forget { e: E }
fn main() -> Int {
    let s = S { e: Full(N { x: 4 }) };
    let v = match s.e { Full(n) => n.x, Empty => 0 };
    match s.e { Full(n) => v +% n.x, Empty => v }
}
