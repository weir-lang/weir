// An effect reached through two parents brings its ops once, before its own.
effect Base { tail op base(n: Int) -> Int; }
effect Left : Base { tail op left(n: Int) -> Int; }
effect Right : Base { tail op right(n: Int) -> Int; }
effect Both : Left + Right { tail op both(n: Int) -> Int; }
handler All for Both {
    tail base(n: Int) { n +% 1 }
    tail left(n: Int) { n +% 10 }
    tail right(n: Int) { n +% 100 }
    tail both(n: Int) { n +% 1000 }
}
fn low[b: Base](n: Int) -> Int { b.base(n) }
fn side[r: Right](n: Int) -> Int { low[r](r.right(n)) }
fn main() -> Int { with b = All { b.both(b.left(side[b](0))) } }
