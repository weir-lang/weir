// W-Hole's notes of a Core W file keep Core W's spellings (tests/cli.rs): `weir check
// tests/cli/hole_core.w` prints exactly `hole_core.check`.
effect Show<S> {
    tail op show(x: &S) -> Int row {};
}

fn f<r: region, T>[h: Alloc, c: Alloc[r], s: Show<T>, t: Throw<Box[_] Int>](x: Int) -> Box[r] Int {
    let a: Box[_] Int = new[h] (x);
    let b: Box[r] Int = new[c] (x) on_abort {
        destroy a;
    };
    let out = ?boxed: Box[r] Int;
    destroy b;
    destroy a;
    out
}

fn main() -> Int { 0 }
