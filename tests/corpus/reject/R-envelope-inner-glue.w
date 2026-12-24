// corpus.md §5.J R-envelope-inner-glue ❌ R-Envelope: drop glue hands an op of `c` a callback suspending on `d`, and the destruction supplies `d` from inside `c`'s `with` (decision 16150)
// The glue records `c.o` with `d`, and the `destroy` supplies them (clause 14). `linear` is the kind glue admits, whose clause runs at the delimiter as a `once` op's does.
//~ ERROR R-Envelope @13
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { linear op o(f: fn() -> Int within edges {S}) -> Int; }
effect I { linear op i() -> Int; }
handler HO for O shared { linear o(f: fn() -> Int within edges {S}) cont k { let x = f(); resume k(x) } }
handler HI for I shared { linear i() cont k { resume k(3) } }
struct S: destruct { x: Int } drop[c: O shared, d: I] { let v = c.o(|| -> Int { d.i() }); }
fn main() -> Int { with a = HO { with b = HI {
    let s = S { x: 1 };
    destroy[a, b] s;
    0
} } }
