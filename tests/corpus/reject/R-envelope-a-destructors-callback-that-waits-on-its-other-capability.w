// corpus.md §5.K.208 R-envelope-a-destructors-callback-that-waits-on-its-other-capability ❌ R-Envelope: `o` runs its callback within no edges, and the destructor's closure waits on `d`; `destroy s` runs it again in `main`
// Found by breaking the self-hosted check: with a mutant of `of_glue` (origin.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Envelope @10
//~ ERROR R-Envelope @14
//~ UNCHECKED violation ambient
effect O { linear op o(f: fn() -> Int within edges {}) -> Int; }
effect I { linear op i() -> Int; }
handler HO for O shared { linear o(f: fn() -> Int within edges {}) cont k { let x = f(); resume k(x) } }
handler HI for I shared { linear i() cont k { resume k(3) } }
struct S: destruct { x: Int } drop[c: O shared, d: I] { let v = c.o(|| -> Int { d.i() }); }
fn main() -> Int {
    with a = HO { with b = HI {
        let s = S { x: 1 };
        destroy s;
        0
    } }
}
