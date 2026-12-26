// corpus.md §5.K R-footprint-write-by-held-argument ❌ R-EntryFact × R-Footprint clause 2: `w` hands `s` on in a struct, whose field `set` writes: the call of `w` writes everything of `*s`
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
struct S: forget copy { a: Int, n: Int }
struct H: forget { h: &mut S }
fn need(n: Int) -> Int requires n < 4 { n }
fn set(h: H) -> Unit { h.h.n = 100 }
fn w(s: &mut S) -> Unit { set(H { h: &mut *s }) }
fn f(s: &mut S) -> Int {
    if s.n < 4 { w(&mut *s); need(s.n) } else { 0 }
}
fn main() -> Int { let s = S { a: 0, n: 0 }; f(&mut s) }
