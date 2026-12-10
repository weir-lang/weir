// corpus.md §5.K.6 A-home-owner-param-renamed ✅ R-Home

// A callee region named by an owner parameter is its argument's region, whatever either is called: `mid(q: &Arena, m: L[q])` passes
// `q` on to `pick(a: &Arena, l: L[a]) -> Ref[a] Int`, and `pick(&b, k)` takes `k` in `b` and returns `Ref[b] Int` (value 3).
//~ OUTCOME value 3
struct L: forget { to: Ref[home] Int }
fn pick(a: &Arena, l: L[a]) -> Ref[a] Int { l.to }
fn mid(q: &Arena, m: L[q]) -> Ref[q] Int { pick(q, m) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = L { to: alloc_ref(a, 1) };
    let k = L { to: alloc_ref(b, 2) };
    let ra = &a;
    let r = mid(ra, l);
    let s = pick(&b, k);
    *r +% *s
}
