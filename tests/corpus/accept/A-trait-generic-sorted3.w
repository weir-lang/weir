// corpus.md §5.W.17 A-trait-generic-sorted3 ✅ R-Loan, R-Escape: a generic function calls a trait op twice on overlapping borrowed arguments (Expressiveness probe i15_trait_generic)
// `sorted3<T>[l: Less<T>]` performs `l.less(a, b)` then `l.less(b, c)` through a capability parameter, whose handler is unknown. `less` declares no `keep` parameter and returns `Bool`, so neither perform stores an argument or lends state: `b` stays unborrowed by `l` (R-HandOut clause 4; formerly R-Loan at the second perform, decision 647). Value 11.
//~ OUTCOME value 11
effect Less<Self_> { tail op less(__self: &Self_, other: &Self_) -> Bool; }
struct P: forget copy { k: Int }
handler LessP for Less<P> { tail less(__self: &P, other: &P) { __self.k < other.k } }
canon Less<P> = LessP;
fn smaller<T>[l: Less<T>](a: &T, b: &T) -> Bool { l.less(a, b) }
fn sorted3<T>[l: Less<T>](a: &T, b: &T, c: &T) -> Bool { if l.less(a, b) { l.less(b, c) } else { false } }
fn main() -> Int {
    let x = P { k: 1 };
    let y = P { k: 2 };
    let z = P { k: 3 };
    let r = if with h = canon Less<P> { smaller<P>[h](&x, &y) } { 1 } else { 0 };
    if with h = canon Less<P> { sorted3<P>[h](&x, &y, &z) } { r +% 10 } else { r }
}
//| trait Less { fn less(&self, other: &Self) -> Bool; }
//| struct P: copy { k: Int }
//| impl Less for P { fn less(&self, other: &P) -> Bool { self.k < other.k } }
//| fn smaller<T: Less>(a: &T, b: &T) -> Bool { a.less(b) }
//| fn sorted3<T: Less>(a: &T, b: &T, c: &T) -> Bool { a.less(b) && b.less(c) }
