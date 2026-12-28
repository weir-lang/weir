// corpus.md §5.G R-bound-fallible-clause-aborts-past-a-resume ❌ R-Bound: the body that `a` resumes may perform `go`, whose clause aborts by `q` past the `resume`, where `l` is held
//~ ERROR R-Bound @13
//~ UNCHECKED violation linear
effect Fail { fallible op fail() -> Unit; }
handler HF for Fail { fallible fail() { abort(()) } }
struct Lin: linear { n: Int }
fn eat(l: Lin) -> Unit { match l { Lin(n) => () } }
effect T { once op a() -> Unit; fallible op go() -> Unit; }
handler W[q: Fail, al: Alloc] for T {
    once a() cont k { let l = Lin { n: 1 }; resume k(()); eat(l) }
    fallible go() { q.fail() }
}
fn main[al: Alloc]() -> Int { with q = HF { with w = W[q, al] { w.a(); w.go() } }; 0 }
