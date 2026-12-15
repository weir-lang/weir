// corpus.md §5.K.203 R-loan-backing-closure-calls-carried ❌ R-HandOut, R-Loan clause 12 × R-Unseen clause 1: a closure that calls a closure carrying the stand-in for an arena's unseen backing, under a callee holding a borrow of `p` across its callback
// `g` uses the arena `x` `outer` was handed, so it carries the stand-in for `x`'s backing (`Tr`'s clauses enter `p`). The second closure only names `g`, and hands it to `h`, which holds `p.peek()`'s borrow while `g` runs: inside that closure the captured `g` still reaches the stand-in (`NodeFacts::captured` carries the stand-ins in), so `outer` records the loan for its caller, R-Loan at `main`'s call. Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @18
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn h[p: Peek](g: fn() -> Int) -> Int { let q = p.peek(); let n = g(); n +% *q }
fn id(g: fn() -> Int) -> Int { g() }
fn outer[p: Peek](x: Arena) -> Int { let g = || -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }; let n = id(|| -> Int { h[p](g) }); destroy x; n }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] { outer[p](arena[t]()) } }
}
