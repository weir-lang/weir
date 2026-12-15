// corpus.md §5.K.168 R-loan-backing-lock-payload ❌ R-HandOut, R-Loan: a `with_lock` callback allocates through the mutex's arena payload, whose backing peeks exclusive `p`, while the function holds a borrow of `p`
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @16
// Decision 3625 (hole, found by review during the R-Envelope simplification attempt, decision 3620). The payload's marks reached the mutex as `backed` but not `backed_loans`, and its stand-in named only the payload's locals. Accepted at 0a22b32b.
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn g[p: Peek, l: Lock](m: &Mutex[Arena]) -> Int { let q = p.peek(); let n = l.with_lock(m, |c: &mut Arena| -> Int { let r = alloc_ref(*c, V { x: 1 }); r.x }); n +% *q }

fn main[al: Alloc, l: Lock]() -> Int { with p = P(1) { with t = Tr[al, p] { let m = mutex(arena[t]()); let n = g[p, l](&m); destroy m; n } } }
