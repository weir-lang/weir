// corpus.md §5.K.168 R-loan-backing-lock-payload-inner-borrow ❌ R-HandOut, R-Loan: a `with_lock` callback takes a borrow of exclusive `p` and allocates through the mutex's arena payload, whose backing peeks `p`, while that borrow is held
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @16
// Decision 3625 (mutation pass, decision 3629). The loan the callback's body holds where the payload's backing runs reaches the mutex's referent (`Marks::backed_loans`), for the caller that supplies the arena.
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }

fn f[p: Peek, l: Lock](m: &Mutex[Arena]) -> Int { l.with_lock(m, |c: &mut Arena| -> Int { let q = p.peek(); let r = alloc_ref(*c, V { x: 1 }); r.x +% *q }) }
fn main[al: Alloc, l: Lock]() -> Int { with p = P(1) { with t = Tr[al, p] { let m = mutex(arena[t]()); let n = f[p, l](&m); destroy m; n } } }
