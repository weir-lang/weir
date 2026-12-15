// corpus.md §5.K.4 R-generic-destroy-backing-loan ❌ R-HandOut, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan
// A generic unit destroys a value of its type parameter `T`, which this code instantiates with a pool over `t`, whose `free` performs on `p`, while `r` borrows `p`'s state: `kill<Pool>` destroys its argument, `pass<Pool>` hands it to `kill<T>`, `kill_w<Pool>` destroys a `W<T>` holding it, and the `finally` of `K<Pool>` destroys its state's `T` or hands it to `kill<T>` (`Kp`). The callee's summary says it destroys values of `T` (`destroys`): a call enters the backings of each argument whose declared type names one; a handler's `finally` that destroys a value of a type parameter enters the backing of what its state holds (decision 715). Receiver-loan monitor.
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @24
//~ ERROR R-Loan @25
//~ ERROR R-Loan @26
//~ ERROR R-Loan @27
//~ ERROR R-Loan @28
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
struct W<T: destruct>: destruct { v: T }
fn kill<T: destruct>(x: T) -> Unit { destroy x }
fn pass<T: destruct>(x: T) -> Unit { kill<T>(x) }
fn kill_w<T: destruct>(w: W<T>) -> Unit { destroy w }
handler K<T: destruct portable>(x: T) for E { tail e() { () } finally { let n = self.x; destroy n } }
handler Kp<T: destruct portable>(x: T) for E { tail e() { () } finally { let n = self.x; kill<T>(n) } }
fn direct[al: Alloc]() -> Int { with p = P(1) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let r = p.peek(); kill<Pool>(q); *r } } }
fn passed[al: Alloc]() -> Int { with p = P(1) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let r = p.peek(); pass<Pool>(q); *r } } }
fn holder[al: Alloc]() -> Int { with p = P(1) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let r = p.peek(); kill_w<Pool>(W<Pool> { v: q }); *r } } }
fn state[al: Alloc]() -> Int { with p = P(1) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let r = p.peek(); let v = with k = K<Pool>(q) { k.e(); 1 }; *r +% v } } }
fn state_passed[al: Alloc]() -> Int { with p = P(1) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let r = p.peek(); let v = with k = Kp<Pool>(q) { k.e(); 1 }; *r +% v } } }
fn main[al: Alloc]() -> Int { direct[al]() +% passed[al]() +% holder[al]() +% state[al]() +% state_passed[al]() }
