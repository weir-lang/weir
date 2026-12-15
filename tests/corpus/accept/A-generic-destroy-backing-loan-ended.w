// corpus.md §5.K.4 A-generic-destroy-backing-loan-ended ✅
// As R-generic-destroy-backing-loan with each loan read before the destroying call or `with` ends, plus `kill<Int>` while `r` is live (its argument holds no owner) and a perform on `K<Pool>` while `r` is live, which only its `finally` destroys the pool in: the clauses of `K` destroy nothing, so entering the instance enters no backing (decision 715). Value 7.
//~ OUTCOME value 7
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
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
fn direct[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let y = { let r = p.peek(); *r }; kill<Pool>(q); y } } }
fn passed[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let y = { let r = p.peek(); *r }; pass<Pool>(q); y } } }
fn holder[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let y = { let r = p.peek(); *r }; kill_w<Pool>(W<Pool> { v: q }); y } } }
fn state[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let y = { let r = p.peek(); *r }; let v = with k = K<Pool>(q) { k.e(); 0 }; y +% v } } }
fn state_passed[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let y = { let r = p.peek(); *r }; let v = with k = Kp<Pool>(q) { k.e(); 0 }; y +% v } } }
fn int_arg[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let r = p.peek(); kill<Int>(3); *r } } }
fn perform_live[al: Alloc]() -> Int { with p = P(1, 0) { with t = Tr[al, p] { let q = pool[t](); let g = gen_new(q, 5); let v = with k = K<Pool>(q) { let r = p.peek(); k.e(); *r }; v } } }
fn main[al: Alloc]() -> Int { direct[al]() +% passed[al]() +% holder[al]() +% state[al]() +% state_passed[al]() +% int_arg[al]() +% perform_live[al]() }
