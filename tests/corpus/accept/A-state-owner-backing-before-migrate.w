// corpus.md §5.P.2 A-state-owner-backing-before-migrate ✅
// As R-state-owner-backing-after-migrate with each use of the pool before the wait, or a backing the task may take along: the `finally` destroys the pool before `hop()` (`Kb`), or after it over the `shared` `Ts` (`Kp` over `s`), or after a same-thread `LocalExecutor` wait (`Kx`); a handler whose `finally` holds only its borrowed field across `hop()`, having destroyed the pool first, read as `self.r` (`Kr`) or through a deref, `*self.r` (`Kd`), and a type parameter instantiated with `Int` (`Kg`). Only a value read out of a field that may hold an owner carries the state's backings, and a read through a deref reaches borrowed storage only, so `Kr` and `Kd` hold no owner across their migration (decision 714). Value 6. (`Kd` kills `src/check/block.rs:513:27: replace && with || in Checker<'p>::self_backs_of` and `src/check/block.rs:534:41: replace && with || in Checker<'p>::read_origins`)
//~ OUTCOME value 6
effect E { tail op e() -> Unit; }
handler Tr[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Ts[up: Alloc] for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
handler Kb(nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; destroy n; hop() } }
handler Kp(nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; hop(); destroy n } }
handler Kx(nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; with io = LocalExecutor { io.readable() }; destroy n } }
handler Kr(nodes: Pool, r: &Int) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; destroy n; let x = self.r; hop(); let y = *x; () } }
handler Kd(nodes: Pool, r: &&Int) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; destroy n; let x = *self.r; hop(); let y = *x; () } }
handler Kg<T: destruct portable>(x: T) for E { tail e() { () } finally { let n = self.x; hop(); destroy n } }
fn before[al: Alloc]() -> Int { with t = Tr[al] { with k = Kb(pool[t]()) { k.e(); 1 } } }
fn shared_backing[al: Alloc]() -> Int { with s = Ts[al] { with k = Kp(pool[s]()) { k.e(); 1 } } }
fn same_thread[al: Alloc]() -> Int { with t = Tr[al] { with k = Kx(pool[t]()) { k.e(); 1 } } }
fn borrow_only[al: Alloc]() -> Int { let i = 3; with t = Tr[al] { with k = Kr(pool[t](), &i) { k.e(); 1 } } }
fn tparam_int() -> Int { with k = Kg<Int>(5) { k.e(); 1 } }
fn deref_borrow_only[al: Alloc]() -> Int { let i = 3; let ri = &i; with t = Tr[al] { with k = Kd(pool[t](), &ri) { k.e(); 1 } } }
fn main[al: Alloc]() -> Int { before[al]() +% shared_backing[al]() +% same_thread[al]() +% borrow_only[al]() +% deref_borrow_only[al]() +% tparam_int() }
