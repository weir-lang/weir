// corpus.md §5.P.2 R-state-owner-backing-after-migrate ❌ R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// A handler's state holds a pool over the exclusive `Tr`, and code of the handler uses it after a point that may move the task: its `finally` moves it out, waits on `WorkStealing` and destroys it (the fuzzer's shape, `Kp`), allocates through the field after `hop()` (`Ku`), hands it to a callee after `hop()` (`Kc`), calls after `hop()` a closure that allocates through it (`Kl`), waits on some paths only (`Ki`), or holds a type parameter's value the `with` instantiates with the pool (`Kg`). Each use enters `t` on the thread the task moved to, and nothing names `t` after the `with`. The handler's facts say it holds an owner in its state across a migration (`backs_held`), and each `with` holds the constructor argument as a call holds a held owner parameter's argument, whose backing may not move (decision 714). Migration monitor.
//~ ERROR R-Bound @25
//~ UNCHECKED violation migration
effect E { tail op e() -> Unit; }
handler Tr[up: Alloc](tag: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn consume(q: Pool) -> Unit { destroy q }
handler Kp[mv: Io](nodes: Pool[_;]) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; shield { mv.readable() }; destroy n } }
handler Ku[mv: Io](nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { hop[mv](); let g = gen_new(self.nodes, 6); let n = self.nodes; destroy n } }
handler Kc[mv: Io](nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; hop[mv](); consume(n) } }
handler Kl[mv: Io](nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let f = || -> Unit { let g = gen_new(self.nodes, 6); () }; hop[mv](); f(); let n = self.nodes; destroy n } }
handler Ki[mv: Io](nodes: Pool) for E { tail e() { let g = gen_new(self.nodes, 5); () } finally { let n = self.nodes; if coin() { hop[mv]() } else { () }; destroy n } }
handler Kg<T: destruct portable>[mv: Io](x: T) for E { tail e() { () } finally { let n = self.x; hop[mv](); destroy n } }
fn moved_out[al: Alloc, mv: Io]() -> Int { with t = Tr[al](0) { with k = Kp[mv](pool[t]()) { k.e(); 1 } } }
fn field_use[al: Alloc, mv: Io]() -> Int { with t = Tr[al](0) { with k = Ku[mv](pool[t]()) { k.e(); 1 } } }
fn callee[al: Alloc, mv: Io]() -> Int { with t = Tr[al](0) { with k = Kc[mv](pool[t]()) { k.e(); 1 } } }
fn closure[al: Alloc, mv: Io]() -> Int { with t = Tr[al](0) { with k = Kl[mv](pool[t]()) { k.e(); 1 } } }
fn some_paths[al: Alloc, mv: Io]() -> Int { with t = Tr[al](0) { with k = Ki[mv](pool[t]()) { k.e(); 1 } } }
fn tparam[al: Alloc, mv: Io]() -> Int { with t = Tr[al](0) { let q = pool[t](); let g = gen_new(q, 5); with k = Kg<Pool>[mv](q) { k.e(); 1 } } }
fn main[al: Alloc]() -> Int { with mv = WorkStealing { moved_out[al, mv]() +% field_use[al, mv]() +% callee[al, mv]() +% closure[al, mv]() +% some_paths[al, mv]() +% tparam[al, mv]() } }
