// corpus.md §5.K.208 A-spawn-pool-slot-freed-beside-another-arenas-cell ✅ what `gen_free` ends in the callee frees through a handler that writes the cell of arena `c`; the mutex handed beside it holds one of arena `a` (value 0)
// Found by breaking the self-hosted check: without what `owned_past` (together.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 0
struct K: forget copy { v: Int }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); Some<Arena>(a) }
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit;}
handler Exec(s: Slots[Unit, once]) for Tasks shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { if slot_next(self.s) { let k = slot_take(self.s); resume k(());} else {} ; slot_drop(self.s) }
}
struct SO: destruct { o: Option<Arena>, n: Int }
struct SY<T: forget>: forget { y: T, n: Int }
handler W11<r: region>[up: Alloc](y: &SY<Ref[r] K>) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { let y = self.y.y; y.v = 99; up.free(m) } tail resize(m: &mut Mem[_], l: Layout) {} }
fn use<r: region>[pa: Panic, lk: Lock, al: Alloc](o: &mut Pool, yy: &Mutex[Ref[r] K], og: Gen[o] SO) -> Int { let ya = lk.with_lock(yy, |h: &mut Ref[r] K| -> Ref[r] K { *h }); with t = Exec(slots[al]()) { t.yield_now(); let q = gen_free[pa](*o, og);}; 0}
fn main[al: Alloc, lk: Lock, pa: Panic]() -> Int {
  let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); let c = arena[al](); let yc = alloc_ref(c, K { v: 3 });
  let yys = SY<Ref[c] K> { y: yc, n: 1 }; with b = W11[al](&yys) { let ys = mutex<Ref[a] K>(y); let n0 = { let s = pool[al](); let sg = gen_new(s, SO { o: mk[b](), n: 1 }); let n = use[pa, lk, al](&mut s, &ys, sg); destroy s;}; 0}
}
