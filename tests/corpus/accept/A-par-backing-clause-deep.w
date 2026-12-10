// corpus.md §5.K.52 A-par-backing-clause-deep ✅ R-Par: a `shared cross` backing whose `alloc` clause runs a `par`, its branches deeper than the refill's nested run; the run ends only on its own thread at its base
// The arena's refill runs `Bk`'s `alloc` above a `K::Nested` frame (decision 11410); branch 0 ends first and the scheduler hands over to branch 1 on its own stack, whose recursion passes the refill's depth. Before decision 3993 the nested loop stopped at that depth on whichever thread ran and the run ended ill-formed (`an allocator clause left its call other than by returning`); value 7.
//~ EVERY value 7
fn deep(n: Int) -> Int { if n == 0 { 0 } else { deep(n -% 1) +% 1 } }
handler Bk[up: Alloc, th: Threads] for Alloc region up shared cross {
  tail alloc(l: Layout) { par[th] i in 0..2 { let x = deep(40); () }; up.alloc(l) }
  tail free(p: Mem[_]) { up.free(p) }
  tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
struct V: forget { x: Int }
fn main[al: Alloc, th: Threads]() -> Int { with b = Bk[al, th] { let a = arena[b](); let r = alloc_ref(a, V { x: 1 }); 7 } }
