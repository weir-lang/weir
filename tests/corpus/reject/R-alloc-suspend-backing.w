// corpus.md §5.A R-alloc-suspend-backing ❌ R-AllocNoSuspend, R-Owner, R-ContCapture, W-Type

// An arena's backing `Bk` performs `h.y()`, handled by `K` outside the arena, in the `alloc` its refill runs; `K` answers the `with` with the continuation instead of resuming. The refill runs the clause to its value inside the built-in on a nested driver loop (`call_nested`), so the capture would cut through that loop's base; unchecked, the run ends ill-formed at the suspension (decision 3993). Before it, the stack shrank below the nested loop's depth and the interpreter panicked (`drive returns from an empty stack`).
//~ ERROR R-AllocNoSuspend @12
//~ ERROR R-ContCapture @10
//~ ERROR R-Owner @17
//~ ERROR W-Type @17
//~ UNCHECKED ill-formed
effect Y { linear op y() -> Unit; }
handler K for Y { linear y() cont k { k } }
handler Bk[up: Alloc, h: Y] for Alloc region up {
  fallible alloc(l: Layout) { h.y(); up.alloc(l) }
  tail free(p: Mem[_]) { up.free(p) }
  tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
struct V: forget { x: Int }
fn main[al: Alloc]() -> Int { with h = K { with b = Bk[al, h] { let a = arena[b](); let r = alloc_ref(a, V { x: 1 }); 0 } } }
