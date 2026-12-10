// corpus.md §5.K.52 A-par-backing-clause-interleaved ✅ R-Par: two `par` branches each refill an arena from a backing whose `alloc` clause runs a `par`, so their nested runs interleave
// Each refill runs `Bk`'s `alloc` above a `K::Nested` frame on its own thread's stack, and its inner `par` hands over to other threads, among them the other outer branch, which starts its own refill meanwhile. Before decision 3993 a nested loop stopped at its depth on the wrong thread and the run ended ill-formed; from 3993 to 11410 the second loop sat above the first on the Rust stack and a thread back at the base of the buried run waited (`NestedDone`). Every schedule gives value 7.
//~ EVERY value 7
fn deep(n: Int) -> Int { if n == 0 { 0 } else { deep(n -% 1) +% 1 } }
handler Bk[up: Alloc, th: Threads] for Alloc region up shared cross {
  tail alloc(l: Layout) { par[th] i in 0..2 { let x = deep(5); () }; up.alloc(l) }
  tail free(p: Mem[_]) { up.free(p) }
  tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail run() {
        par[th] j in 0..2 {
            with b = Bk[al, th] {
                let a = arena[b]();
                let r = alloc_ref(a, 3);
                ()
            }
        };
        7
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.run() } }
