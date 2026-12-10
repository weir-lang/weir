// corpus.md §5.K.52 A-par-arena-backing-clause-atomic ✅ R-Par: an arena refilled from a user allocator whose clause stores an atomic, in each of two `par` branches; the store inside each nested run is a scheduling point, so the two runs interleave
// (killed `replace > with < in M<'a, 'p, 't>::yield_point` before decision 3993, when a preemption inside the nested run switched stacks under it.) Since decision 10840 `weir explore` preempts there, the other branch running while the clause is open on its own thread's stack (decision 11410): 5 paths, every one value 1, which tests/cli/mut_gate.rs `preemption_inside_a_nested_allocator_run` counts.
//~ EVERY value 1
handler Up[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { let z = atomic(0); atomic_store(&z, 1, Relaxed); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail run() {
        par[th] i in 0..2 {
            with u = Up[al] {
                let a = arena[u]();
                let r = alloc_ref(a, 3);
                ()
            }
        };
        1
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.run() } }
