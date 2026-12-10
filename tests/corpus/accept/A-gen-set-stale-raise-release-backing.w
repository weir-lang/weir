// corpus.md §5.K.60 A-gen-set-stale-raise-release-backing ✅ R-Owner: a stale `gen_set` under a `raise` `Panic` destroys the tracked arena it was handed where it panics, and the arena's release runs its backing's `free` there
// `t` holds a `Node`, so its release gives a chunk back through `tr` (R-Owner clause 10). The stale `gen_set` owns `t` at its panic site and the unwind destroys it there (R-Edge clause 11, decision 759); the check enters `t`'s backing at the `gen_set`, as `destroy t` enters it at the `destroy` (decisions 721, 722, 841). Trace `free`, `caught`.
//~ OUTCOME value 0
//~ TRACE free, caught
handler CatchPanic for Panic {
    raise panic(m: Str) { event("caught") }
}

handler Tr[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) {
        event("free");
        up.free(m)
    }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}

struct Node: forget copy {
    v: Int,
}

fn main[al: Alloc, pr: Panic]() -> Int {
    with tr = Tr[al] {
        let p = pool[al]();
        let g: Gen[p] Tracked[] = gen_new(p, tracked_arena[al]());
        let g2 = g;
        let back = gen_free[pr](p, g);
        let t = tracked_arena[tr]();
        let r = alloc_ref(t, Node { v: 1 });
        with pn = CatchPanic {
            let old = gen_set[pn](g2, t);
            destroy old
        };
        destroy back;
        destroy p;
        0
    }
}
