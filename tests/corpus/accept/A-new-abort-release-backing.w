// corpus.md §5.K.60 A-new-abort-release-backing ✅ R-Owner: an aborting allocation destroys the value it allocates for where it aborts, and the release of the tracked arena that value holds runs the arena's backing's `free` there
// `Refuse`'s `alloc` aborts, so `new` destroys the `H` it allocates for (R-Edge clause 2, decision 451), whose field `t` holds an `Int`: its release gives a chunk back through `tr` (R-Owner clause 10). The check enters `t`'s backing at the `new`, as `destroy` enters it at the `destroy` (decisions 721, 722, 759, 841). Trace `free`.
//~ OUTCOME value 0
//~ TRACE free
handler Refuse for Alloc {
    fallible alloc(l: Layout) { abort(0) }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}

handler Tr[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) {
        event("free");
        up.free(m)
    }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}

struct H: destruct {
    t: Tracked[Int],
}

fn main[al: Alloc]() -> Int {
    with tr = Tr[al] {
        let t: Tracked[Int] = tracked_arena[tr]();
        let r = alloc_ref(t, 1);
        with a = Refuse {
            let b = new[a] H { t: t };
            destroy b;
            1
        }
    }
}
