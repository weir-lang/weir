// corpus.md §5.K.60 A-new-abort-clause-destroy-release-backing ✅ R-Owner: an allocation whose clause destroys its `Layout` and aborts destroys the value it allocates for at the allocation, not at the clause's last `destroy`
// A-new-abort-release-backing with `Refuse`'s `alloc` destroying `l` before `abort(0)`: the unwind leaves the clause, and `new` destroys the `H` it allocates for at the `new` (R-Edge clause 11), where the check enters `t`'s backing (decision 841). The interpreter ran that destruction at the last point the clause had run, the `destroy l`, and the control-conformance oracle read the backing's `free` there (decision 843). Trace `free`.
//~ OUTCOME value 0
//~ TRACE free
handler Refuse for Alloc {
    fallible alloc(l: Layout) {
        destroy l;
        abort(0)
    }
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
