// corpus.md §5.K.63 A-resume-hands-owner-backing ✅ R-Owner: `finally` makes a tracked arena and resumes the body with it, which allocates through it: the backing is entered at the `resume`
// The resumed body runs at the `resume`, under the `finally` whose activation made the owner and sees its backing (`al`), so the check enters that backing there, as for a callback handed an owner (R-Owner clause 9, decision 731). At 2eb2ea8a the check entered none, and `weir explore --conform` found the body's `alloc_ref` running the backing's clause for that activation unconformed (WEIR_MUT_SEED=727 mutant 693767 of A-tracked-cont-wider, `consume-insert@forget > splice-stmt`; no monitor).
//~ OUTCOME value ()
effect Fs {
    tail op close(fd: Int) -> Unit;
}

handler FsLog for Fs {
    tail close(fd: Int) { event("close") }
}

struct File: destruct {
    fd: Int,
} drop[fs: Fs] { fs.close(self.fd) }

effect Get {
    once op get() -> Tracked[File];
}

handler Later[al: Alloc](mut q: Queue[Tracked, once]) for Get {
    once get() cont k { push(self.q, k) }
    finally {
        let k = pop(self.q);
        let u = tracked_arena[al]();
        resume k(u);
        drop_empty(self.q)
    }
}

fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        with g = Later[al](queue()) {
            let t = g.get();
            let x = alloc_ref(t, P { x: 1 });
            destroy t
        }
    }
}

struct P: forget {
    x: Int,
}
