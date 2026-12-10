// corpus.md §5.O.7 R-spawn-par-branch-child-suspends ❌ R-Par

// As A-spawn-par-branch-child-starts-inside with `kk` bound outside the branch, the `Nursery` child replaced by the plain call it was (the stack was a vehicle): the branch's `linear` op on `kk` suspends out of the branch, which R-Perform clause 1 charges to the perform inside it (R-Par clause 8; decision 472). Ambient monitor.
//~ ERROR R-Par @12
//~ UNCHECKED violation ambient
effect Y { linear op y() -> Unit; }
handler K for Y shared { linear y() cont k { resume k(()) } }
effect E { linear op run() -> Unit; }
handler C[th: Threads, kk: Y] for E shared cross {
    linear run() cont k {
        par[th] i in 0..1 {
            kk.y();
            with w = K { w.y() };
            ()
        };
        resume k(())
    }
}
fn main[th: Threads]() -> Int { with kk = K { with c = C[th, kk] { c.run() } }; 0 }
