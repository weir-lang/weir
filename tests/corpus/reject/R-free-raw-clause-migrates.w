// corpus.md §5.K.153 R-free-raw-clause-migrates ❌ R-AllocNoSuspend, R-Bound: a `Free` handler whose `free` clause migrates the task: `free_raw` through it is a migration point, so a non-portable `Rc` held across it is R-Migrate there Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// (kills `src/check/raw.rs:440:13: delete match arm RawOp::FreeRaw in Checker<'p>::region_cap_eff`) `free_raw` enters its capability's `free` (`region_cap_eff`); under the mutant it enters `resize`, whose clause this `Free` handler has none of, so the site no longer migrates and only the clause's R-AllocNoSuspend is left. Unchecked, `*r` runs on the thread `free` moved the task to (migration monitor).
//~ ERROR R-AllocNoSuspend @7
//~ ERROR R-Bound @12
//~ UNCHECKED violation migration
handler H[up: Free, mv: Io] for Free region up shared {
    tail free(m: Mem[_]) { shield { mv.readable() }; up.free(m) }
}
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let p = alloc_raw<Int>[al](1usize);
    let r = rc[al](1);
    with h = H[fr, mv] {
        unsafe { free_raw[h](p, 1usize) };
        let v = *r;
        destroy r;
        v
    }
} }
