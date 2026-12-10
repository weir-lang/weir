// corpus.md §5.K.14 R-conform-edge-site-masked ❌ R-AllocNoSuspend, R-Conform, R-Conform; Core W reports R-AllocNoSuspend, R-Bound, R-Conform

// An edge reported by its own rule (an allocator's S by R-AllocNoSuspend, a `terminal` clause's A) does not locate the R-Conform report of the remaining excess edges; the allocator has none left, so it has no R-Conform report. (kills `src/check/handlers.rs:929:26: replace && with || in Checker<'p>::check_clause`, `src/check/handlers.rs:930:26: replace && with || in Checker<'p>::check_clause`) Core W reports R-AllocNoSuspend, R-Bound, R-Conform (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. An edge reported by its own rule (an allocator's S edge by R-AllocNoSuspend, a `terminal` clause's A edge by R-Conform) is not among the excess edges whose first site locates the R-Conform report.
// Unchecked, `effect-row` fires where `p.park()` takes an S edge out of the `terminal` clause (R-Conform clause 6, decision 7114) on the path where the coin does not throw.
//~ ERROR R-AllocNoSuspend @15
//~ ERROR R-Conform @22
//~ ERROR R-Bound @30
//~ UNCHECKED violation effect-row
effect Park { linear op park() -> Unit; }
handler Wake for Park { linear park() cont k { resume k(()) } }
effect Stop { terminal op stop() -> !; }
struct P: forget { x: Int }
handler Slow[up: Alloc, p: Park] for Alloc shared region up {
    fallible alloc(l: Layout) {
        p.park();
        up.alloc(l)
    } tail free(q: Mem[_]) { up.free(q) } tail resize(q: &mut Mem[_], l: Layout) { up.resize(q, l) }
}
handler Halt[t: Throw, p: Park, pr: Process] for Stop shared {
    terminal stop() {
        if coin() { t.throw("x") } else { () };
        p.park();
        pr.abort()
    }
}
fn main[t: Throw, pr: Process, al: Alloc]() -> Int {
    let o = arena[al]();
    with w = Wake {
        with o { with a = Slow[o.alloc, w] { let b = new[a] P { x: 1 }; forget b; 1 } };
        with h = Halt[t, w, pr] { h.stop() }
    }
}
//| effect Park { linear op park() -> Unit; }
//| handler Wake for Park { linear park() cont k { resume k(()) } }
//| effect Stop { terminal op stop() -> !; }
//| struct P: forget { x: Int }
//| handler Slow[up: Alloc, p: Park]: shared for Alloc in up {
//|     fallible alloc(l: Layout) {
//|         p.park();
//|         up.alloc(l)
//|     }
//| fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
//| handler Halt[t: Throw, p: Park, pr: Process]: shared for Stop {
//|     terminal stop() {
//|         if coin() { t.throw("x") } else { () };
//|         p.park();
//|         pr.abort()
//|     }
//| }
//| fn main[t: Throw, pr: Process]() -> Int {
//|     let o = arena();
//|     with w = Wake {
//|         with o { with a = Slow[o.alloc, w] { let b = new[a] P { x: 1 }; forget b; 1 } };
//|         with h = Halt[t, w, pr] { h.stop() }
//|     }
//| }
