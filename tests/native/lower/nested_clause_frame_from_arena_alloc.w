// R-FrameAlloc clause 6: a non-tail `resume` whose resumed body suspends outward nests the clause's
// frame, which comes from Δ_inst's `Alloc`, here an arena: no run allocates more than the arena's
// one chunk, and the clause of the `Alloc` is not run for it.
// Replaces tests/native.rs `nested_clause_frame_from_arena_alloc_differential`.
effect Park { once op park() -> Unit; }
handler P[al: Alloc] for Park { once park() cont k { event("in"); let r = resume k(()); event("out"); r } }
fn main[al: Alloc]() -> Unit {
    let ar = arena[al]();
    with ar {
        with io = LocalExecutor {
            with p = P[ar.alloc] { p.park(); io.readable(); p.park(); io.readable(); event("body") }
        }
    }
}

//> outcome: value ()
//> trace: in, in, body, out, out
