// Decision 10327: where native code registers and runs glue by the capability's static identity,
// which only `corpus_accept_differential` (too slow for the mutation pass) ran: a heap `Rc` cell,
// which no arena registers; an arena cell whose glue a tracked release runs before its last handle
// drops; a box whose user `Free` reaches an arena's; an arena-homed `Buf` freed by its owner's
// glue; and an `Rc` made in a region-generic function through a user `Alloc` handler whose second
// capability is the tracked arena's, so its registration follows the handler's frame to that field
// (`backing_path`).
// Replaces tests/native.rs `glue_by_static_identity_differential`.
struct B: destruct { x: Int } drop { event("b") }
effect Note { tail op note() -> Unit; }
handler Quiet for Note { tail note() {} }
handler MyAlloc[nt: Note, up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { nt.note(); up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn mk<s: region>[al: Alloc[s]]() -> Rc[s] B { rc[al](B { x: 1 }) }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let n = with q = Quiet {
        with t { with m = MyAlloc[q, t.alloc] { let c = mk[m](); event("made"); let x = c.x; destroy c; x } }
    };
    event("end");
    destroy t;
    n
}

//> outcome: value 1
//> trace: made, b, end
