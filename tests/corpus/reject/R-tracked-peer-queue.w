// corpus.md §5.K.1 R-tracked-peer-queue ❌ R-RegionRef, R-ContCapture

// --- shared setup ---
struct Sched: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q) }
// --- case ---
// Popping a peer's queue through `Ref[home]` dereferences the peer, so the drop glue performs get⟨t⟩. The popped continuation is foreign to the drop glue, so pushing it is R-ContCapture.
//~ ERROR R-ContCapture @9
//~ ERROR R-RegionRef @13
struct Wake: destruct { s: Ref[home] Sched } drop { let k = pop(self.s.q); let q: Queue[Unit, once] = queue(); push(q, k); drop_empty(q) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let s = alloc_ref(t, Sched { q: queue() });
    let w = alloc_ref(t, Wake { s: s });
    destroy t
}
//| struct Wake: destruct { s: Ref[home] Sched } drop { let k = pop(self.s.q); let q: Queue[Unit, once] = queue(); push(q, k); drop_empty(q) }
//| let w = alloc_ref(t, Wake { s: s });
