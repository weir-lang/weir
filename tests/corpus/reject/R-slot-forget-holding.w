// corpus.md §5.K.19 R-slot-forget-holding ❌ R-ContCapture, R-Forget

// --- case ---
// The same table (as R-slot-drop-holding) abandoned by `forget`. Unchecked, resume monitor. (executor mutation pass; kills `leak`'s `holds_conts` guard → `false`) `slot_next` takes the pushed task into the clause's hand (no ready entry, no parked slot) and `forget t` abandons it: the table still holds a continuation (resume monitor).
//~ ERROR R-ContCapture @13
//~ ERROR R-ContCapture @14
//~ ERROR R-Forget @15
//~ UNCHECKED violation resume
effect E { tail op go(f: held fn() -> Unit) -> Unit; }
handler H[al: Alloc] for E {
    tail go(f: fn() -> Unit) {
        let t: Slots[Unit, once] = slots[al]();
        slot_push_ready(t, task(f));
        let b = slot_next(t);
        forget t
    }
}
fn main[al: Alloc]() -> Int { with e = H[al] { e.go(|| -> Unit { () }) }; 0 }
