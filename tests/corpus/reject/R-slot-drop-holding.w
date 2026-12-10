// corpus.md §5.K.19 R-slot-drop-holding ❌ R-ContCapture, R-Linear

// --- case ---
// A local table whose only continuation is in the clause's hand (taken by `slot_next`) reaches its scope end. Unchecked, resume monitor. (executor mutation pass; kills `dropped`'s `holds_conts` guard → `false`, `holds_conts` → `false` and both its `||` → `&&`) `slot_next` takes the pushed task into the clause's hand (no ready entry, no parked slot) and its scope ends: the table still holds a continuation (resume monitor).
//~ ERROR R-Linear @12
//~ ERROR R-ContCapture @13
//~ ERROR R-ContCapture @14
//~ UNCHECKED violation resume
effect E { tail op go(f: held fn() -> Unit) -> Unit; }
handler H[al: Alloc] for E {
    tail go(f: fn() -> Unit) {
        let t: Slots[Unit, once] = slots[al]();
        slot_push_ready(t, task(f));
        let b = slot_next(t);
        ()
    }
}
fn main[al: Alloc]() -> Int { with e = H[al] { e.go(|| -> Unit { () }) }; 0 }
