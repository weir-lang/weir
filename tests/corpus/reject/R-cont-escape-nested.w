// corpus.md §5.K.4 R-cont-escape-nested ❌ R-ContCapture

// --- shared setup ---
effect Park { once op park() -> Unit; }
// --- case ---
// The clause stores `k` through a nested place of `self`; O_inst ∋ origin(x), and `hd` outlives `x` (R-ContCapture). The push goes into a place reached through a borrow, which is foreign (decision 145). The clause stores `k` through a nested place of `self`; O_inst ∋ origin(x), and `hd` outlives `x` (R-ContCapture). M0 enforces it with continuation owners: `self.hd` is reached through a borrow, so it is foreign (R-ContCapture).
//~ ERROR R-ContCapture @11
//~ ERROR R-ContCapture @19
//~ UNCHECKED violation cont-capture
struct Holder: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q) }
handler Parker(mut h: &mut Holder) for Park { once park() cont k { push(self.h.q, k) } }
fn main() -> Unit {
    let hd = Holder { q: queue() };
    {
        let x = 5;
        with p = Parker(&mut hd) { let r = &x; p.park(); let y = *r; () }
    };
    let k = pop(hd.q);
    resume k(());
    destroy hd
}
//| struct Holder: destruct { q: Queue[Unit, once] } drop { () }
//| handler Parker(h: &mut Holder) for Park { once park() cont k { push(self.h.q, k) } }
//| fn main() -> Unit {
//|     let hd = Holder { q: queue() };
//|     {
//|         let x = 5;
//|         with p = Parker(&mut hd) { let r = &x; p.park(); let y = *r; () }
//|     };
//|     let k = pop(hd.q);
//|     resume k(());
//|     destroy hd
//| }
