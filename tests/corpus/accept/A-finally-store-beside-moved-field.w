// corpus.md §5.K.1 A-finally-store-beside-moved-field ✅ W-Move A store into one field of an owned `self` uses only that field, even while another field is moved out

// `finally` moves both queues out, then refills each: the store into `self.r` while `self.q`
// is still moved names `self.r` alone, not `self` whole (W-Move).
//~ OUTCOME value ()
effect Nop { tail op nop() -> Unit; }
handler Holder(mut q: Queue[Unit, once], mut r: Queue[Unit, once]) for Nop {
    tail nop() { () }
    finally {
        let q = self.q;
        drop_empty(q);
        let r = self.r;
        drop_empty(r);
        self.r = queue();
        drop_empty(self.r);
        self.q = queue();
        drop_empty(self.q)
    }
}
fn main() -> Unit { with h = Holder(queue(), queue()) { h.nop() } }
