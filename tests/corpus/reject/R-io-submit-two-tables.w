// corpus.md §5.R.6 R-io-submit-two-tables ❌ R-Device
// The handler state holds two `Slots` fields; both `socket` (into `self.t`) and `close` (into `self.s`) submit. The checker needs exactly one `Slots` field for `slot_submit`, so both submits are R-Device.

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op socket(w: Waker, at: &Slice u8, ty: Int) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Pool2[rx: Reactor](s: Slots[Unit, once], t: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once socket(w: Waker, at: &Slice u8, ty: Int) cont k { slot_submit[rx](self.t, w, k, op_listen(at, ty, 0)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    finally {
        slot_drop(self.s);
        slot_drop(self.t)
    }
}
// --- case ---
//~ ERROR R-Device @12
//~ ERROR R-Device @13
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = Pool2[rx](slots[al](), slots[al]()) {
        match ex.socket(ex.waker(), b"\x04\x00\x02\x00\x7f\x00\x00\x01", 1) {
            Ok(l) => { ex.close(ex.waker(), l); () },
            Err(e) => ()
        }
    }
}
