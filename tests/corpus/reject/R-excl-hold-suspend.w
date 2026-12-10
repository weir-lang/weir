// corpus.md §5.H.4 R-excl-hold-suspend ❌ R-Loan

// Under a local executor, another task could enter this handler while the field borrow is held. Another task could enter `Buffered` while `b` is held across the outer suspend.
//~ ERROR R-Loan @9
effect Wait { linear op writable() -> Unit; }
handler Ready for Wait shared { linear writable() cont k { resume k(()) } }
effect Log { linear op log(s: Str) -> Unit; }
handler Buffered[w: Wait](mut buf: Int) for Log {
    linear log(s: Str) cont k { let b = &mut self.buf; w.writable(); *b = 1; resume k(()) }
}
fn main() -> Unit { with w = Ready { with l = Buffered[w](0) { l.log("x") } } }
//| handler Buffered for Log {
//|     fn log(&mut self, s: &str) { let b = &mut self.buf; sock.writable(); b.push_str(s) }
//| }
