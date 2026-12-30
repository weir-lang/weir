// corpus.md §5.R.6 A-sys-tail-clause ✅ R-Sys: a `tail` clause runs `sys_run` on the root's `Sys`; the op completes inside the clause and its value is the clause's answer

effect Dev { tail op nap(n: Int) -> Int; }
handler H[sy: Sys] for Dev {
    tail nap(n: Int) {
        match sys_run[sy](op_listen(b"\x04\x00\x58\x1b\x7f\x00\x00\x01", n, 0)) {
            Ok(fd) => { sys_run[sy](op_close(fd)); n },
            Err(e) => e,
        }
    }
}
fn main[sy: Sys]() -> Int { with h = H[sy] { h.nap(3) } }
