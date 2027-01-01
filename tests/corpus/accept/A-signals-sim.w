// corpus.md §5.R.8 A-signals-sim ✅ R-Device clause 17: `op_signals` answers a descriptor whose `op_recv` answers the numbers of the signals sent, each once however often it came, the lowest first and as many as the buffer holds, and waits to its deadline (`ETIMEDOUT`, 110) while there is none; `op_poll` says whether one is there. In the simulated world `op_kill` of the descriptor sends them. A set that is empty or has another signal is `EINVAL` (22), one with a signal that an open descriptor has `EBUSY` (16), until its close, which forgets what was not read
// World: the simulated device.
//~ OUTCOME value 0
//~ TRACE
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn made[sy: Sys](set: Int) -> Int {
    match sys_run[sy](op_signals(set)) { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
}
fn sent[sy: Sys](f: &Fd, n: Int) -> Int { match sys_run[sy](op_kill(f, n)) { Ok(_) => 0, Err(e) => e } }
fn at(b: &Array[2] u8, i: usize) -> Int { match byte_get(array_view(b), i) { Some(v) => from<u8, Int>(v), None => 999 } }
// The two bytes that came as one number, 256 for none in the second's place; an errno below 0.
fn came[sy: Sys](f: &Fd, until: Int) -> Int {
    let b: Array[2] u8 = array_repeat(0u8, 2);
    match sys_run[sy](op_recv(f, array_view_mut(&mut b), until)) {
        Ok(n) => at(&b, 0) *% 1000 +% (if n == 2usize { at(&b, 1) } else { 256 }),
        Err(e) => 0 -% e
    }
}
fn asked[sy: Sys](f: &Fd) -> Int { match sys_run[sy](op_poll(f, 1, 0)) { Ok(n) => n, Err(e) => 0 -% e } }
fn main[sy: Sys]() -> Int {
    check(made[sy](0), 22, "none");
    check(made[sy](2 +% 512), 22, "KILL");
    check(made[sy](1), 22, "number 0");
    check(made[sy](0 -% 4), 22, "below 0");
    match sys_run[sy](op_signals(4 +% 32768 +% 268435456)) {
        Ok(f) => {
            check(made[sy](2 +% 4), 16, "INT twice");
            check(made[sy](2 +% 1024 +% 4096), 0, "the others");
            check(sent[sy](&f, 1), 22, "one not asked for");
            check(sent[sy](&f, 0), 22, "the question");
            check(sent[sy](&f, 66), 22, "beyond them all");
            check(asked[sy](&f), 0 -% 110, "poll of none");
            check(came[sy](&f, 5), 0 -% 110, "none by then");
            check(sent[sy](&f, 28), 0, "WINCH");
            check(sent[sy](&f, 15), 0, "TERM");
            check(sent[sy](&f, 2), 0, "INT");
            check(sent[sy](&f, 2), 0, "INT again");
            check(asked[sy](&f), 1, "poll");
            check(came[sy](&f, 0), 2015, "the lowest two");
            check(came[sy](&f, 9223372036854775807), 28256, "the last");
            check(came[sy](&f, 0), 0 -% 110, "no more");
            check(match sys_run[sy](op_send(&f, b"x", 0)) { Ok(n) => 0, Err(e) => e }, 88, "send");
            check(sent[sy](&f, 2), 0, "one unread");
            sys_run[sy](op_close(f));
            ()
        },
        Err(e) => event("signals")
    };
    match sys_run[sy](op_signals(4)) {
        Ok(f) => {
            check(came[sy](&f, 0), 0 -% 110, "the unread one is gone");
            sys_run[sy](op_close(f));
            ()
        },
        Err(e) => event("again")
    };
    0
}
