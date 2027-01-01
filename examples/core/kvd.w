// kvd: a small in-memory cache server.
//
// Two clients send frames to a cache of three entries, over a simulated
// device; each of two workers accepts and serves one. Each concern of a real server
// is an effect whose handler
// picks the policy, and the checker holds every path to it, aborts and
// suspensions included:
//
//   §1 bad input, overflow    Throw<Reject>; a Panic handler turns u32 overflow into an error
//   §2 eviction               an LRU table of owned value bytes behind a `Mutex`; eviction frees them
//   §3 admission              a linear lease, a CAS loop on an atomic
//   §4 metrics                atomics with orderings, a mutex, a `realtime` hot path
//   §5 I/O and cleanup       a simulated device, `finally`, generic encoding, scratch arenas
//   §6 scheduling             device completions parked in a continuation table, two workers
//   §7 a connection           a `pub fn` checked once against its declared bounds
//
//   weir run examples/core/kvd.w          one schedule; its output is at the end of the file
//   weir explore --max-paths 10000 examples/core/kvd.w
//                                    not exhaustive: 10000 schedules, budget reached in 7 s; no violation
//   weir interface examples/core/kvd.w    what each function may do, inferred or declared

// ── 1. Wire protocol: typed errors, fixed-width integers, panic sites ──────
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index as buf_get, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
enum Reject: forget copy { BadOp(u8), TooLarge, Busy }
enum Outcome: forget copy { Found(u32), Missing, Done, Failed(Reject) }
struct Frame: forget copy { op: u8, key: u8, val: u16 }
enum Cmd: forget copy { Get(u8), Put(u8, u16), Del(u8), Quit }

fn decode[t: Throw<Reject>](f: Frame) -> Cmd {
    if f.op == 0 { Get(f.key) }
    else if f.op == 1 { Put(f.key, f.val) }
    else if f.op == 2 { Del(f.key) }
    else if f.op == 9 { Quit }
    else { t.throw(BadOp(f.op)) }
}

// A PUT's value travels as a u16 count of 100 000s and is stored as the u32 it
// scales to. `mul[p]` performs `p.panic` when the u32 overflows; here that panic
// is a protocol error, elsewhere the same panic halts the process.
handler OverflowIsTooLarge[t: Throw<Reject>] for Panic {
    raise panic(m: Str) { t.throw(TooLarge) }
}
fn scaled[t: Throw<Reject>](units: u16) -> u32 {
    with p = OverflowIsTooLarge[t] { mul[p](from<u16, u32>(units), 100000) }
}

// ── 2. Storage: an LRU table behind one lock ───────────────────────────────
// The table owns its entries and each entry owns its value's bytes, a `Buf<u8>` in the
// table's region (the heap, here). A generic type takes its kind and drop row from its
// arguments, so `Buf<Entry>` is `destruct` and destroying an entry, or the table, frees the
// bytes it holds. A `Mutex` owns the table, and every worker reaches it through `with_lock`.
// Each entry is stamped with the table's clock at its last use; a PUT of a new key into a
// full table evicts the entry with the oldest stamp, freeing its bytes.
const CAPACITY: usize = 3;
struct Entry: destruct { key: u8, val: Buf<u8>, used: Int }
struct Table: destruct { entries: Buf<Entry>, clock: Int }

// Where `key`'s entry is, if the table holds it.
fn find(t: &Table, key: u8) -> Option<usize> {
    let at = None<usize>;
    for i in 0..(*t).entries.len {
        let e = buf_ref<Entry>(&(*t).entries, i);
        if (*e).key == key { at = Some<usize>(i); break } else { () }
    };
    at
}
// The least recently used entry: the one with the oldest stamp.
fn oldest(t: &Table) -> usize {
    let at = 0usize;
    let stamp = (*t).clock;
    for i in 0..(*t).entries.len {
        let e = buf_ref<Entry>(&(*t).entries, i);
        if (*e).used < stamp { at = i; stamp = (*e).used } else { () }
    };
    at
}
// A value's bytes, low first, as many as it needs.
fn to_bytes[a: Alloc](v: u32) -> Buf<u8> {
    let b = buf_with_capacity<u8>[a](4);
    let rest = v;
    for i in 0..4 {
        if rest == 0 { break } else { () };
        buf_push<u8>[a](&mut b, wrap<u32, u8>(rest));
        rest = shr_proved(rest, 8)
    };
    b
}
fn from_bytes(b: &Buf<u8>) -> u32 {
    let v = 0u32;
    let scale = 1u32;
    for i in 0..(*b).len {
        v = v +% from<u8, u32>(buf_get<u8>(b, i)) *% scale;
        scale = scale *% 256
    };
    v
}

// The functional core: what a command does to the table, with no lock in view.
fn exec[a: Alloc](t: &mut Table, cmd: Cmd, n: u32) -> Outcome {
    t.clock = t.clock +% 1;
    let now = t.clock;
    match cmd {
        Get(k) => {
            let out = Missing;
            for i in 0..t.entries.len {
                let e = buf_mut<Entry>(&mut t.entries, i);
                if (*e).key == k { (*e).used = now; out = Found(from_bytes(&(*e).val)); break } else { () }
            };
            event(if found(out) { "GET hit" } else { "GET miss" });
            out
        },
        Put(k, _) => {
            let fresh = Entry { key: k, val: to_bytes[a](n), used: now };
            let at = match find(&*t, k) {
                Some(i) => i,
                None => if t.entries.len < CAPACITY { t.entries.len } else { event("evict"); oldest(&*t) },
            };
            if at < t.entries.len {
                let old = buf_replace<Entry>(&mut t.entries, at, fresh);
                destroy[a] old
            } else {
                buf_push<Entry>[a](&mut t.entries, fresh)
            };
            event("PUT");
            Done
        },
        Del(k) => match find(&*t, k) {
            Some(i) => {
                // The last entry fills the hole.
                match buf_pop<Entry>(&mut t.entries) {
                    Some(last) => if i < t.entries.len {
                        let old = buf_replace<Entry>(&mut t.entries, i, last);
                        destroy[a] old
                    } else {
                        destroy[a] last
                    },
                    None => (),
                };
                Done
            },
            None => Missing,
        },
        Quit => Done,
    }
}

// ── 3. Admission: a lease every path must settle ───────────────────────────
// A request reserves in-flight memory before its value is decoded and
// returns it when done. `Lease` is linear: if decoding throws, `on_abort lease`
// hands it back; a path that drops it is a compile error (R-Linear, R-Edge),
// not a slow leak.
effect Admit { tail op reserve(n: Int) -> Bool; tail op release(n: Int) -> Unit; }
handler Quota(used: Atomic[Int], cap: Int) for Admit shared {
    tail reserve(n: Int) {
        loop {
            let cur = atomic_load(&self.used, Acquire);
            if cur +% n > self.cap { break false } else { () };
            match compare_exchange_weak(&self.used, cur, cur +% n, AcqRel, Acquire) {
                Ok(_) => break true,
                Err(_) => continue,
            }
        }
    }
    tail release(n: Int) { fetch_sub(&self.used, n, AcqRel); }
}
#[on_abort = release]
struct Lease: linear { n: Int }
fn reserve[ad: Admit](n: Int) -> Option<Lease> {
    if ad.reserve(n) { Some<Lease>(Lease { n: n }) } else { None<Lease> }
}
fn release[ad: Admit](l: Lease) -> Unit { ad.release(l.n); event("lease returned"); discard l }

// ── 4. Metrics: atomics with orderings, a mutex, a real-time hot path ──────
// `bump` is `realtime`: no allocation, no blocking, nothing that suspends.
fn bump(c: &Atomic[Int]) -> Unit within realtime { fetch_add(c, 1, Relaxed); }
effect Stats {
    tail op served() -> Unit;
    tail op hit(h: Bool) -> Unit;
    tail op stored(n: u32) -> Unit;
    tail op frames() -> Int;
}
handler Metrics[l: Lock](frames: Atomic[Int], hits: Atomic[Int], misses: Atomic[Int], total: Mutex[u64]) for Stats shared {
    tail served() { bump(&self.frames) }
    tail hit(h: Bool) { if h { bump(&self.hits) } else { bump(&self.misses) } }
    tail stored(n: u32) {
        l.with_lock(&self.total, |b: &mut u64| -> Unit { *b = saturating_add(*b, from<u32, u64>(n)) })
    }
    tail frames() { atomic_load(&self.frames, Acquire) }
}

// ── 5. I/O: a simulated device, a connection that always closes ──────────
// A frame is four bytes: op, key, then the u16 value, low byte first. A client writes its
// frames into a buffer and sends them in one `send`, then closes. The server's `recv` takes
// them from the device loan and `frame_at` parses them: the bytes on the wire are the frames.
fn put(b: &mut Slice u8, i: usize, v: u8) -> Unit { let _ = byte_put(b, i, v); }
fn request(port: u16, b: &mut Slice u8) -> usize {
    if port == PORT_1 {
        put(b, 0, 1); put(b, 1, 1); put(b, 2, 3); put(b, 3, 0);     // PUT 1 = 3
        put(b, 4, 1); put(b, 5, 2); put(b, 6, 7); put(b, 7, 0);     // PUT 2 = 7
        put(b, 8, 0); put(b, 9, 1); put(b, 10, 0); put(b, 11, 0);   // GET 1
        put(b, 12, 9); put(b, 13, 0); put(b, 14, 0); put(b, 15, 0); // QUIT
        16
    } else {
        put(b, 0, 7); put(b, 1, 0); put(b, 2, 0); put(b, 3, 0);     // op 7
        put(b, 4, 1); put(b, 5, 3); put(b, 6, 96); put(b, 7, 234);  // PUT 3 = 60000
        put(b, 8, 1); put(b, 9, 3); put(b, 10, 5); put(b, 11, 0);   // PUT 3 = 5
        put(b, 12, 1); put(b, 13, 4); put(b, 14, 9); put(b, 15, 0); // PUT 4 = 9
        put(b, 16, 0); put(b, 17, 2); put(b, 18, 0); put(b, 19, 0); // GET 2
        20
    }
}
// The frame at byte `at`, if its four bytes were all received (`n` bytes so far).
fn frame_at[p: Panic](b: &Slice u8, n: usize, at: usize) -> Option<Frame> {
    if add[p](at, 4) > n { None<Frame> }
    else {
        let lo = from<u8, u16>(byte_at[p](b, add[p](at, 2)));
        let hi = from<u8, u16>(byte_at[p](b, add[p](at, 3)));
        Some<Frame>(Frame { op: byte_at[p](b, at), key: byte_at[p](b, add[p](at, 1)), val: add[p](lo, mul[p](hi, 256)) })
    }
}


handler ReplyErr for Throw<Reject> {
    raise throw(e: Reject) {
        event(match e { BadOp(_) => "ERR bad op", TooLarge => "ERR too large", Busy => "ERR busy" });
        Failed(e)
    }
}

// How an outcome goes on the wire is a capability too: `render` is generic
// over the value and takes its encoding as `Encode<T>` (bounded polymorphism
// is capability passing). It allocates in whatever region its caller picks;
// `serve` picks a scratch arena per frame.
effect Encode<T> { tail op status(v: T) -> u16; }
handler StatusCodes for Encode<Outcome> shared {
    tail status(o: Outcome) {
        match o {
            Found(_) => 200,
            Missing => 404,
            Done => 204,
            Failed(r) => match r { BadOp(_) => 400, TooLarge => 413, Busy => 503 },
        }
    }
}
struct Reply: forget { code: u16 }
fn render<T: forget copy, o: region>[a: Alloc[o], enc: Encode<T>](v: T) -> Box[o] Reply {
    new[a] Reply { code: enc.status(v) }
}
fn found(o: Outcome) -> Bool { match o { Found(_) => true, Missing => false, Done => false, Failed(_) => false } }

// ── 6. Executor: two workers, a continuation table, the device ────────────
// A device op is a completion op on a loan: its clause submits the op and parks
// the continuation in the table; a worker reaps the completion and resumes it.
// Only `Waker` keys cross between device, tasks and workers (R-ContCapture).
effect Exec {
    once op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(at: &Slice u8) -> Result<Fd, Int>;
    once op accept(l: &Fd) -> Result<Fd, Int>;
    // recv/send are once: a connection's I/O is cancellable, and an abort out of one unwinds
    // through the guard that closes its `Fd` through this executor (close is linear)
    once op recv(fd: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    once op send(fd: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Workers[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    once listen(at: &Slice u8, backlog: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_listen(at, backlog, 0));
    }
    once connect(at: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_connect(at, 9223372036854775807));
    }
    once accept(l: &Fd) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807));
    }
    once recv(fd: &Fd, b: &mut Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_recv(fd, b, 9223372036854775807));
    }
    once send(fd: &Fd, b: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_send(fd, b, 9223372036854775807));
    }
    linear close(fd: Fd) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_close(fd));
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    slot_reap[rx](self.s);
                } else {
                    break
                }
            }
        };
        loop {
            if slot_inflight(self.s) > 0 {
                slot_cancel_all[rx](self.s);
                slot_reap[rx](self.s);
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}

// ── 7. One connection per worker ──────────────────────────────────────────
// `serve` owns its `Fd`. The connection loop is one guarded expression: an abort
// escaping it closes the `Fd`, so the store's callbacks need no guard of their own.
// The client pipelines its frames: `recv` reads into the unfilled tail of the 64-byte buffer
// until the buffer is full or the client closes (a 0 count). `frame_at` parses the frames that
// arrived and ignores a trailing partial frame. Then one `send` of the last reply's status.
// QUIT and a failed op `break`, then `close` follows.
// A panic in a batch loop can only be a bounds bug; it ends that loop as a failed call does.
handler IoPanic for Panic shared {
    raise panic(m: Str) { event(m) }
}

pub fn serve[
    ex: Exec portable migrates cross,
    st: Stats portable,
    ad: Admit portable,
    enc: Encode<Outcome> portable,
    al: Alloc {alloc: tail} portable,
](fd: Fd, apply: fn(Cmd, u32) -> Outcome within edges {A} portable) -> Unit {
    loop {
        let b = array_repeat(0u8, 64);
        let got = 0usize;
        with p = IoPanic {
            loop {
                if got == 64 { break } else { () };
                let v = slice_mut[p](array_view_mut(&mut b), got, 64);
                match ex.recv(&fd, v) {
                    Ok(m) => if m == 0 { break } else { got = add[p](got, m) },
                    Err(_) => break,
                }
            }
        };
        let last = array_repeat(0u8, 1);
        let at = 0usize;
        loop {
            let out = with t = ReplyErr {
                with p = OverflowIsTooLarge[t] {
                    let f = match frame_at[p](array_view(&b), got, at) { Some(f) => f, None => break };
                    at = add[p](at, 4);
                    st.served();
                    match decode[t](f) {
                        Quit => { event("QUIT"); break },
                        Get(k) => { let o = apply(Get(k), 0); st.hit(found(o)); o },
                        Del(k) => apply(Del(k), 0),
                        Put(k, units) => match reserve[ad](64) {
                            None => t.throw(Busy),
                            Some(lease) => {
                                let n = scaled[t](units) on_abort lease;
                                let o = apply(Put(k, units), n) on_abort lease;
                                st.stored(n);
                                release[ad](lease);
                                o
                            },
                        },
                    }
                }
            };
            let scratch = arena[al]();
            let r = with scratch { render<Outcome>[scratch.alloc, enc](out) };
            let code = r.code;
            destroy r;
            let _ = byte_put(array_view_mut(&mut last), 0, wrap<u16, u8>(code));
        };
        let sent = ex.send(&fd, array_view(&last));
        match sent { Ok(_) => (), Err(_) => break };
        break
    } on_abort { ex.close(fd); () };
    event("close");
    ex.close(fd); ()
}

// The loopback ports the two workers listen on: at least 1024, since Linux lets only a
// privileged process bind below `ip_unprivileged_port_start` (1024 by default), and below the
// ephemeral range (32768 and up), so a native build binds them on the real device too.
const PORT_1: u16 = 17381;
const PORT_2: u16 = 17382;

// The address record (systems.md §27.2) of `127.0.0.1:port`: the family, a zero, the port's two
// bytes, the lower first, the four octets.
fn address(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}

// One worker, one connection: the SO_REUSEPORT per-worker-accept pattern. Each worker
// owns its listener and accepts its own client, so no accept queue is shared.
pub fn serve_one[
    ex: Exec portable migrates cross,
    st: Stats portable,
    ad: Admit portable,
    enc: Encode<Outcome> portable,
    al: Alloc {alloc: tail} portable,
](port: u16, apply: fn(Cmd, u32) -> Outcome within edges {A} portable) -> Unit {
    let at = address(port);
    let l = match ex.listen(array_view(&at), 1) {
        Ok(l) => l,
        Err(_) => { event("listen failed"); return },
    };
    // This worker's client connects to its own listener, sends its frames and hangs up, so its
    // server half waits in the accept queue with the bytes already received.
    let rc = ex.connect(array_view(&at)) on_abort { ex.close(l); () };
    match rc {
        Ok(cli) => {
            let req = array_repeat(0u8, 20);
            let total = request(port, array_view_mut(&mut req));
            let sent = 0usize;
            with p = IoPanic {
                loop {
                    if sent == total { break } else { () };
                    let v = slice[p](array_view(&req), sent, total);
                    match ex.send(&cli, v) {
                        Ok(m) => if m == 0 { break } else { sent = add[p](sent, m) },
                        Err(_) => break,
                    }
                }
            } on_abort { ex.close(cli); ex.close(l); () };
            ex.close(cli); ()
        },
        Err(_) => { ex.close(l); return },
    };
    let c = ex.accept(&l) on_abort { ex.close(l); () };
    match c {
        Ok(fd) => serve[ex, st, ad, enc, al](fd, apply) on_abort { ex.close(l); () },
        Err(_) => event("accept failed"),
    };
    ex.close(l); ()
}

// The root supplies `main`'s capabilities; nothing else exists without one.
fn main[al: Alloc, l: Lock, rx: Reactor, th: Threads]() -> Int {
    let table = mutex(Table { entries: buf_with_capacity<Entry>[al](CAPACITY), clock: 0 });
    let frames = with st = Metrics[l](atomic(0), atomic(0), atomic(0), mutex(0)) {
        with ad = Quota(atomic(0), 1024) {
            with enc = StatusCodes {
                // The store: every command runs `exec` under the table's lock.
                let apply = |cmd: Cmd, n: u32| -> Outcome {
                    l.with_lock(&table, |t: &mut Table| -> Outcome { exec[al](t, cmd, n) })
                };
                with ex = Workers[rx, th](slots[al]()) {
                    ex.spawn(|| -> Unit { serve_one[ex, st, ad, enc, al](PORT_1, apply) });
                    ex.spawn(|| -> Unit { serve_one[ex, st, ad, enc, al](PORT_2, apply) })
                }
            }
        };
        st.frames()
    };
    // Every entry left, with its bytes, is freed with the table.
    destroy[al] table;
    frames
}

// `weir run examples/core/kvd.w` prints:
//> outcome: value 9
//> trace: PUT, lease returned, PUT, lease returned, GET hit, QUIT, ERR bad op, lease returned, ERR too large, PUT, lease returned, evict, PUT, lease returned, GET miss, close, close
