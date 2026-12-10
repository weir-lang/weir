// corpus.md §5.N A-exit-serve-nursery ✅ design §1.5: `serve` as tasks forked on a `Scope` over a two-worker executor, each under a `LocalExecutor` of its own, with a test `Listener` effect
// `serve` reads a request from `conn` in a per-connection arena, routes it into a `Box[s] Resp` in that arena, and writes the response, suspending on `io: Io` (`shield`ed so cancellation exploration leaves every path clean). `main` installs an executor, a test `FixedListener(1, 3)` yielding connections 1..=3, and a `Scope`, forking a task for each accepted connection until `accept` returns `None`; each task installs its own `LocalExecutor`, since a task may not suspend on a handler outside its executor, and `CatchIo`, since a task may take no `throw` past itself (R-Spawn clause 23, decision 6170). The name and the surface twin keep the nursery of design §1.5 until its port.
// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            par[th] i in 0..2 {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            };
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
enum IoError: forget copy { Disconnected }
struct TcpStream: forget copy { id: Int }
struct Req: forget { id: Int }
struct Resp: forget { code: Int }

effect Listener { tail op accept() -> Option<TcpStream>; }
effect Net {
    tail op read_req(conn: TcpStream) -> Req;
    tail op write_resp(conn: TcpStream, code: Int) -> Unit;
}

handler FixedListener(mut next: Int, limit: Int) for Listener shared {
    tail accept() {
        let i = self.next;
        if i <= self.limit {
            self.next = i +% 1;
            event("accept");
            Some<TcpStream>(TcpStream { id: i })
        } else {
            event("accept:done");
            None<TcpStream>
        }
    }
}

handler TestNet for Net shared {
    tail read_req(conn: TcpStream) { Req { id: conn.id } }
    tail write_resp(conn: TcpStream, code: Int) {
        if conn.id == 1 { event("serve:1") } else if conn.id == 2 { event("serve:2") } else { event("serve:3") }
    }
}

handler CatchIo for Throw<IoError> shared {
    raise throw(e: IoError) {
        match e { Disconnected => event("io-err") }
    }
}

fn route<r: region>[a: Alloc[r]](req: &Req) -> Box[r] Resp {
    new[a] Resp { code: req.id +% 200 }
}

pub fn serve[net: Net, io: Io, al: Alloc {alloc: tail}, t: Throw<IoError>](conn: TcpStream) -> Unit {
    if conn.id < 0 { t.throw(Disconnected) } else { () };
    shield { io.readable() };
    let s = arena[al]();
    let code = with s {
        let req = net.read_req(conn);
        let resp = route[s.alloc](&req);
        let c = resp.code;
        destroy resp;
        c
    };
    shield { io.readable() };
    net.write_resp(conn, code)
}

fn main[th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th](slots[al]()) {
        with net = TestNet {
            with ls = FixedListener(1, 3) {
                with n = Scope[t](t.open()) {
                    loop {
                        match ls.accept() {
                            Some(conn) => n.fork(|| -> Unit { with io = LocalExecutor { with c = CatchIo { serve[net, io, al, c](conn) } } }),
                            None => break,
                        }
                    }
                }
            }
        }
    }
}
//~ OUTCOME value ()
//~ EVERY value ()
//~ TRACE accept, accept, accept, accept:done, serve:1, serve:2, serve:3
//| fn serve(conn: TcpStream) with Net, Suspend, Alloc, Throw<IoError> {
//|     let req = conn.read_request()?;
//|     conn.write_response(route(&req))?;
//| }
//|
//| fn main() with root {
//|     with io_uring_runtime() {
//|         with n = nursery() {                    // ~Move, ~Forget: join is guaranteed (§6.3)
//|             for conn in listener.incoming()? { n.spawn(|| with CatchIo { serve(conn) }); }
//|         }
//|     }
//| }
