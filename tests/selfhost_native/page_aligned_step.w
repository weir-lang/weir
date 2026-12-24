// A task that suspends in two nested `with`s, beside page-aligned values in its captures, its asks
// and its frame: every function it is stepped by opens with a jump table.
struct Z: forget copy { }
struct Pg: forget copy align(4096) { a: Int, b: u8 }
struct Dr: destruct { v: Int } drop { () }
struct Own: destruct { b: Box[home] Int, z: Z, d: Dr }
struct Tok: linear { v: Int, p: Pg }
fn mkPg(n: Int) -> Pg { Pg { a: n, b: 3u8 } }
fn kTok(t: Tok) -> Int { let v = t.v +% t.p.a; discard t; v }
fn kOwn[al: Alloc](t: Own) -> Int { let v = *t.b; destroy[al] t; v }
fn mkOwn[al: Alloc](n: Int) -> Own[_] { Own { b: new[al](n), z: Z { }, d: Dr { v: n } } }
effect Y { once op y(n: Int) -> Int; once op lPg(p: Pg) -> Pg; }
handler Tl() for Y { once y(n: Int) cont c { resume c(n) } once lPg(p: Pg) cont c { resume c(p) } }
handler Can[al: Alloc portable]() for Y {
    once y(n: Int) cont c { { cancel c; n } }
    once lPg(p: Pg) cont c { { let r = resume c(p); r } }
}
effect Tasks { tail op spawn(f: held fn () -> Unit) -> Unit; }
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn () -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0 .. 2 {
            loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }
        };
        slot_drop(self.s)
    }
}
fn f32[al: Alloc portable](a: Int, b: Int) -> Int {
    let b34 = mkOwn[al](0);
    let v35 = with h36 = Tl() {
        let b38 = mkOwn[al](0);
        let b40 = mkOwn[al](b);
        let v41 = with h42 = Can[al]() { let v45 = (h42.y(a)); let zv41 = h42.y(a); zv41 };
        let kb40 = kOwn[al](b40);
        let kb38 = kOwn[al](b38);
        let zv35 = 0;
        zv35
    };
    let kb34 = kOwn[al](b34);
    a
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) {
        {
            let m31 = Tok { v: 3, p: mkPg(4) };
            t.spawn(move(m31 on_abort { let k = kTok(m31); () }) | | -> Unit { let z = f32[al](0, 7); let u = kTok(m31); () })
        };
        ()
    };
    0
}
