// corpus.md §5.O.8 R-migrate-guard-outer-suspend ❌ R-Migrate

// Decision 291: the guard suspends on `io`, a `strict` handler installed outside the abort's target, through a `linear` op (R-OnAbort clause 1 admits it). The whole task moves with it, and the abort reaches `Catch` on the new thread (migration monitor).
//~ ERROR R-Migrate @15
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw shared { raise throw(m: Str) { event("caught") } }
effect Io2 { linear op ready() -> Unit; }
handler WS2 for Io2 shared strict { linear ready() cont k { migrate(); resume k(()) } }
fn main[a: Alloc, f: Free]() -> Int {
    with io = WS2 {
        with fr = MyFree[f](0) {
            with c = Catch {
                c.throw("x") on_abort { io.ready(); }
            };
            let b = new[a] P { x: 1 };
            destroy b;
            1
        }
    }
}
