// corpus.md §5.K.3 A-onabort-boxed-unboxed ✅ R-Canonical: a boxed linear value is guarded by moving it out, `on_abort { let v = unbox[c](b); g(v) }`, which frees the box where the shorthand (R-onabort-boxed) would leave it: a heap box under a user allocator whose `free` is seen, one of an enum's payload, and one in an arena and in a pool, which free nothing themselves

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
handler Seen[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Caught for Throw<Str> { raise throw(m: Str) { event(m) } }
enum Held: linear { One(Box[home] Tx), Zero }
// --- case ---
//~ OUTCOME value ()
//~ TRACE alloc, free, rollback, heap, alloc, free, rollback, payload, alloc, rollback, free, arena, alloc, alloc, rollback, free, free, pool
fn heap[a: Alloc, db: Db, t: Throw]() -> Unit {
    let b = new[a] Tx {};
    t.throw("heap") on_abort { let v = unbox[a](b); rollback[db](v) };
    commit[db](unbox[a](b))
}
fn payload[a: Alloc, db: Db, t: Throw](h: Held[_]) -> Unit {
    match h {
        One(b) => {
            t.throw("payload") on_abort { let v = unbox[a](b); rollback[db](v) };
            commit[db](unbox[a](b))
        },
        Zero => (),
    }
}
fn in_arena[a: Alloc, db: Db, t: Throw]() -> Unit {
    let s = arena[a]();
    with s {
        let b = new[s.alloc] Tx {};
        t.throw("arena") on_abort { let v = unbox(b); rollback[db](v) };
        commit[db](unbox(b))
    }
}
fn in_pool[a: Alloc, db: Db, t: Throw]() -> Unit {
    let p = pool[a]();
    with p {
        let b = new[p.alloc] Tx {};
        t.throw("pool") on_abort { let v = unbox(b); rollback[db](v) };
        commit[db](unbox(b))
    } on_abort { destroy p };
    destroy p
}
fn main[al: Alloc]() -> Unit {
    with db = DbLog { with a = Seen[al] {
        with t = Caught { heap[a, db, t]() };
        with t = Caught { payload[a, db, t](One(new[a] Tx {})) };
        with t = Caught { in_arena[a, db, t]() };
        with t = Caught { in_pool[a, db, t]() }
    } }
}
//| let b = Box::new(Tx {}); throw("plain");   // rollback: the surface writes the guard
