// stream: a streaming pipeline whose control flow is all effect handlers.
//
// A producer, written as straight-line code, parses numbers out of a fixed
// input and yields them one at a time to whatever consumer is installed
// around it. Generators, filters, early exit, typed errors and per-batch
// memory are all handlers; the producer's signature never changes. (Rust
// would need an `Iterator`, a `Drop` guard and an allocator parameter.)
// `stream.weir` is the same program in surface syntax.
//
//   §1 records, typed errors  a parse `Result` is thrown as `Throw<ParseError>`; `Catch` turns it back
//   §2 the input              a `Source` handler; `Corrupt` layers a fault over it
//   §3 scratch memory         each batch parses into its own arena; a counting `Alloc` reports the cost
//   §4 a generator            `yield` is `linear`: a consumer resumes every record exactly once
//   §5 stages                 filter, map and sum are handlers; choosing one changes no signature
//   §6 early termination      `more` is `once`: a consumer that has enough cancels the producer,
//                             whose guard and its batch's `finally` run, innermost first

// ── 1. Records and typed parse errors ─────────────────────────────────────
struct Rec: forget copy { seq: Int, val: Int }
enum ParseError: forget copy { BadByte(u8, usize), NoDigits(usize) }
enum Sep: forget copy { Next, EndBatch, EndInput }
handler Catch for Throw<ParseError> {
    raise throw(e: ParseError) { event("catch: parse error"); Err<Int, ParseError>(e) }
}

// ── 2. The input ──────────────────────────────────────────────────────────
effect Source { tail op byte(i: usize) -> Option<u8>; }
// "12,7,40;3,25;9,31": three batches of comma-separated numbers.
handler Text[p: Panic] for Source {
    tail byte(i: usize) {
        let s = "12,7,40;3,25;9,31";
        if i < str_len(s) { Some<u8>(str_byte[p](s, i)) } else { None<u8>() }
    }
}
// The same input with byte `at` replaced by `x`.
handler Corrupt[up: Source](at: usize) for Source {
    tail byte(i: usize) { if i == self.at { Some<u8>(120) } else { up.byte(i) } }
}

// The read position is linear: every path out of the producer, aborts
// included, must close it (R-Linear, R-Edge).
#[on_abort = close]
struct Cursor: linear { pos: usize }
fn close(cur: Cursor) -> Unit { event("producer: input closed"); discard cur }
fn is_digit(b: u8) -> Bool { if b >= 48 { b <= 57 } else { false } }

fn number[src: Source](cur: &mut Cursor) -> Result<Int, ParseError> {
    let start = cur.pos;
    let v = 0;
    loop {
        match src.byte(cur.pos) {
            Some(b) => if is_digit(b) { v = v *% 10 +% from<u8, Int>(b -% 48); cur.pos = cur.pos +% 1 } else { break },
            None => break,
        }
    };
    if cur.pos > start { Ok<Int, ParseError>(v) } else {
        match src.byte(start) {
            Some(b) => Err<Int, ParseError>(BadByte(b, start)),
            None => Err<Int, ParseError>(NoDigits(start)),
        }
    }
}
fn sep[src: Source](cur: &mut Cursor) -> Result<Sep, ParseError> {
    let at = cur.pos;
    cur.pos = cur.pos +% 1;
    match src.byte(at) {
        Some(b) => if b == 44 { Ok<Sep, ParseError>(Next) } else if b == 59 { Ok<Sep, ParseError>(EndBatch) }
            else { Err<Sep, ParseError>(BadByte(b, at)) },
        None => Ok<Sep, ParseError>(EndInput),
    }
}

// ── 3. Scratch memory ─────────────────────────────────────────────────────
// A batch's records live in its own arena, and consumers borrow them in
// place. (`Slot` wraps a record because a `Box` has no `&*b`; `&b.rec` types.)
struct Slot: forget { rec: Rec }
// Installed over a batch's arena: counts the allocations it serves, and
// reports them when the batch ends, on every path out of it.
handler Tally[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
    finally { event(released(self.n)) }
}
fn released(n: Int) -> Str {
    if n == 1 { "batch: 1 alloc released" } else if n == 2 { "batch: 2 allocs released" }
    else if n == 3 { "batch: 3 allocs released" } else { "batch: allocs released" }
}

// ── 4. The generator ──────────────────────────────────────────────────────
// `yield` lends each record to the consumer, which must resume it exactly
// once; `more` asks, after each batch, whether to go on, and may be
// cancelled; `result` is what the consumer made of the stream.
effect Stream {
    linear op yield(r: &Rec) -> Unit;
    once op more() -> Unit;
    tail op result() -> Int;
}

// One batch: parse, allocate and yield records up to `;` or the end.
fn batch[src: Source, st: Stream, al: Alloc, t: Throw<ParseError>](cur: &mut Cursor, seq: &mut Int) -> Bool {
    loop {
        let v = match number[src](cur) { Ok(v) => v, Err(e) => t.throw(e) };
        let s = new[al] Slot { rec: Rec { seq: *seq, val: v } };
        *seq = *seq +% 1;
        st.yield(&s.rec);
        let next = match sep[src](cur) { Ok(n) => n, Err(e) => t.throw(e) } on_abort { destroy s; };
        destroy s;
        match next { Next => (), EndBatch => break true, EndInput => break false }
    }
}

// The producer knows nothing of its consumer: who reads, how much, or what
// an error means. Every abort through it closes the cursor. Drop the guard
// on `st.more()` and the checker infers the bound `more: linear` for
// `produce`: the act that installs only `Sum` still checks, and the acts
// whose stages may cancel are R-Bound at their `drain` calls.
fn produce[src: Source, st: Stream, al: Alloc, t: Throw<ParseError>]() -> Unit {
    let cur = Cursor { pos: 0 };
    let seq = 0;
    loop {
        let scratch = arena[al]();
        let go = with scratch {
            with ta = Tally[scratch.alloc](0) {
                let go = batch[src, st, ta, t](&mut cur, &mut seq) on_abort cur;
                if go { st.more() on_abort cur } else { () };
                go
            }
        };
        if go { () } else { break }
    };
    close(cur)
}
fn drain[src: Source, st: Stream, al: Alloc, t: Throw<ParseError>]() -> Int {
    produce[src, st, al, t]();
    st.result()
}

// ── 5. Stages ─────────────────────────────────────────────────────────────
// The sink. Its `more` is declared `linear`, stricter than the op: it
// never stops the producer.
handler Sum(mut total: Int) for Stream {
    linear yield(r: &Rec) cont k { self.total = self.total +% r.val; resume k(()) }
    linear more() cont k { resume k(()) }
    tail result() { self.total }
}
// A filter: passes on records of at least `min`. A stage holds its
// producer's continuation while it asks `down` for more, so if `down`
// cancels it, the guard passes the cancel on.
handler Keep[down: Stream](min: Int) for Stream shared {
    linear yield(r: &Rec) cont k { if r.val >= self.min { down.yield(r) } else { () }; resume k(()) }
    once more() cont k { down.more() on_abort { event("keep: passing the cancel on"); cancel k }; resume k(()) }
    tail result() { down.result() }
}
// A map: passes on every record scaled by `by`.
handler Scale[down: Stream](by: Int) for Stream shared {
    linear yield(r: &Rec) cont k { let m = Rec { seq: r.seq, val: r.val *% self.by }; down.yield(&m); resume k(()) }
    once more() cont k { down.more() on_abort { cancel k }; resume k(()) }
    tail result() { down.result() }
}

// ── 6. Early termination ──────────────────────────────────────────────────
// Once the stream is past input record `n`, `Head` cancels at the next
// `more`: the cancel unwinds every frame up to `Head`'s `with`, running each
// guard and `finally` there innermost first, and then `Head`'s clause goes on
// with the total so far.
handler Head[down: Stream](n: Int, mut seen: Int) for Stream shared {
    linear yield(r: &Rec) cont k { self.seen = r.seq +% 1; down.yield(r); resume k(()) }
    once more() cont k {
        if self.seen >= self.n {
            event("head: enough; cancelling the producer");
            cancel k;
            event("head: producer stopped");
            down.result()
        } else {
            down.more() on_abort { cancel k };
            resume k(())
        }
    }
    tail result() { down.result() }
}

// A run's result as one number: its total, or the offset of the bad byte.
fn code(r: Result<Int, ParseError>) -> Int {
    match r { Ok(v) => v, Err(e) => match e { BadByte(_, at) => wrap<usize, Int>(at), NoDigits(at) => wrap<usize, Int>(at) } }
}

fn main[al: Alloc, p: Panic]() -> Int {
    with src = Text[p] {
        event("== 1: filter");
        let kept = with t = Catch {
            Ok<Int, ParseError>(with sum = Sum(0) { with st = Keep[sum](10) { drain[src, st, al, t]() } })
        };

        event("== 2: map, by swapping one handler");
        let scaled = with t = Catch {
            Ok<Int, ParseError>(with sum = Sum(0) { with st = Scale[sum](2) { drain[src, st, al, t]() } })
        };

        event("== 3: early termination, through the filter");
        let head = with t = Catch {
            Ok<Int, ParseError>(with sum = Sum(0) {
                with h = Head[sum](3, 0) { with st = Keep[h](10) { drain[src, st, al, t]() } }
            })
        };

        event("== 4: a parse error");
        let bad = with bad_src = Corrupt[src](10) {
            with t = Catch { Ok<Int, ParseError>(with sum = Sum(0) { drain[bad_src, sum, al, t]() }) }
        };

        // Three digits per run: 108 (12+40+25+31), 254 (127 doubled),
        // 052 (12+40, then cancelled), 010 (the `x` at byte 10).
        code(kept) *% 1000000000 +% code(scaled) *% 1000000 +% code(head) *% 1000 +% code(bad)
    }
}

// `weir run examples/core/stream.w` prints:
//> outcome: value 108254052010
//> trace: == 1: filter, batch: 3 allocs released, batch: 2 allocs released, batch: 2 allocs released, producer: input closed, == 2: map, by swapping one handler, batch: 3 allocs released, batch: 2 allocs released, batch: 2 allocs released, producer: input closed, == 3: early termination, through the filter, head: enough; cancelling the producer, keep: passing the cancel on, producer: input closed, batch: 3 allocs released, head: producer stopped, == 4: a parse error, batch: 3 allocs released, producer: input closed, batch: 1 alloc released, catch: parse error
