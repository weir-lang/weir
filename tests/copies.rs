//! What a checkpoint holds (`M::bytes`, src/interp.rs; decisions 6771, 6774, 12300): a
//! checkpoint shares its run's chunked containers (`por::Chunks`), so the bytes the
//! exploration's room charges it are the chunks the run wrote since its last checkpoint and
//! what its own copy of the machine allocates. They are held to what dropping it frees, once
//! the run and every later checkpoint are gone, counted by this binary's own
//! `#[global_allocator]` (its own test target, so no other test shares the allocator), at every
//! checkpoint the first run of a program takes, for programs that each make one part of the
//! state large: threads, their clocks and frames, continuations and slot tables
//! (`examples/core/kvd.w`, `examples/bank/io_uring.weir`), and below, the shadows (with one
//! read and with several), objects, handler instances and their clause environments, raw
//! allocations, regions' lists, queues, slot tables and their wakers, atomics, mutexes and
//! `Arc`s with clocks, stacks of watched frames, running and parked, standard output, events
//! and answers. A copy made from a checkpoint, as a resumed
//! path makes one, shares the chunks: it allocates a fraction of what the checkpoint holds. The
//! same allocator shows a call's operands held inline (`interp::vals`). Tier `check`; the
//! mutation pass runs it (mutants/src/compile.rs `TARGETS`).

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::Path;

use weir::Analysis;
use weir::interp::{self, Limits};
use weir::package::FsLoader;

/// Counts the bytes this thread allocates and frees while `COUNT` is `Some`: each allocation's
/// size and what a reallocation grows by, each free's size and what a reallocation shrinks by.
struct Counting;

thread_local! {
    static COUNT: Cell<Option<(usize, usize)>> = const { Cell::new(None) };
}

fn count(allocated: usize, freed: usize) {
    // A thread being torn down has no count to add to.
    let _ = COUNT.try_with(|c| c.set(c.get().map(|(a, f)| (a + allocated, f + freed))));
}

// SAFETY: every call is passed to `System` unchanged; the count only reads the sizes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        count(l.size(), 0);
        unsafe { System.alloc(l) }
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        count(l.size(), 0);
        unsafe { System.alloc_zeroed(l) }
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        count(new.saturating_sub(l.size()), l.size().saturating_sub(new));
        unsafe { System.realloc(p, l, new) }
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        count(0, l.size());
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// The bytes `f` allocates and frees on this thread.
fn counted(f: &mut dyn FnMut()) -> (usize, usize) {
    COUNT.with(|c| c.set(Some((0, 0))));
    f();
    COUNT.with(|c| c.replace(None)).expect("counting")
}

/// The band the charge stays in, as a share of what dropping the checkpoint freed: from
/// `MANY_PARTS` in a checkpoint of many parts, from `ONE_PART` in one that a single part makes,
/// to `HIGH`. It walks what the checkpoint holds but for containers outside those parts and
/// what a frame owns beside itself, a kilobyte or so, which weighs too much below `LARGE`: a
/// checkpoint after the first holds only its copy's own allocations and the chunks the run
/// wrote since the last, 15 to 20 KB in these programs (0.95 on the raw program's at 18 KB).
/// In a checkpoint of one part, it reads that part's own accuracy.
const MANY_PARTS: f64 = 0.85;
const ONE_PART: f64 = 0.95;
const HIGH: f64 = 1.05;
const LARGE: usize = 32 << 10;

/// The most a copy made from a program's largest checkpoint allocates, as a share of that
/// checkpoint's charge, when the program's large part is chunked: the copy allocates the chunk
/// tables, the shadow index, the frames and the answers, not the chunks.
const COPIED: f64 = 0.5;

/// Every checkpoint of `src`'s first run past its `forced` answers whose drop frees `LARGE`
/// bytes or more, at least one, has its charge between `low` and `HIGH` of what its drop
/// freed; returns, for the checkpoint charged most, its charge and what a copy of it allocated.
fn within_band(path: &str, src: &str, forced: &[bool], low: f64) -> (usize, usize) {
    let an = Analysis::load(path, src, &FsLoader, Default::default());
    let idx = an
        .accepted()
        .unwrap_or_else(|| panic!("{path} is accepted"));
    let mut kept = Vec::new();
    interp::checkpoint_copies(
        &idx,
        "main",
        Limits::DEFAULT,
        forced,
        &mut |charge, copy, free| {
            let (copied, _) = counted(&mut || copy());
            let (_, freed) = counted(free);
            kept.push((charge, freed, copied));
        },
    );
    let large: Vec<&(usize, usize, usize)> = kept.iter().filter(|k| k.1 >= LARGE).collect();
    assert!(
        !large.is_empty(),
        "{path}: no checkpoint of {LARGE} bytes: {kept:?}"
    );
    let share = |&&(charge, freed, _): &&(usize, usize, usize)| charge as f64 / freed as f64;
    let shares: Vec<String> = (large.iter())
        .map(|k| format!("{}/{} = {:.3}", k.0, k.1, share(k)))
        .collect();
    assert!(
        large.iter().all(|k| (low..=HIGH).contains(&share(k))),
        "{path}: charge against freed, outside {low}..{HIGH}:\n{}",
        shares.join("\n")
    );
    let most = kept.iter().max_by_key(|k| k.0).expect("a checkpoint");
    (most.0, most.2)
}

/// `within_band`, where a copy of the largest checkpoint allocates at most `COPIED` of its
/// charge: the part the program makes large is shared.
fn shared(path: &str, src: &str, low: f64) {
    let (charge, copied) = within_band(path, src, &[], low);
    assert!(
        copied as f64 <= COPIED * charge as f64,
        "{path}: a copy allocated {copied} bytes of a checkpoint charged {charge}"
    );
}

/// `within_band` of the file at `path`, from the repository's root.
fn file_within_band(path: &str) {
    let full = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    let src = std::fs::read_to_string(&full).expect("read the example");
    within_band(&full.display().to_string(), &src, &[], MANY_PARTS);
}

/// The tail of each program below: a coin, then a loop that pays for the checkpoint after it.
const SPIN: &str = "fn spin(n: usize) -> Unit { for i in 0usize..n { } }\n";

/// Two server threads and a client over a slot table: clocks, frames, parked continuations.
#[test]
fn threads_and_their_clocks() {
    file_within_band("examples/core/kvd.w");
}

/// A bank over io_uring: continuations in flight, slot tables and their frames.
#[test]
fn continuations_and_slot_tables() {
    file_within_band("examples/bank/io_uring.weir");
}

/// Two threads each writing and reading back 2500 bytes of their own: 5000 shadows, each with
/// a read, so the shadow index is a base the copies share (`por::Layered`).
#[test]
fn shadows() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Unit; }}
handler Fork[th: Threads] for Go shared strict cross {{
    tail go() {{ () }}
    finally {{
        par[th] i in 0..2 {{
            let b: Array[2500] u8 = array_repeat(0u8, 2500);
            for j in 0usize..2500usize {{ let w = byte_put(array_view_mut(&mut b), j, 1u8); let r = byte_get(array_view(&b), j); () }}
        }}
    }}
}}
fn main[th: Threads]() -> Int {{
    with g = Fork[th] {{ g.go() }};
    let c = coin();
    spin(300usize);
    if c {{ 1 }} else {{ 0 }}
}}
"
    );
    shared("shadows.w", &src, ONE_PART);
}

/// An array of 1000 elements, its fields, and 20000 bytes.
#[test]
fn objects() {
    let zeros = vec!["0"; 1000].join(", ");
    let src = format!(
        "{SPIN}fn main() -> Int {{
    let a: Array[1000] Int = [{zeros}];
    let b: Array[20000] u8 = array_repeat(0u8, 20000);
    let c = coin();
    spin(300usize);
    if c {{ array_get(&a, 0usize) }} else {{ 0 }}
}}
"
    );
    shared("objects.w", &src, ONE_PART);
}

/// 500 handler instances of eight fields each.
#[test]
fn instances() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Int; }}
handler H(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int) for Go {{ tail go() {{ self.a }} }}
fn main() -> Int {{
    let n = 0;
    for i in 0usize..500usize {{ with g = H(1, 2, 3, 4, 5, 6, 7, 8) {{ n = n +% g.go() }} }};
    let c = coin();
    spin(300usize);
    if c {{ n }} else {{ 0 }}
}}
"
    );
    shared("instances.w", &src, ONE_PART);
}

/// `instances` with every field written: each instance also holds its fields' write stamps
/// (`Inst::stamps`, decision 7842).
#[test]
fn instances_written() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Int; }}
handler H(mut a: Int, mut b: Int, mut c: Int, mut d: Int, mut e: Int, mut f: Int, mut g: Int, mut h: Int) for Go {{
    tail go() {{ self.a = 1; self.b = 2; self.c = 3; self.d = 4; self.e = 5; self.f = 6; self.g = 7; self.h = 8; self.a }}
}}
fn main() -> Int {{
    let n = 0;
    for i in 0usize..500usize {{ with g = H(1, 2, 3, 4, 5, 6, 7, 8) {{ n = n +% g.go() }} }};
    let c = coin();
    spin(300usize);
    if c {{ n }} else {{ 0 }}
}}
"
    );
    shared("instances-written.w", &src, ONE_PART);
}

/// 2000 raw slots, written in order and interleaved: a B-tree in the copy.
#[test]
fn raw_allocations() {
    for writes in [
        "for i in 0usize..2000usize { unsafe { ptr_write(ptr_offset(p, i), 7) } };",
        "for i in 0usize..1000usize { unsafe { ptr_write(ptr_offset(p, i *% 2usize), 7) } };
    for i in 0usize..1000usize { unsafe { ptr_write(ptr_offset(p, i *% 2usize +% 1usize), 7) } };",
    ] {
        let src = format!(
            "{SPIN}fn main[al: Alloc]() -> Int {{
    let p = alloc_raw<Int>[al](2000usize);
    {writes}
    let c = coin();
    spin(300usize);
    unsafe {{ free_raw[al](p, 2000usize) }};
    if c {{ 1 }} else {{ 0 }}
}}
"
        );
        shared("raw.w", &src, ONE_PART);
    }
}

/// A slot table with 1000 waker slots, held at the checkpoint, and 300 slot tables, dropped.
#[test]
fn slot_tables_and_wakers() {
    let tail = "let c = coin(); spin(300usize); if c { 1 } else { 0 }";
    for (go, body) in [
        (
            "for i in 0usize..1000usize { let w = slot_new(self.s); () }",
            format!("with g = Table(slots[al]()) {{ g.go(); {tail} }}"),
        ),
        (
            "()",
            format!(
                "for i in 0usize..300usize {{ with g = Table(slots[al]()) {{ g.go() }} }}; {tail}"
            ),
        ),
    ] {
        let src = format!(
            "{SPIN}effect Go {{ tail op go() -> Unit; }}
handler Table(s: Slots[Unit, once]) for Go {{
    tail go() {{ {go} }}
    finally {{ slot_drop(self.s) }}
}}
fn main[al: Alloc]() -> Int {{
    {body}
}}
"
        );
        shared("tables.w", &src, ONE_PART);
    }
}

/// Atomics, each an object, an entry and the clock of its store: two threads making 500 each
/// (the entries), and 64 making 4 each, every clock as long as the threads are many (the
/// clocks).
#[test]
fn atomics_and_their_clocks() {
    for (threads, each) in [(2, 500), (64, 4)] {
        let src = format!(
            "{SPIN}effect Go {{ tail op go() -> Unit; }}
handler Fork[th: Threads] for Go shared strict cross {{
    tail go() {{ () }}
    finally {{
        par[th] i in 0..{threads} {{ for j in 0usize..{each}usize {{ let a = atomic(0); atomic_store(&a, 1, Release) }} }}
    }}
}}
fn main[th: Threads]() -> Int {{
    with g = Fork[th] {{ g.go() }};
    let c = coin();
    spin(300usize);
    if c {{ 1 }} else {{ 0 }}
}}
"
        );
        shared("atomics.w", &src, MANY_PARTS);
    }
}

/// 800 lines of standard output, and 800 events.
#[test]
fn output_and_events() {
    let line = "0123456789abcdef".repeat(4);
    for (sig, write) in [
        ("[o: Stdout]", format!("o.write(\"{}\\n\")", &line[1..])),
        ("", format!("event(\"{line}\")")),
    ] {
        let src = format!(
            "{SPIN}fn main{sig}() -> Int {{
    for i in 0usize..800usize {{ {write} }};
    let c = coin();
    spin(300usize);
    if c {{ 1 }} else {{ 0 }}
}}
"
        );
        within_band("output.w", &src, &[], ONE_PART);
    }
}

/// 30000 answers, given: the run's answers made and forced.
#[test]
fn answers() {
    let src = format!(
        "{SPIN}fn main() -> Int {{
    let n = 0;
    for i in 0usize..30000usize {{ if coin() {{ n = n +% 1 }} else {{ }} }};
    let c = coin();
    spin(300usize);
    if c {{ n }} else {{ 0 }}
}}
"
    );
    within_band("answers.w", &src, &[false; 30000], ONE_PART);
}

/// 2000 handlers that each parked their body in a queue (`Queue`, a `VecDeque` of values) and
/// resumed it from their `finally`: each queue keeps the buffer its push grew. A queue holds
/// only its handler's own continuations (R-ContCapture), one per task parked on it, so many
/// queues make the buffers large.
#[test]
fn queues_of_continuations() {
    let src = format!(
        "{SPIN}effect Park {{ once op park() -> Unit; }}
handler H(mut q: Queue[Unit, once]) for Park {{
    once park() cont k {{ push(self.q, k) }}
    finally {{ let j = pop(self.q); resume j(()); drop_empty(self.q) }}
}}
fn main() -> Int {{
    for i in 0usize..2000usize {{ with p = H(queue()) {{ p.park() }} }};
    let c = coin();
    spin(300usize);
    if c {{ 1 }} else {{ 0 }}
}}
"
    );
    shared("queues.w", &src, ONE_PART);
}

/// Regions' lists: a tracked arena's 2000 objects, each with its destructor, an arena's 2000
/// raw allocations, and 2000 tracked arenas of one object each, released, each keeping the
/// lists and chunks it grew.
#[test]
fn regions() {
    for make in [
        "let t = tracked_arena[al]();
    for i in 0usize..2000usize { let r = alloc_ref(t, D { k: 1 }); () };",
        "let t = arena[al]();
    with t { for i in 0usize..2000usize { let x = alloc_raw<u8>[t.alloc](1usize); () } };",
        "let t = arena[al]();
    for i in 0usize..2000usize { let u = tracked_arena[al](); let r = alloc_ref(u, D { k: 1 }); destroy u };",
    ] {
        let src = format!(
            "{SPIN}struct D: destruct {{ k: Int }} drop {{ () }}
fn main[al: Alloc]() -> Int {{
    {make}
    let c = coin();
    spin(300usize);
    destroy t;
    if c {{ 1 }} else {{ 0 }}
}}
"
        );
        shared("regions.w", &src, ONE_PART);
    }
}

/// 256 mutexes, each locked once by one of 64 threads: each holds the clock its unlock
/// released, as long as the threads are many.
#[test]
fn mutexes_and_their_clocks() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Unit; }}
handler Fork[th: Threads, l: Lock] for Go shared strict cross {{
    tail go() {{ () }}
    finally {{
        par[th] i in 0..64 {{
            for j in 0usize..4usize {{ let m = mutex(0); l.with_lock(&m, |p: &mut Int| -> Unit {{ *p = 1 }}); destroy m }}
        }}
    }}
}}
fn main[th: Threads, l: Lock]() -> Int {{
    with g = Fork[th, l] {{ g.go() }};
    let c = coin();
    spin(300usize);
    if c {{ 1 }} else {{ 0 }}
}}
"
    );
    within_band("mutexes.w", &src, &[], MANY_PARTS);
}

/// An `Arc` whose 64 clones each thread dropped: its object holds the clock their decrements
/// released, as long as the threads are many.
#[test]
fn an_arc_released_by_threads() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Int; }}
struct S: forget {{ v: Int }}
handler Fork[th: Threads, al: Alloc, fr: Free] for Go shared strict cross {{
    tail go() {{ 0 }}
    finally {{
        let a = arc[al](S {{ v: 1 }});
        par[th] i in 0..64 {{ let b = arc_clone(&a); destroy b }};
        let c = coin();
        spin(300usize);
        destroy a
    }}
}}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {{
    with g = Fork[th, al, fr] {{ g.go() }}
}}
"
    );
    shared("arc.w", &src, MANY_PARTS);
}

/// 500 instances of a handler, each holding its clause environment alone, which its drop
/// frees (`alone`): of 30 capabilities, a node each, and of 30 type parameters, one node and
/// the list of their arguments.
#[test]
fn instances_holding_their_environments() {
    let caps: Vec<String> = (1..=30).map(|k| format!("a{k}: Alloc")).collect();
    let uses: String = (1..=30)
        .map(|k| format!("let p{k} = alloc_raw<u8>[a{k}](1usize); unsafe {{ free_raw[a{k}](p{k}, 1usize) }}; "))
        .collect();
    let params: Vec<String> = (1..=30).map(|k| format!("T{k}")).collect();
    for (decl, sig, make) in [
        (
            format!(
                "[{}] for Go {{ tail go() {{ 1 }} tail touch() {{ {uses} }} }}",
                caps.join(", ")
            ),
            "[al: Alloc]",
            format!("[{}]", vec!["al"; 30].join(", ")),
        ),
        (
            format!(
                "<{}> for Go {{ tail go() {{ 1 }} tail touch() {{ () }} }}",
                params.join(", ")
            ),
            "",
            format!("<{}>", vec!["Int"; 30].join(", ")),
        ),
    ] {
        let src = format!(
            "{SPIN}effect Go {{ tail op go() -> Int; tail op touch() -> Unit; }}
handler H{decl}
fn main{sig}() -> Int {{
    let n = 0;
    for i in 0usize..500usize {{ with g = H{make} {{ n = n +% g.go() }} }};
    let c = coin();
    spin(300usize);
    if c {{ n }} else {{ 0 }}
}}
"
        );
        shared("envs.w", &src, ONE_PART);
    }
}

/// Two threads each reading the same 2500 bytes: 2500 shadows, each with reads of two strands
/// (`Reads::Many`).
#[test]
fn shadows_read_by_two_threads() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Unit; }}
handler Fork[th: Threads] for Go shared strict cross {{
    tail go() {{ () }}
    finally {{
        let b: Array[2500] u8 = array_repeat(0u8, 2500);
        par[th] i in 0..2 {{ for j in 0usize..2500usize {{ let r = byte_get(array_view(&b), j); () }} }}
    }}
}}
fn main[th: Threads]() -> Int {{
    with g = Fork[th] {{ g.go() }};
    let c = coin();
    spin(300usize);
    if c {{ 1 }} else {{ 0 }}
}}
"
    );
    shared("shadows-read.w", &src, ONE_PART);
}

/// What `a_stack_of_watched_frames` and its parked form nest at each level: 20 `within`
/// blocks, each a watched frame.
fn within_20(call: &str) -> String {
    format!("{}{call} {}", "within soft { ".repeat(20), "} ".repeat(20))
}

/// A recursion 300 deep, each level a bounded call and 20 `within` blocks, binding nothing but
/// the capability (a handler counts the levels): the stack's frames and the index of its
/// watched ones (`Stack::bytes`). A frame's bindings are what it owns beside itself, which the
/// charge leaves out: here one node a level, under 5% of the frames.
#[test]
fn a_stack_of_watched_frames() {
    let nest = within_20("r[c]()");
    let src = format!(
        "{SPIN}effect Ctr {{ tail op down() -> Bool; }}
handler C(mut n: Int) for Ctr {{ tail down() {{ self.n = self.n -% 1; self.n > 0 }} }}
limit soft = names only {{Ctr}} ground {{diverge}};
fn r[c: Ctr]() -> Int within soft {{
    if c.down() {{ {nest} }} else {{ let x = coin(); spin(300usize); if x {{ 1 }} else {{ 0 }} }}
}}
fn main() -> Int {{ with c = C(300) {{ r[c]() }} }}
"
    );
    within_band("watched.w", &src, &[], ONE_PART);
}

/// `a_stack_of_watched_frames` parked: a thread's coin while the stack that started it waits
/// at its `par` (`Sim`'s frames and watched index).
#[test]
fn a_parked_stack_of_watched_frames() {
    let nest = within_20("r[c, g]()");
    let src = format!(
        "{SPIN}effect Ctr {{ tail op down() -> Bool; }}
handler C(mut n: Int) for Ctr {{ tail down() {{ self.n = self.n -% 1; self.n > 0 }} }}
effect Go {{ tail op go() -> Int; }}
handler Fork[th: Threads] for Go shared strict cross {{
    tail go() {{
        par[th] i in 0..2 {{ if i == 1 {{ let c = coin(); spin(300usize) }} else {{ () }} }};
        0
    }}
}}
limit soft = names only {{Ctr, Go, Threads}} ground {{diverge, heap, block, thread}};
fn r[c: Ctr, g: Go]() -> Int within soft {{
    if c.down() {{ {nest} }} else {{ g.go() }}
}}
fn main[th: Threads]() -> Int {{ with c = C(300) {{ with g = Fork[th] {{ r[c, g]() }} }} }}
"
    );
    shared("parked.w", &src, ONE_PART);
}

/// 300 slot tables live at once, one in each frame of a recursion, each with a slot: the
/// tables' wakers and the chunk of their slot arrays.
#[test]
fn live_slot_tables() {
    let src = format!(
        "{SPIN}effect Go {{ tail op go() -> Unit; }}
handler Table(s: Slots[Unit, once]) for Go {{
    tail go() {{ let w = slot_new(self.s); () }}
    finally {{ slot_drop(self.s) }}
}}
fn deep[al: Alloc](n: usize) -> Int {{
    if n == 0usize {{ let c = coin(); spin(300usize); if c {{ 1 }} else {{ 0 }} }}
    else {{ with g = Table(slots[al]()) {{ g.go(); deep[al](n -% 1usize) }} }}
}}
fn main[al: Alloc]() -> Int {{ deep[al](300usize) }}
"
    );
    within_band("live-tables.w", &src, &[], ONE_PART);
}

/// A call's operand values and capability arguments are held inline up to two each
/// (src/interp/vals.rs): an iteration adding by a call of a built-in with two operands and a
/// capability, `add[p](s, sub[p](1, 0))`, allocates what one adding by a call on two leaves
/// does, `add[p](s, 1)`, which a fused step takes with no operand list (`M::fused_call`): the
/// bytes 100 more iterations allocate are the same.
#[test]
fn a_call_of_two_operands_and_a_capability_allocates_nothing() {
    let allocated = |add: &str, n: usize| {
        let src = format!(
            "fn main[p: Panic]() -> Int {{ let s = 0; for i in 0usize..{n}usize {{ s = {add}; }}; s }}\n"
        );
        let an = Analysis::new("calls.w", &src);
        let idx = an.accepted().expect("the loop is accepted");
        let mut ran = None;
        let (bytes, _) = counted(&mut || {
            ran = Some(interp::run_path(
                &idx,
                "main",
                Limits::DEFAULT,
                interp::Forced::Made(&[]),
                None,
            ));
        });
        let (run, _) = ran.expect("a run");
        assert!(
            format!("{run:?}").contains(&format!("Value(\"{n}\")")),
            "{run:?}"
        );
        bytes
    };
    // A first pair makes what a process makes once per expression reached: the mutation pass's
    // reach records, 8 bytes for one a single iteration never evaluates.
    let more = |add: &str| {
        let grown = || allocated(add, 200) as i64 - allocated(add, 100) as i64;
        grown();
        grown()
    };
    assert_eq!(more("add[p](s, sub[p](1, 0))"), more("add[p](s, 1)"));
}
