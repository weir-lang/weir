//! `weir explore`'s summary and exit codes (docs/commands.md: 0 outcome, 1 diagnostics,
//! 3 violation, 4 inconclusive, 8 a step outside the check's run-order graph with
//! `--conform`): the per-outcome tallies, the inconclusive count, the violating path, the
//! `--max-paths`, `--max-fuel` (one run's or path's fuel) and `--total-fuel` budgets and the
//! conformance misses, which no corpus case reads,
//! and the default path `weir run --unchecked` takes to a `cross` task's race (decision 2550).
//! A searched world's pauses (systems.md §21.17): where their points are, the paths they add,
//! their `p` items replayed, explained and traced (`tests/cli/pause-{points,mixed,killed}.weir`,
//! `pause-beside-nested.weir`,
//! and `tests/std/search_{lost_update,net_cancel_ready}.weir`), which the mutation pass runs
//! here; and the `pick` an explanation names by the task it ran ahead.
//! `weir interface` and `--check` (0 printed or unchanged, 1 diagnostics, 2 unreadable
//! artifact, 6 a `pub` interface differs) against the fixture `tests/cli/interface.{w,iface}`,
//! `--diff` between two versions of it (each class, 6 when a `pub` item may break a caller),
//! and a handler's facts. `weir fmt --write` replaces a file whole or not at all; `weir fmt
//! --check` prints a non-canonical file's diff against its layout; both over directories and
//! several paths, and the exit they end with.
//! W-Hole's notes against `tests/cli/hole{,_types,_caps}.{weir,check}` and, in Core W's
//! spellings, `hole_core.{w,check}`, which no corpus case reads.
//! `weir query`'s answers and exit codes (0, 1 diagnostics, 2 unknown target) on the fixture
//! `tests/cli/query.weir`. `--format json` against
//! `tests/cli/diagnostics-{cap,edge,dyn,fs,canonical,surface-fix,rewrite}.{weir,json}`;
//! a surface program's messages in surface names. Packages (R-Interface, R-UnsafePackage,
//! `--bless`, the declared entries callers read, headers, fix texts, `check --lib`) on scratch
//! packages and the fixtures under `tests/cli/pkg`; dependencies (`dep` lines, `weir fetch`,
//! `weir.lock`, R-Ceiling, R-UnsafeDep, R-DepCycle, R-DepName, R-DepSource, R-Lock) on scratch
//! packages and local `file://` git repositories, and tutorial lesson 18's dependency outputs.
//! `weir test`'s per-test report, `--explore`, `--filter`
//! and exit codes (0 every test passed, 1 diagnostics, 4 inconclusive, 9 an unwind or halt).
//! `weir run file -- args`: `examples/wc.weir` over files in a scratch directory, its program
//! status as `weir run`'s exit code. `weir explore` and `weir test` over the host's files through
//! their overlay (`tests/cli/{append,overlay}.weir`), which `weir run` writes instead. `weir
//! doc` on the package `tests/cli/doc/pkg` against its golden pages `tests/cli/doc/*.md`, its
//! HTML, stdout and exit codes.
//! `weir --help` and each command's (stdout, exit 0), their usage as docs/commands.md repeats it,
//! an unknown command and a usage error (one line and that command's usage, exit 2), `weir
//! --version`, and `weir check`'s hint on a library.
//! `mut_gate` (`tests/cli/mut_gate.rs`): what interpreter mutants the corpus cannot see changed
//! in trace steps, fuel, `weir run`'s input, environment and host files, and explanations.
//! `cost` (`tests/cli/cost.rs`): checking array literals costs instructions linear in their length,
//! and the front end's passes (parse, diagnostics, kernel export, printing) linear in the items.
//! `host_map` (`tests/cli/host_map.rs`): `weir run`'s `Dir::map` of host files, its refusals
//! under an address-space and a cgroup limit, its fuel and its lease's length.
//! `skill` (`tests/cli/skill.rs`): what `skills/weir/SKILL.md` names exists, and `weir doc
//! <name>` and `weir doc --search`, which it sends its reader to.

mod common;

use std::ffi::OsStr;
use std::path::Path;
use std::process::Command;

use common::{OutputWithin, Scratch};
use weir::Analysis;
use weir::package::FsLoader;
use weir::query::Query;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// `weir <args>` run in `cwd`: (exit code, stdout, stderr).
fn weir_in<S: AsRef<OsStr>>(cwd: &Path, args: &[S]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(cwd)
        .args(args)
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

/// `weir <args> <name>` on `src` saved as `name` in a scratch directory: (exit code, stdout,
/// stderr).
fn run(name: &str, src: &str, args: &[&str]) -> (i32, String, String) {
    let dir = Scratch::new("cli");
    std::fs::write(dir.join(name), src).expect("write program");
    let mut all = args.to_vec();
    all.push(name);
    weir_in(dir.path(), &all)
}

/// `run`'s (exit code, stdout).
fn weir(name: &str, src: &str, args: &[&str]) -> (i32, String) {
    let (code, out, _) = run(name, src, args);
    (code, out)
}

const COINS: &str = "fn main() -> Int { if coin() { 1 } else { if coin() { 1 } else { 2 } } }\n";

/// With no `--progress` and standard error no terminal, `weir explore` prints no progress line.
#[test]
fn explore_all_outcomes() {
    let (code, out, err) = run("outcomes.w", COINS, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 3 (all), inconclusive: 0\n\
         outcome: every path ends in an outcome\n  \
         value 2: 1 paths\n  \
         value 1: 2 paths\n"
    );
    assert_eq!(err, "");
}

/// An owner's backing run uncharged inside a bounded extent is reported with its atom and its
/// clause row (R-BoundSupply clause 7); an atom in both prints once (round r6400's report).
#[test]
fn bound_supply_lists_each_atom_once() {
    let src = "struct V: forget { x: Int }
handler Loud[up: Alloc, o: Stdout]() for Alloc shared region up {
    tail alloc(l: Layout) { o.write(\"a\"); up.alloc(l) }
    tail free(p: Mem[_]) { o.write(\"f\"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
limit fr = names only {Free} ground {};
fn g(a: Arena) -> Int within fr { let q = alloc_ref(a, V { x: 1 }); let r = q.x; destroy a; r }
fn main[al: Alloc, s: Stdout]() -> Int {
    with lb = Loud[al, s]() { g(arena[lb]()) }
}
";
    let (code, _, err) = run("atom_once.w", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "its atom and clause row {Alloc, heap, block, io, halt, Stdout} are not within `fr`"
        ),
        "{err}"
    );
}

/// A handed-out borrow of handler state names R-HandOut clause 8, and its rewrites (a copy, or
/// lending inward through a callback), only where that clause refused it: a `resume` value
/// handing on the state's `&mut` field, which a clause may write through, carries the hint; a
/// `once` clause's value borrowing a field no clause writes outlives the handler anyway, and
/// does not.
#[test]
fn state_handout_names_clause_8_only_where_it_refused() {
    let clause8 = "no borrow of state a clause may write leaves its clause (R-HandOut clause 8)";
    for (case, hinted) in [
        ("R-handout-state-lend-mut-field-resume", true),
        ("R-clause-value-borrows-state", false),
    ] {
        let src =
            std::fs::read_to_string(format!("{ROOT}/tests/corpus/reject/{case}.w")).expect("case");
        let (code, _, err) = run("main.w", &src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{case}: {err}");
        assert!(err.contains("error[R-HandOut]"), "{case}: {err}");
        assert_eq!(err.contains(clause8), hinted, "{case}: {err}");
    }
}

/// An array borrow where a byte view is expected (a `&Slice u8` or `&mut Slice u8` parameter,
/// `event`'s operand) and a call of a retired byte built-in each say what to write and carry
/// it as the fix (decision 14974); an `&` borrow where an `&mut` view is expected has no view to
/// suggest. tests/fixes.rs applies these fixes; this test pins their text.
#[test]
fn array_view_and_retired_byte_fixes_name_their_rewrite() {
    let src = "fn len(s: &Slice u8) -> usize { bytes_len(s) }
fn put(s: &mut Slice u8) -> Unit { () }
fn via(r: &mut Array[4] u8) -> usize { len(r) }
fn main() -> usize {
    let b: Array[4] u8 = array_repeat(0u8, 4usize);
    let n = len(&b);
    let m = len(&mut b);
    put(&mut b);
    put(&b);
    event(&b);
    event(&mut b);
    let c = bytes_new(4usize);
    let d = slice_bytes(array_view(&c));
    n +% m +% bytes_len(d) +% via(&mut b)
}
";
    let (code, _, err) = run("views.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let view = |at: &str, want: &str, found: &str, fix: &str| {
        format!(
            "views.w:{at}: error[W-Type]: expected `{want}`, found `{found}`; view its elements: \
             `{fix}`\nviews.w:{at}: help: write `{fix}`\n"
        )
    };
    let event = |at: &str, found: &str| {
        format!(
            "views.w:{at}: error[W-Type]: `event` takes a `Str` or a byte view, found `{found}`; \
             view its elements: `array_view(&b)`\nviews.w:{at}: help: write `array_view(&b)`\n"
        )
    };
    let retired = |at: &str, name: &str, fix: &str| {
        format!(
            "views.w:{at}: error[W-Name]: `{name}` is retired: Core W's bytes are `Array[n] u8` \
             and `Slice u8`: write `{fix}`\nviews.w:{at}: help: write `{fix}`\n"
        )
    };
    let want = [
        view("3:44", "&Slice u8", "&mut Array[4] u8", "array_view(&*r)"),
        view("6:17", "&Slice u8", "&Array[4] u8", "array_view(&b)"),
        view("7:17", "&Slice u8", "&mut Array[4] u8", "array_view(&b)"),
        view(
            "8:9",
            "&mut Slice u8",
            "&mut Array[4] u8",
            "array_view_mut(&mut b)",
        ),
        "views.w:9:9: error[W-Type]: expected `&mut Slice u8`, found `&Array[4] u8`\n".to_string(),
        event("10:11", "&Array[4] u8"),
        event("11:11", "&mut Array[4] u8"),
        retired("12:13", "bytes_new", "array_repeat(0u8, 4usize)"),
        retired("13:13", "slice_bytes", "array_view(&c)"),
    ]
    .concat();
    assert_eq!(err, want);
}

/// The handle cells a type holds (`holder_positions`' `Cell` positions) depend on the bounds of
/// the type parameters in scope: two functions over one `Rc` cell type, each storing a value of
/// the parameter the other bounds `owned`, are each R-Store at their own store, whichever is
/// checked first (a list kept across their scopes dropped the second).
#[test]
fn rc_cell_stores_under_crossed_owned_bounds_are_each_reported() {
    let src = "struct Two<A, B>: forget { a: A, b: B }
fn put<T: copy>[Lock: Lock](m: &Mutex[Option<T>], r: &T) -> Unit {
    Lock.with_lock(m, |o: &mut Option<T>| -> Unit { let old = replace(o, Some<T>(*r)); destroy old; });
}
fn second<T: copy owned, U: copy>[al: Alloc, Lock: Lock](v: U) -> U {
    let c: Rc[_] Two<Mutex[Option<T>], Mutex[Option<U>]> = rc[al](Two<Mutex[Option<T>], Mutex[Option<U>]> { a: mutex<Option<T>>(None<T>()), b: mutex<Option<U>>(None<U>()) });
    let x = v;
    put<U>[Lock](&(*c).b, &x);
    destroy c;
    v
}
fn first<T: copy, U: copy owned>[al: Alloc, Lock: Lock](v: T) -> T {
    let c: Rc[_] Two<Mutex[Option<T>], Mutex[Option<U>]> = rc[al](Two<Mutex[Option<T>], Mutex[Option<U>]> { a: mutex<Option<T>>(None<T>()), b: mutex<Option<U>>(None<U>()) });
    let x = v;
    put<T>[Lock](&(*c).a, &x);
    destroy c;
    v
}
fn main[al: Alloc, Lock: Lock]() -> Int { first<Int, Int>[al, Lock](7) +% second<Int, Int>[al, Lock](7) }
";
    let (code, _, err) = run("main.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:8:5: error[R-Store]: this call may store a borrow into a `Mutex`")
            && err.contains("main.w:5:33: help: declare `U: copy owned`")
            && err.contains(
                "main.w:15:5: error[R-Store]: this call may store a borrow into a `Mutex`"
            )
            && err.contains("main.w:12:17: help: declare `T: copy owned`"),
        "{err}"
    );
}

/// A capability seen as each of two effects it includes, by two drop glues in one unit, is
/// judged against each glue's own effect's ops (`view_as`): the second glue's `park`, a `once`
/// clause that cancels, fails its inferred `linear`, though the first glue's effect has no
/// `park`.
#[test]
fn one_capability_viewed_as_two_included_effects_keeps_each_effects_ops() {
    let src = "effect P { tail op p() -> Unit; }
effect M : P { once op park() -> Unit; }
effect A : M { tail op a() -> Unit; }
handler H for A { tail p() { () } once park() cont k { cancel k } tail a() { () } }
struct G1: destruct {} drop[q: P] { q.p() }
struct G2: destruct {} drop[c: M] { c.park() }
fn main() -> Unit {
    with h = H {
        let g1 = G1 {};
        destroy[h] g1;
        let g2 = G2 {};
        destroy[h] g2
    }
}
";
    let (code, _, err) = run("main.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:12:9: error[R-Bound]: the `A` capability supplied for `c` does not satisfy the drop glue of `G2`'s bound: it supplies `park: once`; `c.park: linear` required"),
        "{err}"
    );
}

/// A fielded handler of a trait effect handing out what its field borrows, from an op declaring
/// no origins, is told so: the handler's fields, not an outer capability (R-HandOut clause 5).
#[test]
fn trait_handler_field_hand_out_names_the_fields() {
    let src = std::fs::read_to_string(format!(
        "{ROOT}/tests/corpus/reject/R-handout-trait-fielded-lends-field.w"
    ))
    .expect("case");
    let (code, _, err) = run("main.w", &src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("error[R-HandOut]: clause `slot` may hand out what `TH`'s fields borrow")
            && err.contains("a trait effect's op declaring no origins lends only"),
        "{err}"
    );
}

/// A store of a borrow of glue's own local into a field of `*self` names handler storage, not a
/// capability's lent state: the two messages of R-Store at a store into the seam (`gain_origins`).
#[test]
fn self_store_names_self_not_a_capability() {
    let src = std::fs::read_to_string(format!(
        "{ROOT}/tests/corpus/reject/R-glue-replace-field-local-borrow.w"
    ))
    .expect("case");
    let (code, _, err) = run("main.w", &src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "error[R-Store]: this may store a borrow of `x` into `self` or what its fields borrow, which outlive this code"
        ) && !err.contains("a capability this code was handed"),
        "{err}"
    );
}

/// A call that may store a borrow into a `Mutex` in two `Rc` cells past their handles, each
/// payload holding borrows only inside values of one type parameter `T`, suggests the one
/// bound that keeps both borrow-free: `T: owned`, with its fix, as for one cell.
#[test]
fn rc_cell_store_suggests_the_bound_every_cell_shares() {
    let src = std::fs::read_to_string(format!(
        "{ROOT}/tests/corpus/reject/R-store-lock-generic-two-cells.w"
    ))
    .expect("case");
    let (code, _, err) = run("main.w", &src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:11:5: error[R-Store]: this call may store a borrow into a `Mutex` in an `Rc` or `Arc` cell")
            && err.contains("declare `T: owned` (no borrow inside it")
            && err.contains("main.w:8:15: help: declare `T: copy owned`"),
        "{err}"
    );
}

/// `with_lock`'s call of a callback given by name names it as a call by name does (R-Envelope
/// clause 8, `fn_value_call`): a `let`-bound closure's envelope entry and a callback
/// parameter's are reported as `g`'s and `f`'s, not an anonymous callback's (decision 7270).
#[test]
fn with_lock_names_its_callback() {
    let head = "extern \"C\" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
";
    let bound = format!(
        "{head}fn main[lk: Lock, al: Alloc]() -> Int {{
    with bk = Bk[al] {{
        let a = arena[bk]();
        let g: fn(&mut Arena) -> Unit within soft = |x: &mut Arena| -> Unit {{ let q = alloc_ref(*x, Q {{ x: 1 }}); () }};
        let m = mutex<Arena>(a);
        lk.with_lock(&m, g);
        destroy m;
        1
    }}
}}
"
    );
    let (code, _, err) = run("lock_let.w", &bound, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "lock_let.w:10:9: error[R-BoundSupply]: `g` has envelope `soft`, but its call here runs the `Alloc` capability `bk` of what its arguments carry"
        ),
        "{err}"
    );
    let param = format!(
        "{head}fn app[lk: Lock, al: Alloc](f: fn(&mut Arena) -> Unit within soft) -> Int {{
    with bk = Bk[al] {{
        let a = arena[bk]();
        let m = mutex<Arena>(a);
        lk.with_lock(&m, f);
        destroy m;
        1
    }}
}}
fn main[lk: Lock, al: Alloc]() -> Int {{ app[lk, al](|x: &mut Arena| -> Unit {{ let q = alloc_ref(*x, Q {{ x: 1 }}); () }}) }}
"
    );
    let (code, _, err) = run("lock_param.w", &param, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "lock_param.w:9:9: error[R-BoundSupply]: `f` runs within `soft`, but argument 1 carries the `Alloc` capability"
        ),
        "{err}"
    );
}

/// A call of a closure bound by a typed `let` reports only what its run adds beyond what the
/// literal did (`envelope_ran`, R-Envelope clause 12): an atom the literal already charges is
/// reported where it met the type, once, not again by the call at the same site, which the
/// corpus's (rule, line) sets cannot tell apart (decision 7270).
#[test]
fn envelope_call_reports_only_what_its_run_adds() {
    let src = "effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
limit none = names only {};
fn main() -> Int {
    with l = LgF {
        let g: fn() -> Unit within none = || -> Unit {
            l.lg(1)
        };
        g();
        1
    }
}
";
    let (code, _, err) = run("env_once.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err.matches("error[").count(),
        1,
        "only the closure's residual at the `let`: {err}"
    );
    assert!(
        err.contains("env_once.w:7:13: error[R-Envelope]: the closure bound to `g` has envelope `none`, but its residual row contains `Lg`"),
        "{err}"
    );
}

/// `simd_bitcast` to an ill-formed vector type (too wide, or a lane count no power of two)
/// reports the type once, not again as a size its operand's bytes do not match, which the
/// corpus's (rule, line) sets cannot tell apart.
#[test]
fn bitcast_to_an_ill_formed_vector_reports_it_once() {
    let src = "fn main() -> Int {
    let v = simd_splat<Simd[16] u8>(1u8);
    let a = simd_bitcast<Simd[128] u8>(v);
    let b = simd_bitcast<Simd[3] u8>(v);
    0
}
";
    let (code, _, err) = run("bitcast_once.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 2, "one per bitcast: {err}");
    assert!(
        err.contains("bitcast_once.w:3:26: error[W-Type]: `Simd[128] u8`"),
        "{err}"
    );
    assert!(
        err.contains("bitcast_once.w:4:26: error[W-Type]: `Simd[3] u8`"),
        "{err}"
    );
}

/// Issue #1: an arm no value reaches is a warning (design decision 91). `weir check` prints it
/// on standard error, where errors go, and answers `ok` with exit 0; `run`, `elaborate` and
/// `build` print it there and proceed as without it; `--format json` lists it with severity
/// `warning` and exits 0. No flag turns a warning into an error.
#[test]
fn an_unreachable_arm_is_a_warning_that_changes_no_exit() {
    let src = "fn func(val: Bool) {
    match val {
        false => (),
        true => (),
        false => (),
    }
}

fn main() { func(true) }
";
    let warning = "unreachable.weir:5:9: warning[S-Match]: unreachable pattern: earlier arms \
                   match everything it does\n";
    let (code, out, err) = run("unreachable.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str(), err.as_str()), (0, "ok\n", warning));
    let (code, _, err) = run("unreachable.weir", src, &["run", "--format", "short"]);
    assert_eq!((code, err.as_str()), (0, warning));
    let (code, out, err) = run("unreachable.weir", src, &["elaborate", "--format", "short"]);
    assert_eq!((code, err.as_str()), (0, warning), "{out}");
    let (code, json, _) = run("unreachable.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 0, "{json}");
    assert!(json.contains("\"severity\":\"warning\""), "{json}");
    assert!(!json.contains("\"severity\":\"error\""), "{json}");
    let (code, _, err) = run(
        "unreachable.weir",
        src,
        &["build", "--format", "short", "--emit-llvm"],
    );
    assert_eq!((code, err.as_str()), (0, warning));
}

/// Code that does nothing is listed by `weir check --format json` with its fix, machine-
/// applicable where removing it is mechanical (design decision 91): the unused import's line,
/// from its start whichever line it is on and with the blanks around it, or the `use` alone
/// beside a comment, the `mut` of a field no clause writes, the binder
/// renamed `_x`, where it is assigned too; an unused item's has none.
#[test]
fn unused_code_warnings_carry_their_fixes_in_json() {
    use weir::json::Json;
    let src = "use std::cmp::{min};\nuse std::cmp::{max}; \nuse std::cmp::{Order}; // spare\n    use std::cmp::{Ord};\neffect Tick { fn tick() -> Int; }\nhandler Count(mut n: Int) for Tick {\n    fn tick() { self.n }\n}\nfn dead() -> Int { min(1, 2) }\nfn main() -> Int {\n    let unused = 1;\n    let set = 1;\n    set = 2;\n    with Count(0) { Tick.tick() }\n}\n";
    let (code, json, _) = run("lint.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 0, "{json}");
    let doc = Json::parse(&json).expect("json");
    let at = |l: &Json, k| (l.get(k).and_then(Json::as_i64)).unwrap_or(-1);
    let shown = |d: &Json| {
        let p = d.get("primary").expect("primary");
        let mut s = format!(
            "{} {}:{}",
            d.get("code").and_then(Json::as_str).unwrap_or(""),
            at(p, "line"),
            at(p, "col")
        );
        for f in d.get("fixes").and_then(Json::as_arr).unwrap_or_default() {
            s += &format!(" {}", f.get("class").and_then(Json::as_str).unwrap_or(""));
            for e in f.get("edits").and_then(Json::as_arr).unwrap_or_default() {
                let l = e.get("location").expect("location");
                let new = e.get("new_text").and_then(Json::as_str).unwrap_or("");
                let (a, b) = (
                    (at(l, "line"), at(l, "col")),
                    (at(l, "end_line"), at(l, "end_col")),
                );
                s += &format!(" {}:{}-{}:{} {new:?}", a.0, a.1, b.0, b.1);
            }
        }
        s
    };
    let got: Vec<String> = (doc.get("diagnostics").and_then(Json::as_arr))
        .expect("diagnostics")
        .iter()
        .map(shown)
        .collect();
    assert_eq!(
        got,
        [
            "S-UnusedImport 2:16 machine-applicable 2:1-3:1 \"\"",
            "S-UnusedImport 3:16 machine-applicable 3:1-3:23 \"\"",
            "S-UnusedImport 4:20 machine-applicable 4:1-5:1 \"\"",
            "S-UnusedMut 6:15 machine-applicable 6:15-6:19 \"\"",
            "S-UnusedItem 9:4",
            "S-UnusedVar 11:9 machine-applicable 11:9-11:9 \"_\"",
            "S-UnusedVar 12:9 machine-applicable 13:5-13:5 \"_\" 12:9-12:9 \"_\"",
        ]
    );
    // `S-UnusedMut` points at the `mut` alone, not the whole field.
    let unused_mut = (doc
        .get("diagnostics")
        .and_then(Json::as_arr)
        .unwrap_or_default()
        .iter())
    .find(|d| d.get("code").and_then(Json::as_str) == Some("S-UnusedMut"))
    .and_then(|d| d.get("primary"))
    .map(|p| {
        (
            at(p, "line"),
            at(p, "col"),
            at(p, "end_line"),
            at(p, "end_col"),
        )
    });
    assert_eq!(unused_mut, Some((6, 15, 6, 18)));
}

/// An unused name of a `use` list written `name as alias` is cut from `name`, with its comma:
/// the fix leaves `use std::cmp::{max};`.
#[test]
fn an_unused_alias_in_a_list_is_cut_whole() {
    let src = "use std::cmp::{min as lo, max};\nfn main() -> Int { max(1, 2) }\n";
    let (code, json, err) = run("alias.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        json.contains(
            "\"edits\":[{\"location\":{\"file\":\"alias.weir\",\"line\":1,\"col\":16,\"end_line\":1,\"end_col\":27},\"new_text\":\"\"}]"
        ),
        "{json}"
    );
}

/// A library's `pub` items are its roots: `weir check --lib` of one with no `main` and no `impl`
/// reports the private function none of them reaches.
#[test]
fn a_library_reports_what_its_pub_items_do_not_reach() {
    let src = "pub fn api() -> Int {\n    1\n}\n\nfn spare() -> Int {\n    2\n}\n";
    let (code, out, err) = run("lib.weir", src, &["check", "--lib", "--format", "short"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    assert!(
        err.starts_with("lib.weir:5:4: warning[S-UnusedItem]: function `spare` is never used"),
        "{err}"
    );
}

/// An export is C's to call, and what it calls is used: neither is S-UnusedItem.
#[test]
fn an_export_is_a_use() {
    let src = "export \"C\" fn on_row() -> Int {\n    helper()\n}\n\nfn helper() -> Int {\n    1\n}\n\nfn main() -> Int {\n    0\n}\n";
    let (code, out, err) = run("ex.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str(), err.as_str()), (0, "ok\n", ""));
}

/// An export is the entry's package's to declare (W-Export clause 4): checked itself, a package
/// may export; loaded as a dependency, its export is refused at the item, whatever calls it.
#[test]
fn a_dependency_exports_nothing() {
    let dir = Scratch::new("deps-export");
    let area = "pub export \"C\" fn square(x: Int) -> Int link \"geo_square\" {\n    x *% x\n}\n";
    let geo = dir.join("geometry");
    dep_package(&geo, "package geometry\n", ("area.weir", area));
    let (code, _, err) = weir_in(&geo, &["check", "--lib", "--format", "short", "area.weir"]);
    assert_eq!(code, 0, "{err}");
    let main = "use geo::area::{square};\n\nfn main() -> Int {\n    square(3)\n}\n";
    let shop = dir.join("shop");
    write_tree(
        &shop,
        &[
            ("weir.pkg", "package shop\ndep geo path ../geometry\n"),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("../geometry/area.weir:1:1: error[W-Export]: `geometry::area::square` is an export of `geometry`, a dependency"),
        "{err}"
    );
}

/// A library has no `main`, so it may link the start of the program it goes into, as a runtime
/// does (W-Link clause 3); a program that has one may not, nor may either export the name.
#[test]
fn a_library_links_its_programs_main() {
    let start = "extern \"C\" fn start(n: i32) -> i32 link \"main\" { n }\npub fn go() -> i32 { start(1i32) }\n";
    let (code, _, err) = run("lib.weir", start, &["check", "--lib"]);
    assert_eq!(code, 0, "{err}");
    let own = format!("{start}fn main() -> i32 {{ go() }}\n");
    let (code, _, err) = run("own.weir", &own, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("own.weir:1:1: error[W-Link]"), "{err}");
    let export = "export \"C\" fn start(n: i32) -> i32 link \"main\" { n }\n";
    let (code, _, err) = run("ex.weir", export, &["check", "--lib", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("ex.weir:1:1: error[W-Export]"), "{err}");
    let kept = "static START: i32 link \"main\";\n";
    let (code, _, err) = run("st.weir", kept, &["check", "--lib", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("st.weir:1:1: error[W-Link]"), "{err}");
}

/// A trait method's fact may not read `Self::K` or a type parameter's `T::K` as a constant: each
/// is `S-Name` saying a fact's constant part is read at module scope, not an unknown type.
#[test]
fn a_trait_type_parameter_in_a_fact_is_no_constant() {
    let src = "trait Sz<T> {\n    fn n(&self, x: T) -> usize ensures result <= Self::K;\n    fn m(&self, x: T) -> usize ensures result <= T::K;\n}\nfn main() -> usize { 0 }\n";
    let (code, _, err) = run("tp.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let named: Vec<&str> = (err.lines())
        .filter(|l| l.contains("error[S-Name]"))
        .map(|l| l.split_once(": error[S-Name]: ").map_or(l, |(_, m)| m))
        .map(|m| m.split_once(';').map_or(m, |(head, _)| head))
        .collect();
    assert_eq!(
        named,
        ["`Self` is no constant", "`T` is no constant"],
        "{err}"
    );
}

/// `runtime sealed` in the entry's manifest: its binary reads no `WEIR_` variable; the line in a
/// dependency's does nothing.
#[test]
fn package_sealed_binary_reads_no_weir_variable() {
    let dir = Scratch::new("cli-sealed");
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a package")).expect("mkdir");
        std::fs::write(at, text).expect("write");
    };
    write("geo/weir.pkg", "package geo\nruntime sealed\n");
    write("geo/shapes.weir", "pub fn area() -> Int {\n    6\n}\n");
    let (code, _, err) = weir_in(&dir.join("geo"), &["interface", "--bless", "shapes.weir"]);
    assert_eq!(code, 0, "{err}");
    write(
        "app/main.weir",
        "use geo::shapes::{area};\nfn main() -> Int {\n    area()\n}\n",
    );
    for (line, sealed) in [("", false), ("runtime sealed\n", true)] {
        let manifest = format!("package app\ndep geo path ../geo\n{line}");
        write("app/weir.pkg", &manifest);
        let app = dir.join("app");
        let (code, _, err) = weir_in(&app, &["build", "main.weir", "-o", "main"]);
        assert_eq!(code, 0, "{err}");
        let run = |name: &str, value: &str| {
            let out = Command::new(app.join("main"))
                .env(name, value)
                .output_within(common::RUN_LIMIT)
                .expect("run the binary");
            (out.status.code(), out.stdout.len() + out.stderr.len())
        };
        for (name, value) in [
            ("WEIR_CPU", "nosuch"),
            ("WEIR_DEVICE", "nosuch"),
            ("WEIR_RT", "--nosuch"),
            ("WEIR_RT", "--report"),
        ] {
            let quiet = run(name, value) == (Some(0), 0);
            assert_eq!(quiet, sealed, "{name}={value} under {manifest:?}");
        }
    }
}

/// `weir check` judges its entry's package's own code (design decision 91): a dependency's
/// unused private function is that package's to report, never its dependent's.
#[test]
fn a_dependency_s_unused_code_is_not_its_dependent_s() {
    let dir = Scratch::new("cli-dep-unused");
    let files: [(&str, &[(&str, &str)]); 2] = [
        (
            "geo",
            &[
                ("weir.pkg", "package geo\n"),
                (
                    "shapes.weir",
                    "pub fn area(w: Int, h: Int) -> Int {\n    w *% h\n}\n\nfn spare() -> Int {\n    1\n}\n",
                ),
            ],
        ),
        (
            "app",
            &[
                ("weir.pkg", "package app\ndep geo path ../geo\n"),
                (
                    "main.weir",
                    "use geo::shapes::{area};\n\nfn main() -> Int {\n    area(2, 3)\n}\n",
                ),
            ],
        ),
    ];
    for (pkg, written) in files {
        std::fs::create_dir_all(dir.join(pkg)).expect("mkdir");
        for (file, text) in written {
            std::fs::write(dir.join(pkg).join(file), text).expect("write");
        }
    }
    let (code, _, err) = weir_in(&dir.join("geo"), &["interface", "--bless", "shapes.weir"]);
    assert_eq!(code, 0, "{err}");
    let (code, out, err) = weir_in(
        &dir.join("app"),
        &["check", "--format", "short", "main.weir"],
    );
    assert_eq!((code, out.as_str(), err.as_str()), (0, "ok\n", ""));
}

/// An arm no value reaches is checked and never emitted (design decision 91): its binders are
/// not judged, and what it assigns is no later binder's, whose warning and fix stay its own.
#[test]
fn an_unreached_arms_binders_are_forgotten() {
    let src = "fn f(k: Int) -> Int {\n    match k {\n        _ => 1,\n        _ => {\n            let w = 0;\n            let v = 0;\n            let u = 0;\n            w = 5;\n            v = 6;\n            w +% v\n        },\n    }\n}\nfn main() -> Int {\n    let q = 1;\n    let r = 2;\n    f(3)\n}\n";
    let (code, out, err) = run("unreached.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    assert_eq!(
        err,
        "unreached.weir:4:9: warning[S-Match]: unreachable pattern: earlier arms match everything it does\n\
         unreached.weir:15:9: warning[S-UnusedVar]: unused variable `q`; if that is meant, write `_q`\n\
         unreached.weir:15:9: help: write `_q`\n\
         unreached.weir:16:9: warning[S-UnusedVar]: unused variable `r`; if that is meant, write `_r`\n\
         unreached.weir:16:9: help: write `_r`\n"
    );
}

/// An item a rejected program reaches from no root may be what fixing its error calls, so
/// `S-UnusedItem` is reported only of a program the check accepts (surface.md §12 "Which
/// warnings a program with errors reports"): not beside a check error, nor under `weir
/// elaborate` or `weir run --unchecked`, which check nothing, nor beside an error of the package
/// pass alone; `S-UnusedVar` is reported on each route.
#[test]
fn an_unused_item_is_reported_of_an_accepted_program_only() {
    let codes = |err: &str| -> Vec<String> {
        (err.lines())
            .filter_map(|l| Some(l.split_once("[")?.1.split_once("]")?.0.to_string()))
            .collect()
    };
    let accepted = "fn dead() -> Int { 1 }\nfn main() -> Int {\n    let unused = 1;\n    2\n}\n";
    let (_, _, err) = run("ok.weir", accepted, &["check", "--format", "short"]);
    assert_eq!(codes(&err), ["S-UnusedItem", "S-UnusedVar"]);
    // `main` declares `Panic` and never uses it: R-UnusedCap, the check's.
    let rejected = accepted.replace("fn main() -> Int {", "fn main() -> Int with Panic {");
    for args in [&["check"][..], &["elaborate"], &["run", "--unchecked"]] {
        let mut all = args.to_vec();
        all.extend(["--format", "short"]);
        let (_, _, err) = run("bad.weir", &rejected, &all);
        let want = match args[0] {
            "check" => &["R-UnusedCap", "S-UnusedVar"][..],
            _ => &["S-UnusedVar"],
        };
        assert_eq!(codes(&err), want, "{args:?}: {err}");
    }
    // A `pub` item with no committed `.iface`: R-Interface, the package pass's.
    let dir = Scratch::new("cli-unused-package");
    std::fs::write(dir.join("weir.pkg"), "package demo\n").expect("write manifest");
    let src = format!("pub fn answer() -> Int {{ 2 }}\n{accepted}");
    std::fs::write(dir.join("main.weir"), src).expect("write main");
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        !err.contains("S-UnusedItem") && err.contains("R-Interface"),
        "{err}"
    );
}

/// `const _` is the compile-time check (reference.md §5.10): two in one module are accepted,
/// neither is reported unused nor are the functions only they call, while a named `const`
/// nothing reads keeps its warning, with a help to name it `_`, and so does its callee.
#[test]
fn const_underscore_is_a_root_never_unused() {
    let src = "fn sum() -> Int { 1 + 2 }\n\
               fn checks() -> Unit with Panic {\n    if sum() != 3 { Panic.panic(\"sum\") }\n}\n\
               fn twice() -> Int { 2 *% sum() }\n\
               const _: Unit = checks();\n\
               const _: Int = twice();\n\
               fn table() -> Int { 4 }\n\
               const TABLE: Int = table();\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("checks.weir", src, &["check", "--format", "short"]);
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (
            0,
            "ok\n",
            "checks.weir:8:4: warning[S-UnusedItem]: function `table` is never used: no `pub` item, `main`, test, `const _` or `canon` declaration reaches it\n\
             checks.weir:9:7: warning[S-UnusedItem]: const `TABLE` is never used: no `pub` item, `main`, test, `const _` or `canon` declaration reaches it\n\
             checks.weir:9:7: help: `TABLE` is evaluated all the same: if it is a compile-time check, name it `_`\n"
        )
    );
    // A wrong check stops the program, wherever the two `const _` are evaluated.
    let wrong = src.replace("sum() != 3", "sum() != 4");
    for args in [&["check"][..], &["run"], &["check", "--lib"]] {
        let mut all = args.to_vec();
        all.extend(["--format", "short"]);
        let (code, _, err) = run("wrong.weir", &wrong, &all);
        assert_eq!(code, 1, "{args:?}: {err}");
        assert!(
            err.starts_with("wrong.weir:6:1: error[R-Comptime]: evaluating `_` halts: \"sum\""),
            "{args:?}: {err}"
        );
    }
    // The rename is offered, never applied unasked: an unreached item may still read the name.
    let (_, out, _) = run("checks.weir", src, &["check", "--format", "json"]);
    assert!(
        out.contains("suggestion") && !out.contains("machine-applicable"),
        "{out}"
    );
}

/// Nothing can name a `const _`: `_` read as a value is the unbound name it always was,
/// `pub const _` is `S-Name`, since no other module could name it, and so is one in an `impl`,
/// inherent or of a trait, or in a trait, required or with a default, which nothing could name
/// as `T::_` and so no impl could give a value.
#[test]
fn const_underscore_cannot_be_named() {
    let read = "const _: Int = 3;\nfn main() -> Int { _ }\n";
    let (code, _, err) = run("named.weir", read, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (1, "named.weir:2:20: error[S-Name]: `_` is not in scope\n")
    );
    let public = "pub const _: Int = 3;\nfn main() -> Int { 0 }\n";
    let (code, _, err) = run("pubc.weir", public, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "pubc.weir:1:11: error[S-Name]: no other module can name a `const _`: it cannot be `pub`\n"
        )
    );
    let assoc = "trait Tr { fn f() -> Int; }\nstruct P: copy { x: Int }\n\
                 impl P {\n    const _: Int = 1;\n}\n\
                 impl Tr for P {\n    const _: Int = 1;\n    fn f() -> Int { 1 }\n}\n\
                 fn main() -> Int { P::f() }\n";
    let (code, _, err) = run("assoc.weir", assoc, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "assoc.weir:4:11: error[S-Name]: a `const _` is an item of its module, never of an `impl`\n\
             assoc.weir:7:11: error[S-Name]: a `const _` is an item of its module, never of an `impl`\n"
        )
    );
    let traits = "trait Tr { const _: Int; fn f() -> Int; }\n\
                  trait Td { const _: Int = 3; }\n\
                  fn main() -> Int { 1 }\n";
    let (code, _, err) = run("trait.weir", traits, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "trait.weir:1:18: error[S-Name]: a `const _` is an item of its module, never of a trait\n\
             trait.weir:2:18: error[S-Name]: a `const _` is an item of its module, never of a trait\n"
        )
    );
}

/// A variant binder builds its fieldless variant as `[v] {}`, and a bare `[v]`, no value, says
/// so (W-FieldLoop clause 5, decision 12551).
#[test]
fn a_variant_binder_s_bare_use_names_the_reflected_literal() {
    let lit = |e: &str| {
        format!(
            "enum Colour: copy {{ R, G }}\n\
             fn first() -> Option<Colour> {{\n    comptime for v in variants::<Colour>() {{ return Some({e}) }};\n    None\n}}\n\
             fn main() -> Int {{ match first() {{ Some(Colour::R) => 1, _ => 0 }} }}\n"
        )
    };
    let (code, out, err) = run("empty.weir", &lit("[v] {}"), &["run"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 1\ntrace: \n"),
        "{err}"
    );
    let (code, _, err) = run("bare.weir", &lit("[v]"), &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "bare.weir:3:59: error[S-Type]: `v` is a variant binder: write `[v](p)`, `v.fields()`, `v.name` or `v.index`; the variant itself is `[v] {}` where no variant of the type has a payload field, else `[v] { [f]: e }` builds it from a value per field\n"
        )
    );
    // A `comptime match` binder is a variant binder too.
    let matched = "enum Colour: copy { R, G }\n\
                   fn f(x: &Colour) -> Int { comptime match x { [w] => { let y = w; 0 } } }\n\
                   fn main() -> Int { 0 }\n";
    let (code, _, err) = run("matched.weir", matched, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "matched.weir:2:63: error[S-Type]: `w` is a variant binder: write `[w](p)`, `w.fields()`, `w.name` or `w.index`; the variant itself is `[w] {}` where no variant of the type has a payload field, else `[w] { [f]: e }` builds it from a value per field\n"
        )
    );
    // A field binder builds no variant: its message names only what a field binder takes.
    let field = "struct P: copy { x: Int }\n\
                 fn first() -> Int {\n    comptime for f in fields::<P>() { let y = f; };\n    0\n}\n\
                 fn main() -> Int { first() }\n";
    let (code, _, err) = run("field.weir", field, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "field.weir:3:47: error[S-Type]: `f` is a field binder: write `x.[f]`, `f.name` or `f.index`\n"
        )
    );
    // Where `{` opens the body (an `if let` scrutinee) the literal needs parentheses.
    let cond = "enum Colour: copy { R, G }\n\
                fn first() -> Int {\n    let n = 0;\n    \
                comptime for v in variants::<Colour>() { if let Colour::G = [v] {} { n = 1 } };\n    \
                n\n}\n\
                fn main() -> Int { first() }\n";
    let (code, _, err) = run("cond.weir", cond, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "cond.weir:4:65: error[S-Parse]: a reflected literal in a `for` head, a condition or a `match` scrutinee is parenthesised, `([v] {})`: there `{` opens the body\n"
        )
    );
    // So does the literal with a field clause there.
    let cond2 = cond.replace("[v] {} {", "[v] { [f]: 0 } {");
    let (code, _, err) = run("cond2.weir", &cond2, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "cond2.weir:4:65: error[S-Parse]: a reflected literal in a `for` head, a condition or a `match` scrutinee is parenthesised, `([v] {})`: there `{` opens the body\n"
        )
    );
    // An array before an empty body is no literal: the loop is read as written, over the
    // array's values.
    let empty = "fn main() -> Int {\n    let a = 1;\n    for _e in [a] {};\n    0\n}\n";
    let (code, _, err) = run("empty_body.weir", empty, &["check", "--format", "short"]);
    assert_eq!((code, err.as_str()), (0, ""));
    // `[f] {}` of a field binder: it names a field, so no variant advice.
    let lit = "struct P: copy { x: Int }\n\
               fn first() -> Int {\n    comptime for f in fields::<P>() { let y = [f] {}; };\n    0\n}\n\
               fn main() -> Int { first() }\n";
    let (code, _, err) = run("fieldlit.weir", lit, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "fieldlit.weir:3:48: error[S-Name]: `f` is a field binder, which names a field, not a variant: `[v] {}`, `[v] { [f]: e }`, `[v](p)` and `v.fields()` take the binder of `comptime for v in variants::<T>()` or `comptime match`\n"
        )
    );
    // `p.[v]` of a variant binder: it names a variant, not a field.
    let place = "enum Colour: copy { R, G }\nstruct P: copy { x: Int }\n\
                 fn first(p: &P) -> Int {\n    comptime for v in variants::<Colour>() { let y = p.[v]; };\n    0\n}\n\
                 fn main() -> Int { let p = P { x: 1 }; first(&p) }\n";
    let (code, _, err) = run("place.weir", place, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "place.weir:4:57: error[S-Name]: `v` is a variant binder, which names a variant, not a field\n"
        )
    );
}

/// `weir check --explain <line>` groups what the check believed by where it was recorded
/// (`check::probe::Probe`): a statement under the final pass of its body instance, counted
/// (`pass 1 of 1`), and a declaration's diagnostic, emitted before any instance's pass,
/// outside every instance even when a pass follows it (`Probe::begin`, `Probe::end`).
#[test]
fn check_explain_groups_by_instance_pass() {
    let src = "fn helper() -> Int {\n    1\n}\nfn main(x: Int) -> Int {\n    helper()\n}\n";
    let (code, out) = weir("explain.w", src, &["check", "--explain", "2"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains(
            "verdict: rejected, 1 diagnostics\n\
             body instance #0 `helper` (pass 1 of 1, final)\n  \
             declared at 1:1\n  \
             2:5 tail 1\n"
        ),
        "{out}"
    );
    let (code, out) = weir("explain.w", src, &["check", "--explain", "4"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains(
            "outside any instance (declarations, `main`'s root, the rounds' fixpoint)\n  \
             4:9 error[W-Root]: `main` takes only capability parameters\n"
        ),
        "{out}"
    );
    assert!(!out.contains("body instance"), "{out}");
}

/// A `match` whose decision tree stays within 64 steps per pattern node is compiled as a tree,
/// not a chain (decision 10080, `exact_budget`): 20 arms over pairs of 10 `Bool`s test each
/// field once on a path (`if __p1.b0 { if __p1.b1 { 1 } else …`), where a chain would test each
/// arm's fields in turn (`if if __p1.b0 { __p1.b1 } else { false } { 1 } else if …`).
#[test]
fn a_match_within_its_tree_budget_is_a_tree() {
    let fields: Vec<String> = (0..10).map(|i| format!("b{i}")).collect();
    let arms: Vec<String> = [1, 3]
        .iter()
        .flat_map(|step| (0..10).map(move |i| (i, (i + step) % 10)))
        .enumerate()
        .map(|(k, (a, b))| format!("        F {{ b{a}: true, b{b}: true, .. }} => {},\n", k + 1))
        .collect();
    let src = format!(
        "struct F {{\n{}}}\n\nfn f(x: F) -> Int {{\n    match x {{\n{}        _ => 0,\n    }}\n}}\n\nfn main() -> Int {{\n    0\n}}\n",
        fields
            .iter()
            .map(|f| format!("    {f}: Bool,\n"))
            .collect::<String>(),
        arms.concat()
    );
    let (code, out, err) = run("budget.weir", &src, &["elaborate"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("if __p1.b0 {\n"), "{out}");
    assert!(!out.contains("if if"), "{out}");
}

/// W-Const clause 6's message names the rewrite (decisions 8930–8931): a function item for a
/// `fn` value, a function or a local building the value for any other type that is not frozen.
#[test]
fn const_not_frozen_names_the_rewrite() {
    let src = "const F: fn() -> Int = || -> Int { 1 };
const M: &mut Slice u8 = b\"x\";
fn main() -> Int { 1 }
";
    let (code, _, err) = run("const_rewrite.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "const_rewrite.w:1:10: error[W-Const]: `F` has type `fn() -> Int`, which is not frozen"
        ) && err.contains("declare it as a function (`fn f(…) { … }`)"),
        "{err}"
    );
    assert!(
        err.contains("const_rewrite.w:2:10: error[W-Const]: `M` has type `&mut Slice u8`")
            && err.contains("in a function `fn m()` returning `&mut Slice u8`, or in a local"),
        "{err}"
    );
}

/// A call through a closure-trait bound, `f(x)` or `f.call(x)`, that cannot be made says why
/// (decision 12602): another arity names the bound's, every bound's where a type parameter has
/// several; type arguments are refused; a type parameter with no `Fn` bound is named, `S-Cap` at
/// `.call` and the checker's `W-Type` at `f(x)`; `.call` on a closure value names its call
/// syntax; a parenthesised callee of no callable type is `S-Name`. A Core W call of a value of a
/// type parameter bounded by a trait with a `call` op names that op. Any other local that is no
/// `fn` value keeps the bare message, and one whose type is already an error is not reported.
#[test]
fn uncallable_values_name_what_is_missing() {
    let src = "fn two<P: Fn(u8, u8) -> u8>(f: P) -> u8 with P::E { f(1) +% f.call(1, 2, 3) }
fn both<P: Fn(u8, u8) -> u8 + Fn(u8) -> u8 + Fn(u16) + Fn() -> u8>(f: P) -> u8 with P::E { f(1, 2, 3) }
fn targ<P: Fn(u8) -> u8>(f: P) -> u8 with P::E { f::<u8>(1) }
fn plain<P: copy>(f: P) -> u8 { f.call(1) }
fn idc<P: copy>(f: P) -> P { f }
fn recv<P: copy>(f: P) -> u8 { idc(f).call(1) }
struct Hold<F: Fn(Int) -> Int> { f: F }
fn keep<F: Fn(Int) -> Int>(f: F) -> Hold<F> { Hold { f } }
fn idf<F: Fn(Int) -> Int>(f: F) -> F { f }
fn tup() -> Int { let n = 1; let t = (&n, 2); (t.0)(5) }
fn main() -> Int { let add = |x: Int| x; let h = keep(|x| x); add.call(1) +% (h.f)(1, 2) +% (keep(|x| x))(3) +% (idf(|x| x))(1, 2) }
";
    let (code, _, err) = run("uncallable.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err.lines().collect::<Vec<_>>(),
        [
            "uncallable.weir:1:53: error[S-Type]: `f` takes 2 arguments, 1 given: its type `P` has the bound `Fn(u8, u8) -> u8`",
            "uncallable.weir:1:61: error[S-Type]: `f` takes 2 arguments, 3 given: its type `P` has the bound `Fn(u8, u8) -> u8`",
            "uncallable.weir:2:92: error[S-Type]: `f` takes 0, 1 or 2 arguments, 3 given: its type `P` has the bounds `Fn(u8, u8) -> u8`, `Fn(u8) -> u8`, `Fn(u16)` and `Fn() -> u8`",
            "uncallable.weir:3:50: error[S-Type]: `f` takes no type arguments or capabilities: it is called through its type's `Fn` bound",
            "uncallable.weir:4:33: error[S-Cap]: `f` is not callable: type parameter `P` has no `Fn` bound",
            "uncallable.weir:6:32: error[S-Cap]: the receiver is not callable: type parameter `P` has no `Fn` bound",
            "uncallable.weir:10:48: error[S-Name]: callee must be a name, a path, a place holding a `dyn` box or a value whose type has an `Fn` bound",
            "uncallable.weir:11:63: error[S-Cap]: `add` is a closure value, called as `add(…)`: `call` is the method of a type with an `Fn` bound",
            "uncallable.weir:11:78: error[S-Type]: `h.f` takes 1 argument, 2 given",
            "uncallable.weir:11:94: error[S-Name]: callee must be a name, a path, a place holding a `dyn` box or a value whose type has an `Fn` bound",
            "uncallable.weir:11:113: error[S-Type]: the callee takes 1 argument, 2 given",
        ],
        "{err}"
    );
    let src = "fn one<P: copy>(f: P) -> u8 { f(1) }\nfn main() -> u8 { let x = 1; x(); one(2) }\n";
    let (code, _, err) = run("not_callable.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "not_callable.weir:1:31: error[S-Type]: `f` is not callable: type parameter `P` has no `Fn` bound\nnot_callable.weir:2:30: error[S-Type]: `x` is not callable: its type is `Int`\n"
    );
    let src = "effect run__P__E {
    fallible op __row() -> Unit;
}
effect Fn1__std__fun__row_run__P__E<Self_, A, R> {
    fallible op call(__self: &mut Self_, a: A) -> R row {run__P__E};
}
fn run<P: canon(Fn1__std__fun__row_run__P__E<Int, Int>)>[__row_P: run__P__E](parse: P) -> Int {
    parse(1)
}
fn main() -> Int { 0 }
";
    let (code, _, err) = run("core_call.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("core_call.w:8:5: error[W-Type]: `parse` is not callable: a value of type parameter `P` is called through its bound's `call` op"),
        "{err}"
    );
    let src = "pub fn one<P: Fn(u8) -> u8 + Fn(u16) -> u8>(f: P) -> u8 with P::E { f(1) +% f(-1i8) }\n\
               pub fn two<P: Fn(u8, u8) -> u8 + Fn(u16, u16) -> u8>(f: P) -> u8 with P::E { f(1, 2) }\n\
               pub fn boxed<P: Fn(&mut u8) -> u8 + Fn(&mut u16) -> u8>(f: P, x: &Box<u8>) -> u8 with P::E { f(x) }\n\
               pub fn nope<P: Fn(u8) -> u8 + Fn(u16) -> u8>(f: P) -> u8 with P::E { f(nothing) }\n\
               fn main() -> u8 { 0 }\n";
    let (code, _, err) = run("same_arity.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err.lines().collect::<Vec<_>>(),
        [
            "same_arity.weir:1:69: error[S-Type]: the arguments of `f` fit more than one of its type `P`'s bounds of 1 argument, `Fn(u8) -> u8` and `Fn(u16) -> u8`: write their types, as `1u8` for a literal",
            "same_arity.weir:1:77: error[S-Type]: the arguments of `f` fit none of its type `P`'s bounds of 1 argument, `Fn(u8) -> u8` and `Fn(u16) -> u8`",
            "same_arity.weir:2:78: error[S-Type]: the arguments of `f` fit more than one of its type `P`'s bounds of 2 arguments, `Fn(u8, u8) -> u8` and `Fn(u16, u16) -> u8`: write their types, as `1u8` for a literal",
            "same_arity.weir:3:94: error[S-Type]: the arguments of `f` fit none of its type `P`'s bounds of 1 argument, `Fn(&mut u8) -> u8` and `Fn(&mut u16) -> u8`",
            "same_arity.weir:4:72: error[S-Name]: `nothing` is not in scope",
        ],
        "{err}"
    );
    // A file's own `Fn1`, which a bound `Fn(…)` names there, is called as `std::fun`'s are.
    let src = "trait Fn1<A, R> { fn call(&mut self, a: A) -> R; }\n\
               pub fn two<P: Fn(u8) -> u8>(f: P) -> u8 { f(1, 2) }\n\
               pub fn targ<P: Fn(u8) -> u8>(f: P) -> u8 { f::<u8>(1) }\n\
               fn main() -> u8 { 0 }\n";
    let (code, _, err) = run("own_fn1.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err.lines().collect::<Vec<_>>(),
        [
            "own_fn1.weir:2:43: error[S-Type]: `f` takes 1 argument, 2 given",
            "own_fn1.weir:3:44: error[S-Type]: `f` takes no type arguments or capabilities: it is called through its type's `Fn` bound",
        ],
        "{err}"
    );
    let (code, _, err) = run(
        "error_typed.w",
        "fn main() -> Int { let x = nope(); x() }\n",
        &["check", "--format", "short"],
    );
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "error_typed.w:1:28: error[W-Name]: unknown function `nope`\n"
    );
}

/// The checker reads a call `f(a…)` of a value as the method call `f.call(a…)`: a message
/// about it, or pointing at it, names its argument 1 as the callee and its call as the
/// callee's, and counts the written arguments from 1 (decision 12602).
#[test]
fn callee_call_messages_count_the_written_arguments() {
    let src = "use std::buf::{Buf};
fn id<P: Fn(usize) -> usize>(f: P) -> P { f }
fn count<F: Fn(Int) -> Int>(f: F) -> Int with F::E { f(f(1)) }
fn gone() -> usize with Alloc { let v: Buf<Int> = Buf::new(); v.push(1); let g = id(|x| x +% v.len()); destroy v; g(1) }
fn main() -> usize with Alloc, Panic {
    let v: Buf<Int> = Buf::new();
    v.push(1);
    let g = id(|x| { v.push(2); x });
    let first = &v[0];
    let a = g(0);
    a +% usize::try_from(*first).unwrap_or(0)
}
";
    let (code, _, err) = run("callee_call.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let errors: Vec<&str> = err.lines().filter(|l| l.contains(": error[")).collect();
    for want in [
        "callee_call.weir:4:115: error[R-Escape]: `g` depends on `v`, which has been moved or destroyed",
        "ended by the call of `g`, which writes through `g`:",
    ] {
        assert!(errors.iter().any(|l| l.contains(want)), "{want}\n{err}");
    }
    assert!(!err.contains("argument 1"), "{err}");
    let rust = std::fs::read_to_string(
        "tests/rust-oracle/closures/2229_closure_analysis--run_pass--issue-88372.weir",
    )
    .expect("the case");
    let (_, _, err) = run("issue-88372.weir", &rust, &["check", "--format", "short"]);
    assert!(
        err.contains("`validate(&mut position)` hands on `validate`, which may write `position`, together with argument 1, which reaches it too"),
        "{err}"
    );
}

/// Each operand is named as the call it belongs to is written, whatever other calls stand
/// around it: `g(&n, w(&mut n))`'s `&n` is its argument 1 and `w`'s `&mut n` is `w`'s, as with
/// a `fn` item's call; `g.call(…)` and a user method `call` count the receiver.
#[test]
fn callee_call_operands_are_named_by_their_own_call() {
    let src = "trait Tr { fn call(&self, a: &mut Int) -> Int; }
struct K { k: Int }
impl Tr for K { fn call(&self, a: &mut Int) -> Int { *a = self.k; 0 } }
struct S { k: Int }
impl S { fn m(&self, a: &Int, b: Int) -> Int { self.k +% *a +% b } }
fn w(a: &mut Int) -> Int { *a = 2; 0 }
fn w10(a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int, a8: Int, a9: Int, a: &mut Int) -> Int { *a = a1 +% a2 +% a3 +% a4 +% a5 +% a6 +% a7 +% a8 +% a9; 0 }
fn h(a: &Int, b: Int) -> Int { *a +% b }
pub fn c8<G: Fn(&Int, Int) -> Int>(g: G) -> Int with G::E { let n = 1; g(&n, w(&mut n)) }
pub fn c8c<G: Fn(&Int, Int) -> Int>(g: G) -> Int with G::E { let n = 1; g.call(&n, w(&mut n)) }
pub fn c11<G: Fn(&Int, Int) -> Int>(g: G) -> Int with G::E { let n = 1; g(&n, w10(1, 2, 3, 4, 5, 6, 7, 8, 9, &mut n)) }
pub fn c15<F: Fn(&Int, Int) -> Int, G: Fn(&mut Int) -> Int>(f: F, g: G, m: &mut Int) -> Int with F::E, G::E { f(&*m, g(m)) }
pub fn c15c<F: Fn(&Int, Int) -> Int, G: Fn(&mut Int) -> Int>(f: F, g: G, m: &mut Int) -> Int with F::E, G::E { f.call(&*m, g.call(m)) }
pub fn c10b<G: Fn(&Int, Int) -> Int>(g: G, t: &K, m: &mut Int) -> Int with G::E { g(&*m, t.call(m)) }
pub fn c13<G: Fn(&mut Int) -> Int>(g: G, m: &mut Int) -> Int with G::E { h(&*m, g(m)) }
pub fn c14<G: Fn(&mut Int) -> Int>(g: G, s: &S, m: &mut Int) -> Int with G::E { s.m(&*m, g(m)) }
";
    let (code, _, err) = run(
        "operands.weir",
        src,
        &["check", "--lib", "--format", "short"],
    );
    assert_eq!(code, 1, "{err}");
    let errors: Vec<&str> = (err.lines())
        .filter(|l| l.contains(": error["))
        .map(|l| l.split_once(": while").map_or(l, |(m, _)| m))
        .collect();
    let loan = "error[R-Loan]:";
    assert_eq!(
        errors,
        [
            format!(
                "operands.weir:9:72: {loan} argument 1 holds the shared loan `&n`, ended by the call of `w`, which writes through argument 1"
            ),
            format!(
                "operands.weir:10:73: {loan} argument 2 holds the shared loan `&n`, ended by the call of `w`, which writes through argument 1"
            ),
            format!(
                "operands.weir:11:73: {loan} argument 1 holds the shared loan `&n`, ended by the call of `w10`, which writes through argument 10"
            ),
            format!(
                "operands.weir:12:111: {loan} argument 1 holds the shared loan `&*m`, ended by the call of `g`, which writes through argument 1"
            ),
            format!(
                "operands.weir:13:112: {loan} argument 2 holds the shared loan `&*m`, ended by the call of `call`, which writes through argument 2"
            ),
            format!(
                "operands.weir:14:83: {loan} argument 1 holds the shared loan `&*m`, ended by the call of `call`, which writes through argument 2"
            ),
            format!(
                "operands.weir:15:74: {loan} argument 1 holds the shared loan `&*m`, ended by the call of `g`, which writes through argument 1"
            ),
            format!(
                "operands.weir:16:81: {loan} argument 2 holds the shared loan `&*m`, ended by the call of `g`, which writes through argument 1"
            ),
        ]
    );
}

const TWO_HEADS: &str = "fn main() -> Int with Panic {\n    if coin() && coin() { Panic.panic(\"two heads\") };\n    1\n}\n";

/// `explore --stop-on-failure` (decision 4002) stops at the first path ending in a halt or an
/// unwind and prints its choices, what each rare arm did (decision 4311) and its run as `weir run
/// --coins` prints them (exit 9, as that run exits: decision 4211); without the flag a halt is
/// one more outcome.
#[test]
fn explore_stops_on_failure_and_run_replays_it() {
    let (code, out) = weir("heads.weir", TWO_HEADS, &["explore", "--stop-on-failure"]);
    assert_eq!(code, 9, "{out}");
    let found = "outcome: halt \"two heads\" at 2:27\ntrace: fatal:two heads\n";
    let rare = "rare arms: 2\n  \
                #0 coin: coin() answered true at heads.weir:2:8 in main\n  \
                #1 coin: coin() answered true at heads.weir:2:18 in main\n";
    assert_eq!(
        out,
        format!("paths: 3 (stopped at failure), inconclusive: 0\ncoin: 0,1\n{rare}{found}")
    );
    let (code, out) = weir("heads.weir", TWO_HEADS, &["run", "--coins", "0, 1"]);
    assert_eq!((code, out.as_str()), (9, found));
    let (code, out) = weir("heads.weir", TWO_HEADS, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("halt \"two heads\": 1 paths"), "{out}");
}

/// Fewest deviations first (decisions 4006, 4310): a `true` that continues a `choice(n)` chain
/// is no new deviation, so `choice(3)` answering 2 (path `1,2`, one deviation) is tried before
/// path `0,1` (two: the coin and the choice's first `true`), though it is a level deeper: four
/// paths, not five.
#[test]
fn stop_on_failure_counts_a_chain_continuation_as_no_deviation() {
    let src = "fn main() -> Int with Panic {\n    let a = coin();\n    let b = choice(3);\n    if b == 2 { Panic.panic(\"two\") };\n    if a { 1 } else { 0 }\n}\n";
    let (code, out) = weir("chain.weir", src, &["explore", "--stop-on-failure"]);
    assert_eq!(code, 9, "{out}");
    assert_eq!(
        out,
        "paths: 4 (stopped at failure), inconclusive: 0\ncoin: 1,2\nrare arms: 1\n  \
         #1 choice: choice answered 2 at chain.weir:3:20 in main\n\
         outcome: halt \"two\" at 4:17\ntrace: fatal:two\n"
    );
}

/// An exploration a budget ended with no path ending in an outcome prints no `partial:` line:
/// there is no tally to show.
#[test]
fn explore_with_no_outcome_prints_no_partial_tally() {
    let src = "fn main() -> Int {\n    let n = 0;\n    loop { if coin() { n +%= 1 } else { n +%= 2 } }\n}\n";
    let (code, out) = weir(
        "spin.weir",
        src,
        &["explore", "--max-fuel", "50", "--max-paths", "3"],
    );
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 3 (budget reached), inconclusive: 3\n\
         budget: the path budget (3 paths) ran out first; raise it with `--max-paths <n>`\n\
         outcome: inconclusive (3 of 3 paths exhausted fuel, depth or memory, or deadlocked; 3 out of fuel: per-path limit 50; raise it with `--max-fuel <n>`)\n"
    );
}

const ENDS_HEADS: &str = "fn main() -> Int with Panic {\n    let a = coin();\n    let b = coin();\n    let c = coin();\n    if a && c { Panic.panic(\"ends\") };\n    if b { 1 } else { 0 }\n}\n";

/// `explore --sample <seed>` (decision 8600) runs the default path, then paths drawn from the
/// seed, the same paths in the same order at any `--jobs`, and a failure it finds prints coins
/// `weir run --coins` replays.
#[test]
fn explore_sample_is_the_seeds_at_any_jobs_and_replays() {
    let args = |seed: &'static str, jobs: &'static str| {
        [
            "explore",
            "--stop-on-failure",
            "--sample",
            seed,
            "--jobs",
            jobs,
        ]
    };
    let found = "outcome: halt \"ends\" at 5:17\ntrace: fatal:ends\n";
    let rare = "rare arms: 2\n  \
                #0 coin: coin() answered true at ends.weir:2:13 in main\n  \
                #2 coin: coin() answered true at ends.weir:4:13 in main\n";
    let want = format!("paths: 4 (stopped at failure), inconclusive: 0\ncoin: 0,2\n{rare}{found}");
    for jobs in ["1", "3"] {
        let (code, out) = weir("ends.weir", ENDS_HEADS, &args("2", jobs));
        assert_eq!((code, out.as_str()), (9, want.as_str()), "--jobs {jobs}");
    }
    let (code, run) = weir("ends.weir", ENDS_HEADS, &["run", "--coins", "0,2"]);
    assert_eq!((code, run.as_str()), (9, found));
    // Another seed draws other paths: all three coins first.
    let (code, out) = weir("ends.weir", ENDS_HEADS, &args("5", "1"));
    assert_eq!(code, 9, "{out}");
    assert!(
        out.starts_with("paths: 2 (stopped at failure), inconclusive: 0\ncoin: 0,1,2\n"),
        "{out}"
    );
}

/// A sample whose draws give only paths it ran ends as a budget does (exit 4), saying so; a
/// drawn path deviates at most `--deviations` times.
#[test]
fn explore_sample_ends_when_its_draws_are_spent() {
    let (code, out) = weir("outcomes.w", COINS, &["explore", "--sample", "1"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 4 (budget reached), inconclusive: 0\n\
         budget: the sample drew only paths it had run, 10000 in a row; raise `--deviations <n>`, or enumerate without `--sample`\n\
         partial: 4 of 4 paths end in an outcome\n  \
         value 2: 1 paths\n  \
         value 1: 3 paths\n"
    );
    let one = ["explore", "--sample", "1", "--deviations", "1"];
    let (code, out) = weir("outcomes.w", COINS, &one);
    assert_eq!(code, 4, "{out}");
    assert!(out.starts_with("paths: 3 (budget reached)"), "{out}");
}

/// `explore --grow <seed>` (decision 8604) draws by generations, growing paths from the runs of
/// earlier ones: the same paths in the same order at any `--jobs` and with or without
/// checkpoints, here the two coins of the failure grown from a path that drew one of them.
#[test]
fn explore_grow_is_the_seeds_at_any_jobs_and_from_checkpoints() {
    let mut outs = Vec::new();
    for (jobs, memory) in [("1", "0"), ("1", "64"), ("3", "64")] {
        let args = [
            "explore",
            "--stop-on-failure",
            "--grow",
            "1",
            "--jobs",
            jobs,
            "--checkpoint-memory",
            memory,
        ];
        let (code, out) = weir("ends.weir", ENDS_HEADS, &args);
        assert_eq!(
            code, 9,
            "--jobs {jobs}, --checkpoint-memory {memory}: {out}"
        );
        outs.push(out);
    }
    assert!(outs.iter().all(|o| *o == outs[0]), "{outs:#?}");
    assert!(
        outs[0].starts_with("paths: 5 (stopped at failure), inconclusive: 0\ncoin: 0,2\n"),
        "{}",
        outs[0]
    );
}

/// Twenty fault points in one function and one in another, the failure at the lone one: each
/// a class of its own (the `Draw` op and the program's function that performed it), so a
/// sample draws the lone one as often as all twenty together.
const DRAWS: &str = "use std::rand::{Draw};
use std::sim::{Searched, FAULT};

fn often() -> Int with Draw {
    let n = 0;
    let k = 0;
    while k < 20 {
        if Draw.fault(1) { n +%= 1 };
        k +%= 1
    };
    n
}

fn once() -> Bool with Draw {
    Draw.fault(1)
}

fn main() -> Int with Panic {
    with Searched(atomic(1), FAULT) {
        let n = often();
        if once() { Panic.panic(\"once\") };
        n
    }
}
";

/// `--sample` and `--grow` draw a class first (decisions 8600, 8604): the lone fault point is
/// found in a few paths, where drawing among the 21 answers alike would take about twenty.
#[test]
fn explore_sample_draws_a_class_first() {
    for (steer, want) in [("--sample", "paths: 2 "), ("--grow", "paths: 2 ")] {
        let args = [
            "explore",
            "--stop-on-failure",
            steer,
            "1",
            "--deviations",
            "1",
        ];
        let (code, out) = weir("draws.weir", DRAWS, &args);
        assert_eq!(code, 9, "{steer}: {out}");
        assert!(out.starts_with(want), "{steer}: {out}");
        assert!(out.contains("\ncoin: 20\n"), "{steer}: {out}");
    }
}

/// Twenty coins in `often`, then one in a clause of the program's own `Gate` handler, the
/// failure at that one: a choice no `Draw` clause makes is classed by its kind wherever it is
/// made, so the 21 coins are one class and the lone one is drawn as any other.
const GATE_COIN: &str = "effect Gate { once fn pass() -> Bool; }

handler Flip for Gate {
    once fn pass() cont k {
        let f = coin();
        resume k(f)
    }
}

fn often() -> Int {
    let n = 0;
    let k = 0;
    while k < 20 {
        if coin() { n +%= 1 };
        k +%= 1
    };
    n
}

fn main() -> Int with Panic {
    let n = often();
    if with Flip { pass() } { Panic.panic(\"gate\") };
    n
}
";

/// Twenty crash points in `often`, then one in `once`, through std's `crash_point`, the failure
/// a crash at the lone one (`once` leaves 2 in `at` as the node restarts): a draw is classed by
/// the program's own function that performed it, not by the std function between them.
const CRASH_POINTS: &str = "use std::rand::{Draw};
use std::sim::{net_world, node, crash_point, Crash, Network, Draws};

fn often(at: &Atomic<Int>) with Draw, Crash {
    let k = 0;
    while k < 20 {
        at.store(1, SeqCst);
        crash_point(1);
        k +%= 1
    };
}

fn once(at: &Atomic<Int>) with Draw, Crash {
    at.store(2, SeqCst);
    crash_point(1);
    at.store(0, SeqCst)
}

fn main() -> Int with Alloc, Loopback, Panic {
    let at = atomic(0);
    let hit = atomic(false);
    net_world(0, Draws::Search(1), Network { fail: 0, short: 0, latency: 0, cut: 0 }, || {
        spawn(|| -> Unit {
            let _ = node(|| {
                if at.load(SeqCst) == 2 { hit.store(true, SeqCst) };
                often(&at);
                once(&at)
            });
        });
        sleep(10);
        stop()
    });
    if hit.load(SeqCst) { Panic.panic(\"once\") };
    0
}
";

/// What a choice's class is (decisions 8600, 8604), pinned by the path a seed finds the failure
/// at: a coin in a clause of a handler not of `Draw` is of the coins' one class (the eleventh
/// path sampled, the twentieth grown), and a crash point reached through `crash_point` is of
/// its caller's (the first drawn).
#[test]
fn explore_sample_classes_a_choice_by_its_draw_and_the_programs_function() {
    let cases = [
        ("gate.weir", GATE_COIN, "--sample", "paths: 11 "),
        ("gate.weir", GATE_COIN, "--grow", "paths: 20 "),
        ("crashes.weir", CRASH_POINTS, "--sample", "paths: 2 "),
        ("crashes.weir", CRASH_POINTS, "--grow", "paths: 2 "),
    ];
    for (file, src, steer, want) in cases {
        let args = [
            "explore",
            "--stop-on-failure",
            steer,
            "1",
            "--deviations",
            "1",
        ];
        let (code, out) = weir(file, src, &args);
        assert_eq!(code, 9, "{file} {steer}: {out}");
        assert!(out.starts_with(want), "{file} {steer}: {out}");
        assert!(out.contains("\ncoin: 20\n"), "{file} {steer}: {out}");
    }
}

/// Forty fault points in `a`, then forty in `b`, the failure at `a`'s 31st and `b`'s 6th, 15
/// choices apart: a pair only a grown path draws together soon.
const PAIR: &str = "use std::rand::{Draw};
use std::sim::{Searched, FAULT};

fn a() -> Bool with Draw {
    let hit = false;
    let k = 0;
    while k < 40 {
        if Draw.fault(1) && k == 30 { hit = true };
        k +%= 1
    };
    hit
}

fn b() -> Bool with Draw {
    let hit = false;
    let k = 0;
    while k < 40 {
        if Draw.fault(1) && k == 5 { hit = true };
        k +%= 1
    };
    hit
}

fn main() -> Int with Panic {
    with Searched(atomic(3), FAULT) {
        let x = a();
        let y = b();
        if x && y { Panic.panic(\"both\") };
        0
    }
}
";

/// `--grow 1` finds PAIR's failure at the path its seed draws it, over a dozen generations
/// (decision 8604): the generations' sizes, their fresh draws, the window a parent is grown in
/// and the parents `--deviations` admits all decide which path that is. The same path from the
/// start and from checkpoints (a grown path resumed at its first deviation records its classes
/// from there), on one thread and three.
#[test]
fn explore_grow_finds_a_pair_at_the_seeds_path() {
    let cases = [
        (
            "2",
            "1",
            "0",
            "paths: 743 (stopped at failure), inconclusive: 0\ncoin: 30,45\n",
        ),
        (
            "2",
            "3",
            "64",
            "paths: 743 (stopped at failure), inconclusive: 0\ncoin: 30,45\n",
        ),
        (
            "3",
            "1",
            "0",
            "paths: 604 (stopped at failure), inconclusive: 0\ncoin: 8,30,45\n",
        ),
        (
            "3",
            "1",
            "64",
            "paths: 604 (stopped at failure), inconclusive: 0\ncoin: 8,30,45\n",
        ),
    ];
    for (deviations, jobs, memory, want) in cases {
        let args = [
            "explore",
            "--stop-on-failure",
            "--grow",
            "1",
            "--deviations",
            deviations,
            "--jobs",
            jobs,
            "--checkpoint-memory",
            memory,
        ];
        let (code, out) = weir("pair.weir", PAIR, &args);
        assert_eq!(code, 9, "{args:?}: {out}");
        assert!(out.starts_with(want), "{args:?}: {out}");
    }
}

/// A program with no choice runs its one path under `--sample` and `--grow`, all of them.
#[test]
fn explore_sample_of_no_choice_runs_its_one_path() {
    for steer in ["--sample", "--grow"] {
        let (code, out) = weir(
            "one.w",
            "fn main() -> Int { 7 }\n",
            &["explore", steer, "1"],
        );
        assert_eq!(
            (code, out.as_str()),
            (
                0,
                "paths: 1 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 7: 1 paths\n"
            ),
            "{steer}"
        );
    }
}

/// Under sleep sets `--stop-on-failure` stays depth first, its runs read in order: the failure
/// at the first coin is the fifth path, where fewest deviations first would run it second.
#[test]
fn explore_sleep_sets_stop_on_failure_is_depth_first() {
    let src = "fn main() -> Int with Panic {\n    let a = coin();\n    let b = coin();\n    let c = coin();\n    if a { Panic.panic(\"a\") };\n    if b && c { 1 } else { 0 }\n}\n";
    let args = ["explore", "--stop-on-failure", "--reduction", "sleep-sets"];
    let (code, out) = weir("first.weir", src, &args);
    assert_eq!(code, 9, "{out}");
    assert!(out.starts_with("paths: 5 (stopped at failure)"), "{out}");
    assert!(out.contains("\ncoin: 0\n"), "{out}");
}

/// `--deviations` without `--sample` or `--grow`, the two together, and either with sleep sets
/// or `--conform`, are usage errors (exit 2).
#[test]
fn explore_sample_usage_errors() {
    let cases: [(&[&str], &str); 7] = [
        (&["--deviations", "2"], "`--deviations` needs `--sample`"),
        (&["--sample", "x"], "`--sample`"),
        (&["--grow", "x"], "`--grow`"),
        (
            &["--sample", "1", "--reduction", "sleep-sets"],
            "`--sample` and `--grow` exclude `--reduction",
        ),
        (
            &["--sample", "1", "--conform"],
            "`--sample` and `--grow` exclude `--reduction",
        ),
        (
            &["--grow", "1", "--conform"],
            "`--sample` and `--grow` exclude `--reduction",
        ),
        (
            &["--sample", "1", "--grow", "1"],
            "`--sample` and `--grow` exclude each other",
        ),
    ];
    for (flags, want) in cases {
        let mut args = vec!["explore"];
        args.extend_from_slice(flags);
        let (code, _, err) = run("outcomes.w", COINS, &args);
        assert_eq!(code, 2, "{flags:?}: {err}");
        assert!(err.contains(want), "{flags:?}: {err}");
    }
}

/// 2^48 paths, a loop before each coin paying for a checkpoint: no exploration ends them.
const ENDLESS: &str = "fn spin(n: usize) -> Unit { for _ in 0usize..n { } }
fn main() -> Int {
    let n = 0;
    for _ in 0usize..48usize {
        spin(200usize);
        if coin() { n +%= 1 } else { n +%= 2 }
    };
    n
}
";

/// The numbers of `line` after `before` and up to `after`, each: `explore: 5 paths in 1 s`
/// read with `("explore: ", " paths")`, `(" in ", " s")`.
fn number_in(line: &str, before: &str, after: &str) -> usize {
    let rest = &line[line
        .find(before)
        .unwrap_or_else(|| panic!("{before:?} in {line:?}"))
        + before.len()..];
    let end = rest
        .find(after)
        .unwrap_or_else(|| panic!("{after:?} in {rest:?}"));
    rest[..end]
        .parse()
        .unwrap_or_else(|_| panic!("a number in {line:?}"))
}

/// A held count and its MiB, `<n> … held (<m> MiB)` or `<n> held, <m> MiB`, agree: none hold no
/// bytes, and any hold some (`div_ceil`).
fn held_agrees(held: usize, mib: usize, line: &str) {
    assert_eq!(held == 0, mib == 0, "{line}");
}

/// `weir explore` stopped by SIGTERM or SIGINT (decision 6770) stops between two paths and
/// prints what it reached: the paths run, `interrupted by` the signal, how deep it got (with
/// `--stop-on-failure`, the level every shallower path of which ran) and the checkpoints held,
/// then exits 128 plus the signal. Before it, `--progress 1` prints a line on standard error
/// once a second has passed, not sooner: the signal is sent once the first is read. SIGTERM
/// stops a search on one thread between two paths, SIGINT one on two workers while it waits
/// for a result; a watchdog kills a run the signal does not stop.
#[cfg(unix)]
#[test]
fn explore_stopped_by_a_signal_reports_what_it_reached() {
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;
    unsafe extern "C" {
        // POSIX `kill(2)`, from the C library std links.
        fn kill(pid: i32, sig: i32) -> i32;
    }
    let dir = Scratch::new("cli");
    std::fs::write(dir.join("endless.weir"), ENDLESS).expect("write program");
    let runs: [(i32, &str, &[&str]); 2] = [
        (15, "SIGTERM", &["--jobs", "1"]),
        (2, "SIGINT", &["--jobs", "2", "--stop-on-failure"]),
    ];
    for (signal, name, flags) in runs {
        let mut child = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .args(["explore", "--progress", "1", "--max-paths", "100000000"])
            .args(flags)
            .arg("endless.weir")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("run weir");
        let pid = child.id() as i32;
        let (done, watched) = std::sync::mpsc::channel::<()>();
        let watchdog = std::thread::spawn(move || {
            if watched.recv_timeout(common::RUN_LIMIT).is_err() {
                // SAFETY: `kill` reads only its two integers.
                unsafe { kill(pid, 9) };
            }
        });
        let mut err = BufReader::new(child.stderr.take().expect("stderr"));
        let mut line = String::new();
        err.read_line(&mut line).expect("read stderr");
        assert!(line.starts_with("explore: "), "{name}: {line:?}");
        // A second has passed: the report is due once `--progress` seconds have.
        assert!(number_in(&line, " in ", " s,") >= 1, "{line}");
        let held = number_in(&line, "inconclusive, ", " checkpoints held");
        held_agrees(held, number_in(&line, "held (", " MiB)"), &line);
        // SAFETY: as above.
        assert_eq!(unsafe { kill(pid, signal) }, 0, "{name}");
        let mut out = String::new();
        (child.stdout.take().expect("stdout"))
            .read_to_string(&mut out)
            .expect("read stdout");
        let status = child.wait().expect("wait for weir");
        let _ = done.send(());
        watchdog.join().expect("the watchdog");
        assert_eq!(
            status.code(),
            Some(128 + signal),
            "{name}: {status:?}\n{out}"
        );
        // The head, the depth, the checkpoints, then the tally of the paths run, every one of
        // which ended in a value.
        let lines: Vec<&str> = out.lines().collect();
        assert!(lines.len() > 4, "{name}:\n{out}");
        let paths = number_in(lines[0], "paths: ", " (");
        assert!(paths > 0, "{out}");
        let head = format!("paths: {paths} (interrupted by {name}), inconclusive: 0");
        assert_eq!(lines[0], head, "{out}");
        let partial = format!("partial: {paths} of {paths} paths end in an outcome");
        assert_eq!(lines[3], partial, "{out}");
        assert!(
            lines[4..].iter().all(|l| l.starts_with("  value ")),
            "{out}"
        );
        let deep = number_in(lines[1], "depth: at most ", " deviations on a path");
        assert!(deep > 0, "{out}");
        match flags.contains(&"--stop-on-failure") {
            true => {
                // Fewest deviations first: the level it got to is the deepest any path reached.
                let tail = format!(", every path with fewer than {deep} run");
                assert!(lines[1].ends_with(&tail), "{out}");
            }
            false => assert!(lines[1].ends_with(" deviations on a path"), "{out}"),
        }
        let held = number_in(lines[2], "checkpoints: ", " held,");
        held_agrees(held, number_in(lines[2], "held, ", " MiB"), lines[2]);
        assert!(lines[2].ends_with(" MiB"), "{out}");
        assert!(held > 0, "a search this long holds checkpoints:\n{out}");
    }
}

/// A run's standard output whose last line has no newline gets one before the result, as the
/// native runtime prints it (decision 4030).
#[test]
fn run_ends_an_unterminated_output_line() {
    let src = "use std::string::{print};\nfn main() -> Int with Stdout {\n    print(&\"hi\");\n    7\n}\n";
    let (code, out) = weir("out.weir", src, &["run"]);
    assert_eq!((code, out.as_str()), (0, "hi\noutcome: value 7\ntrace: \n"));
}

/// `Group` reserves no name (decision 12893): a program's own `struct Group` is the type its
/// signatures name, not the built-in task group. Not a tests/surface case: its Core W print reads
/// `Group` back as the built-in, so the surface suite's print, parse and check round trip fails.
#[test]
fn a_struct_named_group_is_the_programs_own() {
    let src = "struct Group {\n    n: Int,\n}\n\nfn members(g: &Group) -> Int {\n    g.n\n}\n\nfn main() -> Int {\n    let g: Group = Group { n: 3 };\n    members(&g)\n}\n";
    let (code, out) = weir("group.weir", src, &["run"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 3\ntrace: \n"));
}

/// The storage demo (`examples/kvstore`, tutorial lesson 26, systems.md §21.14): `weir explore
/// --stop-on-failure` finds the store whose index commits a log record before the record is
/// durable, at path 17 under `Search(2)`, explained as the crash before the log's `sync`, which
/// took the record back, and `weir run --coins` replays it; the store that syncs its log first
/// passes all 1010 histories of the same budget; and that store without the directory sync that
/// makes its rename durable loses an acknowledged put, found at path 17, the crash taking back
/// the log's creation and the rename that committed.
#[test]
fn simdisk_demo_explore_finds_and_replays_the_lost_record() {
    let dir = Path::new(ROOT).join("examples/kvstore");
    let (code, out, err) = weir_in(&dir, &["explore", "--stop-on-failure", "search.weir"]);
    assert_eq!(code, 9, "{out}{err}");
    let mut lines = out.lines();
    assert_eq!(
        lines.next(),
        Some("paths: 17 (stopped at failure), inconclusive: 0")
    );
    let coins = (lines.next())
        .and_then(|l| l.strip_prefix("coin: "))
        .expect("a coin line");
    assert_eq!(coins, "15");
    let found: Vec<&str> = lines.collect();
    assert_eq!(
        found,
        [
            "rare arms: 1",
            "  #15 crash: the machine crashed before sync at store.weir:74:5 in store::put ← work (search.weir:43:19) ← boot (search.weir:62:18) ← session (search.weir:74:18) ← closure (search.weir:84:9)",
            "    lost: 2 bytes written at 0 to disk0/log",
            "outcome: halt \"the store is corrupt: its index commits a record its log lost\" at 87:18",
            "trace: boot, boot, fatal:the store is corrupt: its index commits a record its log lost",
        ]
    );
    let (code, replay, err) = weir_in(&dir, &["run", "--coins", coins, "search.weir"]);
    assert_eq!(code, 9, "{err}");
    assert_eq!(replay.lines().collect::<Vec<_>>(), found[3..]);
    let fixed = Scratch::new("cli-simdisk-fixed");
    let store = std::fs::read_to_string(dir.join("store.weir")).expect("store.weir");
    let commit = "    commit(dir, s.n +% 1)?;\n";
    assert!(store.contains(commit), "store.weir: no commit block");
    let store = store.replacen(commit, "", 1).replacen(
        "    s.n +%= 1;\n",
        &format!("{commit}    s.n +%= 1;\n"),
        1,
    );
    std::fs::write(fixed.join("store.weir"), &store).expect("write store");
    let search = std::fs::read_to_string(dir.join("search.weir")).expect("search.weir");
    std::fs::write(fixed.join("search.weir"), search).expect("write search");
    let (code, out, err) = weir_in(fixed.path(), &["explore", "search.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "paths: 1010 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 3: 597 paths\n  value -1: 413 paths\n"
    );
    let dir_sync = "    dir.sync()\n";
    assert!(store.contains(dir_sync), "store.weir: no directory sync");
    let store = store.replacen(dir_sync, "    Ok(())\n", 1);
    std::fs::write(fixed.join("store.weir"), store).expect("write store");
    let (code, out, err) = weir_in(
        fixed.path(),
        &["explore", "--stop-on-failure", "search.weir"],
    );
    assert_eq!(code, 9, "{out}{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "paths: 17 (stopped at failure), inconclusive: 0");
    assert_eq!(
        lines[2..8],
        [
            "rare arms: 1",
            "  #15 crash: the machine crashed before write_at at store.weir:72:5 in store::put ← work (search.weir:43:19) ← boot (search.weir:62:18) ← session (search.weir:74:18) ← closure (search.weir:84:9)",
            "    lost: the creation of disk0/log",
            "    lost: the creation of disk0/index.tmp",
            "    lost: the rename of disk0/index.tmp to disk0/index",
            "outcome: halt \"the store lost a put it acknowledged, or holds one never made\" at 86:18",
        ]
    );
}

/// The durable-functions demo (`examples/durable`, systems.md §24): `weir explore
/// --stop-on-failure` finds the history in which the card is charged twice, the crash after the
/// charge and before its journal record is written, so the next boot charges again, and `weir
/// run --coins` replays it; with services that honour `Journal.key()` as an idempotency key, every
/// history of the same budget charges once and ships once, and `world.weir`'s tests pass on every
/// history, a charge refused twice with power cuts between the tries among them.
#[test]
fn durable_demo_explore_finds_the_double_charge_and_keys_fix_it() {
    let dir = Path::new(ROOT).join("examples/durable");
    let (code, out, err) = weir_in(&dir, &["explore", "--stop-on-failure", "search.weir"]);
    assert_eq!(code, 9, "{out}{err}");
    let mut lines = out.lines();
    assert_eq!(
        lines.next(),
        Some("paths: 10 (stopped at failure), inconclusive: 0")
    );
    let coins = (lines.next())
        .and_then(|l| l.strip_prefix("coin: "))
        .expect("a coin line");
    assert_eq!(coins, "8");
    let found: Vec<&str> = lines.collect();
    assert_eq!(
        found,
        [
            "rare arms: 1",
            "  #8 crash: the machine crashed before write_at",
            "outcome: halt \"the card was charged twice\" at 14:38",
            "trace: boot, boot, fatal:the card was charged twice",
        ]
    );
    let (code, replay, err) = weir_in(&dir, &["run", "--coins", coins, "search.weir"]);
    assert_eq!(code, 9, "{err}");
    assert_eq!(replay.lines().collect::<Vec<_>>(), found[2..]);
    let (code, out, err) = weir_in(&dir, &["explore", "keyed.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "paths: 193 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 1001: 193 paths\n"
    );
    let (code, out, err) = weir_in(&dir, &["test", "--explore", "world.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "test two_orders_share_one_ledger: ok, 30 paths\n\
         test refused_twice_then_charged_once: ok, 16 paths\n\
         2 tests: 2 passed, 0 failed\n"
    );
}

/// A disk's rare arms explained at the op they decided (systems.md §21.14, decision 4199): a
/// draw of `disk_world`'s handler names the program's file op and its frames, not the completion
/// after it. Each `WANT` halts on one kind of fault, which `--stop-on-failure` finds first.
const DISK_FAULTS: &str = r#"use std::fs::{Fs};
use std::memfs::{MemTree, root};
use std::sim::{disk_world, Disk, Draws};

const WANT: Int = 0;

fn boot(want: Int, boots: &Atomic<Int>) -> Int with MemTree, Panic {
    let b = boots.fetch_add(1, SeqCst);
    let name = [0u8; 1];
    name[0usize] = b'f';
    match root() {
        Ok(d) => match d.open_or_create(&name) {
            Ok(f) => {
                let s = d.sync();
                let buf = [0u8; 4];
                let r = if b > 0 {
                    match f.size() {
                        Ok(n) => if want == 5 && n == 2usize {
                            Panic.panic("torn")
                        } else if want == 6 && n == 4usize {
                            Panic.panic("kept")
                        },
                        Err(_) => (),
                    };
                    0
                } else {
                    let w = f.write_at(&buf, 0usize);
                    match w {
                        Err(InputOutputError) => if want == 1 { Panic.panic("eio") },
                        Err(StorageFull) => if want == 2 { Panic.panic("enospc") },
                        Ok(1usize) => if want == 3 { Panic.panic("cut") },
                        Ok(3usize) => if want == 4 { Panic.panic("part") },
                        _ => (),
                    };
                    let r = f.read_at(&mut buf, 0usize);
                    1
                };
                let c = f.close();
                r
            },
            Err(_) => -1,
        },
        Err(_) => -1,
    }
}

fn main() -> Int with Alloc, Loopback, Panic {
    let boots = atomic(0);
    disk_world(
        Draws::Search(2),
        Disk { fail: 1, short: 1, full: 1, crash: 1 },
        || boot(WANT, &boots),
    )
}
"#;

#[test]
fn disk_rare_arms_are_explained_at_the_op() {
    let at = |l: u32| format!("at disk.weir:{l}:29 in boot ← closure (disk.weir:52:12)");
    let cases: [(u32, Vec<String>); 6] = [
        (
            1,
            vec![format!("#3 fault: write_at failed (EIO) {}", at(27))],
        ),
        (
            2,
            vec![format!("#4 fault: write_at failed (ENOSPC) {}", at(27))],
        ),
        (3, vec![format!("#5 fault: write_at cut short {}", at(27))]),
        (
            4,
            vec![
                format!("#5 fault: write_at cut short {}", at(27)),
                format!(
                    "#6 part: the short write_at moves all but the last byte, not 1 {}",
                    at(27)
                ),
            ],
        ),
        (
            5,
            vec![
                format!("#6 crash: the machine crashed before read_at {}", at(35)),
                format!("#7 pick: the crash tears the next unsynced item {}", at(35)),
                "  torn: 4 bytes written at 0 to disk0/f: the first 2 on the disk".into(),
            ],
        ),
        (
            6,
            vec![
                format!("#6 crash: the machine crashed before read_at {}", at(35)),
                format!("#7 pick: the crash keeps the next unsynced item {}", at(35)),
                "  kept: 4 bytes written at 0 to disk0/f".into(),
            ],
        ),
    ];
    for (want, rare) in cases {
        let src = DISK_FAULTS.replace(
            "const WANT: Int = 0;",
            &format!("const WANT: Int = {want};"),
        );
        let (code, out, err) = run("disk.weir", &src, &["explore", "--stop-on-failure"]);
        assert_eq!(code, 9, "WANT {want}: {out}{err}");
        let got: Vec<&str> = (out.lines()).filter_map(|l| l.strip_prefix("  ")).collect();
        assert_eq!(got, rare, "WANT {want}: {out}");
    }
    // The short part's second answer (the chain's `true` at 7 continuing 6's) moves half the
    // bytes, its first all but the last.
    let src = DISK_FAULTS.replace("const WANT: Int = 0;", "const WANT: Int = 4;");
    let (code, out, err) = run(
        "disk.weir",
        &src,
        &["run", "--coins", "5,6,7", "--explain-path"],
    );
    assert_eq!(code, 0, "{out}{err}");
    let got: Vec<&str> = (out.lines()).filter_map(|l| l.strip_prefix("  ")).collect();
    let half = format!(
        "#6 part: the short write_at moves half its bytes, not 1 {}",
        at(27)
    );
    assert_eq!(
        got,
        [format!("#5 fault: write_at cut short {}", at(27)), half],
        "{out}"
    );
}

/// What `--explain-path` names on paths of the std search programs (systems.md §21.4–§21.17):
/// a world's preemption (`preempts`, at the op it decides) and the task left waiting at the
/// deadlock, in the std function it waits in; a world's pick among tasks due at once and among
/// completions; a program-placed fault point; a node's crash through `crash_point`, in the
/// node's frames down to its task. Each line as the pinned program prints it.
#[test]
fn explain_path_names_world_draws_and_waiters() {
    let dir = Path::new(ROOT).join("tests/std");
    let cases: [(&str, &str, &[&str]); 6] = [
        (
            "search_lost_wakeup.weir",
            "1",
            &[
                "rare arms: 1",
                "  #1 preempt: the other ready tasks ran first at search_lost_wakeup.weir:16:33 in waiter ← task (search_lost_wakeup.weir:29:18)",
                "waiting at the deadlock: 1",
                "  park in Notify::notified at search_lost_wakeup.weir:16:33 in waiter ← task (search_lost_wakeup.weir:29:18)",
            ],
        ),
        (
            "search_lost_wakeup.weir",
            "0",
            &[
                "rare arms: 1",
                "  #0 pick: ran ahead of 1 task(s) due at the same time at search_lost_wakeup.weir:30:18 in task",
            ],
        ),
        (
            "search_fault_point.weir",
            "1",
            &[
                "rare arms: 1",
                "  #1 fault: the fault point fired at search_fault_point.weir:20:24 in server ← task (search_fault_point.weir:77:44)",
            ],
        ),
        (
            "search_fault_point.weir",
            "2",
            &[
                "rare arms: 1",
                "  #2 pick: close completed ahead of 1 older op(s) at search_fault_point.weir:28:9 in server ← task (search_fault_point.weir:77:44)",
            ],
        ),
        (
            "search_node_tasks.weir",
            "0",
            &[
                "rare arms: 1",
                "  #0 crash: the node crashed and restarts at search_node_tasks.weir:28:5 in server ← closure (search_node_tasks.weir:51:29) ← task (search_node_tasks.weir:51:21)",
            ],
        ),
        (
            "search_net_disk.weir",
            "0,2",
            &[
                "rare arms: 2",
                "  #0 pick: connect completed ahead of 1 older op(s) at search_net_disk.weir:79:17 in client ← task (search_net_disk.weir:93:26)",
                "  #2 pick: accept completed ahead of 1 older op(s) at search_net_disk.weir:63:19 in server ← closure (search_net_disk.weir:96:25)",
            ],
        ),
    ];
    for (file, coins, want) in cases {
        let (_, out, err) = weir_in(&dir, &["run", "--coins", coins, "--explain-path", file]);
        let got: Vec<&str> = out
            .lines()
            .take_while(|l| !l.starts_with("outcome:"))
            .collect();
        assert_eq!(got, want, "{file} {coins}: {out}{err}");
    }
}

/// A draw made in a clause of the program's own handler is explained in that clause's frame,
/// `Buggify.pass`, at the draw, then the performer's, which waits in the clause's `k`, then the
/// `with`'s code; and a `choice(n)` chain's answer counts its continuations only: `0,1` answers
/// 2, and the coin after it is its own rare arm.
#[test]
fn explain_path_names_a_user_clause_and_a_chain_answer() {
    let gate = "use std::rand::{Draw};\nuse std::sim::{world, Draws};\n\neffect Gate { once fn pass() -> Bool; }\n\nhandler Buggify for Gate with Draw {\n    once fn pass() cont k {\n        let f = Draw.fault(5);\n        resume k(!f)\n    }\n}\n\nfn guarded() -> Int with Gate {\n    if pass() { 1 } else { 2 }\n}\n\nfn main() -> Int with Alloc, Panic {\n    world(0, Draws::Search(1), || {\n        with Buggify { guarded() }\n    })\n}\n";
    let (code, out, err) = run(
        "gate.weir",
        gate,
        &["run", "--coins", "0", "--explain-path"],
    );
    assert_eq!(code, 0, "{out}{err}");
    let arm = "  #0 fault: the fault point fired at gate.weir:8:17 in Buggify.pass ← guarded \
               (gate.weir:14:8) ← closure (gate.weir:19:24) ← main (gate.weir:18:5)";
    assert_eq!(out.lines().nth(1), Some(arm), "{out}");
    let chain = "fn main() -> Int {\n    let a = choice(4);\n    let b = coin();\n    if b { a *% 10 } else { a }\n}\n";
    let (code, out) = weir(
        "ch.weir",
        chain,
        &["run", "--coins", "0,1,3", "--explain-path"],
    );
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "rare arms: 2\n  #0 choice: choice answered 2 at ch.weir:2:20 in main\n  \
         #3 coin: coin() answered true at ch.weir:3:13 in main\noutcome: value 20\ntrace: \n"
    );
}

/// Only `net_world`'s own `sync_errno` clause decides the sync it serves (decisions 5381, 6338):
/// its failed sync is explained at the program's `sync`, as the disk's faults are; a draw in a
/// program's handler whose op is also named `sync_errno` is explained in that clause's frame,
/// as any user clause's is. `tests/std/search_net_disk.weir` with the network's `fail` (which
/// fails syncs too) in place of `disk_faults`, coin 6: the first sync's failure.
#[test]
fn explain_path_places_a_sync_draw_by_its_handler() {
    let src = fixture("tests/std/search_net_disk.weir")
        .replace(
            "Draws::Search(2), Network { fail: 0,",
            "Draws::Search(1), Network { fail: 1,",
        )
        .replace(
            "Ok(d) => disk_faults(Disk { fail: 1, short: 0, full: 0, crash: 0 }, || {",
            "Ok(d) => ({",
        )
        .replace(
            "use std::sim::{net_world, Network, Draws, Disk, disk_faults, disk_root};",
            "use std::sim::{net_world, Network, Draws, disk_root};",
        );
    let (code, out, err) = run(
        "nsync.weir",
        &src,
        &["run", "--coins", "6", "--explain-path"],
    );
    assert_eq!(code, 0, "{out}{err}");
    let failed = [
        "rare arms: 1",
        "  #6 fault: sync failed (EIO) at nsync.weir:23:12 in sync_log ← store (nsync.weir:32:23) \
         ← serve (nsync.weir:47:20) ← server (nsync.weir:65:21) ← closure (nsync.weir:96:25)",
        "    not durable: 1 byte written at 0 to log",
    ];
    assert_eq!(out.lines().take(3).collect::<Vec<_>>(), failed, "{out}");
    let user = "use std::rand::{Draw};\nuse std::sim::{world, Draws};\n\neffect Store { once fn sync_errno() -> Bool; }\n\nhandler Flaky for Store with Draw {\n    once fn sync_errno() cont k {\n        let f = Draw.fault(5);\n        resume k(!f)\n    }\n}\n\nfn save() -> Int with Store {\n    if sync_errno() { 1 } else { 2 }\n}\n\nfn main() -> Int with Alloc, Panic {\n    world(0, Draws::Search(1), || {\n        with Flaky { save() }\n    })\n}\n";
    let (code, out, err) = run(
        "user.weir",
        user,
        &["run", "--coins", "0", "--explain-path"],
    );
    assert_eq!(code, 0, "{out}{err}");
    let arm = "  #0 fault: the fault point fired at user.weir:8:17 in Flaky.sync_errno ← save \
               (user.weir:14:8) ← closure (user.weir:19:22) ← main (user.weir:18:5)";
    assert_eq!(out.lines().nth(1), Some(arm), "{out}");
}

/// A crash takes back a creation and a rename no directory sync made durable, and a write no
/// sync did: the boot after it finds `data` missing once the first boot got past its rename.
const CRASH_TAKES_BACK: &str = r#"use std::fs::{Fs, Dir};
use std::memfs::{MemTree, root};
use std::sim::{disk_world, Disk, Draws};

fn first(d: &Dir, stage: &Atomic<Int>) -> Int with Fs {
    match d.open_or_create(b"log") {
        Ok(log) => {
            let s = d.sync();
            let abc = [97u8; 3];
            let w = log.write_at(&abc, 0usize);
            match d.open_or_create(b"tmp") {
                Ok(t) => {
                    let c = t.close();
                },
                Err(_) => (),
            };
            let m = d.rename(b"tmp", b"data");
            stage.store(1, SeqCst);
            let r = match log.size() {
                Ok(n) => n.wrap::<Int>(),
                Err(_) => -1,
            };
            let c = log.close();
            r
        },
        Err(_) => -1,
    }
}

fn boot(stage: &Atomic<Int>) -> Int with MemTree, Panic {
    match root() {
        Ok(d) => if stage.load(SeqCst) == 0 {
            first(&d, stage)
        } else {
            match d.open(b"data") {
                Ok(_) => 0,
                Err(_) => Panic.panic("lost"),
            }
        },
        Err(_) => -1,
    }
}

fn main() -> Int with Alloc, Loopback, Panic {
    let stage = atomic(0);
    disk_world(Draws::Search(1), Disk { fail: 0, short: 0, full: 0, crash: 1 }, || boot(&stage))
}
"#;

/// A sync of `f` fails, and `WANT` halts on what reads see after it: 0 its writes, 1 none.
const FAILED_SYNC: &str = r#"use std::fs::{Fs, Dir};
use std::memfs::{MemTree, root};
use std::sim::{disk_world, Disk, Draws};

const WANT: Int = 0;

fn work(d: &Dir, want: Int) -> Int with Fs, Panic {
    match d.open_or_create(b"f") {
        Ok(f) => {
            let s = d.sync();
            let abcd = [97u8; 4];
            match f.write_at(&abcd, 0usize) {
                Ok(4usize) => match f.sync() {
                    Ok(_) => (),
                    Err(_) => match f.size() {
                        Ok(4usize) => if want == 0 { Panic.panic("still read") },
                        Ok(0usize) => if want == 1 { Panic.panic("evicted") },
                        _ => (),
                    },
                },
                _ => (),
            };
            let c = f.close();
            0
        },
        Err(_) => -1,
    }
}

fn boot(want: Int) -> Int with MemTree, Panic {
    match root() {
        Ok(d) => work(&d, want),
        Err(_) => -1,
    }
}

fn main() -> Int with Alloc, Loopback, Panic {
    disk_world(Draws::Search(2), Disk { fail: 1, short: 0, full: 0, crash: 0 }, || boot(WANT))
}
"#;

/// What a crash or a failed sync did to each unsynced change, in the run's own names (systems.md
/// §21.14, decision 4525; newcomer report finding 7): under the crash's line, each creation,
/// rename and write it took back; under a failed sync's, the writes it left readable but never
/// durable, or, its rare arm, evicted. `weir run --coins <path> --explain-path` prints the same.
#[test]
fn crash_explanation_names_what_it_took_back() {
    let (code, out, err) = run(
        "names.weir",
        CRASH_TAKES_BACK,
        &["explore", "--stop-on-failure"],
    );
    assert_eq!(code, 9, "{out}{err}");
    let lines: Vec<&str> = out.lines().collect();
    let want = [
        "rare arms: 1",
        "  #5 crash: the machine crashed before size at names.weir:19:27 in first ← boot (names.weir:33:13) ← closure (names.weir:46:84)",
        "    lost: the creation of disk0/tmp",
        "    lost: the rename of disk0/tmp to disk0/data",
        "    lost: 3 bytes written at 0 to disk0/log",
        "outcome: halt \"lost\" at 37:27",
    ];
    assert_eq!(lines[2..8], want, "{out}");
    let coins = lines[1].strip_prefix("coin: ").expect("a coin line");
    let (code, replay, err) = run(
        "names.weir",
        CRASH_TAKES_BACK,
        &["run", "--coins", coins, "--explain-path"],
    );
    assert_eq!(code, 9, "{err}");
    assert_eq!(replay.lines().collect::<Vec<_>>()[..6], want, "{replay}");
    let cases = [
        (
            0,
            vec![
                "  #2 fault: sync failed (EIO) at failed.weir:13:37 in work ← boot (failed.weir:32:18) ← closure (failed.weir:38:84)",
                "    not durable: 4 bytes written at 0 to disk0/f",
            ],
        ),
        (
            1,
            vec![
                "  #2 fault: sync failed (EIO) at failed.weir:13:37 in work ← boot (failed.weir:32:18) ← closure (failed.weir:38:84)",
                "  #3 pick: the failed sync's writes are evicted from the cache at failed.weir:13:37 in work ← boot (failed.weir:32:18) ← closure (failed.weir:38:84)",
                "    lost: 4 bytes written at 0 to disk0/f",
            ],
        ),
    ];
    for (want, rare) in cases {
        let src = FAILED_SYNC.replace(
            "const WANT: Int = 0;",
            &format!("const WANT: Int = {want};"),
        );
        let (code, out, err) = run("failed.weir", &src, &["explore", "--stop-on-failure"]);
        assert_eq!(code, 9, "WANT {want}: {out}{err}");
        let got: Vec<&str> = (out.lines()).filter(|l| l.starts_with("  ")).collect();
        assert_eq!(got, rare, "WANT {want}: {out}");
    }
}

/// The launch demo's failing path explained (decision 4311; L7 newcomer report): each rare arm
/// is the draw that took it, what it did to its operation and where, in the program's own
/// frames, std's left out. `weir run --coins <path> --explain-path` prints the same lines.
#[test]
fn explore_explains_the_failing_path() {
    let dir = Path::new(ROOT).join("examples/bank");
    let (code, out, err) = weir_in(&dir, &["explore", "--stop-on-failure", "search.weir"]);
    assert_eq!(code, 9, "{out}{err}");
    let rare = [
        "rare arms: 2",
        "  #7 fault: send failed (ECONNRESET) at bank.weir:15:15 in bank::send_all ← bank::serve (bank.weir:72:32) ← task (search.weir:15:26)",
        "  #13 fault: send short: 1 of 4 bytes at bank.weir:15:15 in bank::send_all ← bank::call (bank.weir:88:8) ← bank::retry (bank.weir:98:15) ← bank::deposit (bank.weir:107:5) ← bank::client (bank.weir:119:13) ← closure (search.weir:16:17)",
    ];
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[2..5], rare, "{out}");
    let coins = lines[1].strip_prefix("coin: ").expect("a coin line");
    let (code, replay, err) = weir_in(
        &dir,
        &["run", "--coins", coins, "--explain-path", "search.weir"],
    );
    assert_eq!(code, 9, "{err}");
    assert_eq!(replay.lines().collect::<Vec<_>>(), lines[2..], "{replay}");
}

/// The launch demo (`examples/bank`, tutorial lesson 25, decision 4004): `weir explore
/// --stop-on-failure` finds the deposit `bank.weir`'s server applies twice within two faults, at
/// path 341, and `weir run --coins` with the path it prints, the indices of its two `true`
/// answers (decision 4520), replays the failure exactly.
#[test]
fn sim_demo_explore_finds_and_replays_the_double_deposit() {
    let dir = Path::new(ROOT).join("examples/bank");
    let (code, out, err) = weir_in(&dir, &["explore", "--stop-on-failure", "search.weir"]);
    assert_eq!(code, 9, "{out}{err}");
    let mut lines = out.lines();
    assert_eq!(
        lines.next(),
        Some("paths: 341 (stopped at failure), inconclusive: 0")
    );
    let coins = (lines.next())
        .and_then(|l| l.strip_prefix("coin: "))
        .expect("a coin line");
    assert_eq!(coins, "7,13");
    let found: Vec<&str> = lines.skip_while(|l| !l.starts_with("outcome:")).collect();
    assert_eq!(
        found,
        [
            "outcome: halt \"the balance is wrong: a deposit was lost or applied twice\" at 27:9",
            "trace: retry, fatal:the balance is wrong: a deposit was lost or applied twice",
        ]
    );
    let (code, replay, err) = weir_in(&dir, &["run", "--coins", coins, "search.weir"]);
    assert_eq!(code, 9, "{err}");
    assert_eq!(replay.lines().collect::<Vec<_>>(), found);
}

/// The program at `path`, from the crate root.
fn fixture(path: &str) -> String {
    std::fs::read_to_string(Path::new(ROOT).join(path)).expect("read program")
}

/// The program at `path` with the first `main` body line `from` made `to`: another entry of a
/// fixture with several.
fn with_entry(path: &str, from: &str, to: &str) -> String {
    let src = fixture(path);
    assert!(src.contains(from), "{path}: no `{from}`");
    src.replacen(from, to, 1)
}

/// The choices `weir run --trace-steps` printed on stderr `err`: `#p0 atomic-preempt = true`.
fn traced_choices(err: &str) -> Vec<&str> {
    (err.lines())
        .filter_map(|l| l.split_once(" choice ").map(|(_, c)| c))
        .collect()
}

#[path = "cli/mut_gate.rs"]
mod mut_gate;

#[path = "cli/cost.rs"]
mod cost;

#[path = "cli/cost_report.rs"]
mod cost_report;

#[path = "cli/kept_check.rs"]
mod kept_check;

#[path = "cli/kept_test.rs"]
mod kept_test;

#[path = "cli/host_map.rs"]
mod host_map;

#[path = "cli/skill.rs"]
mod skill;

#[path = "cli/report_text.rs"]
mod report_text;

#[path = "cli/one_module.rs"]
mod one_module;

#[path = "cli/ways_out.rs"]
mod ways_out;

const LOST_UPDATE: &str = "tests/std/search_lost_update.weir";

/// Pauses at atomic operations (systems.md §21.17, decisions 4590–4596) on
/// `tests/std/search_lost_update.weir`, whose two tasks bump a counter by a `load`, then a
/// `store`. `weir explore` meets 3 paths: the default, the second task first, and the first
/// paused after its load (`p0`), which loses an update; the point after its store, after which it
/// ended with no effect, takes no child, and the task that runs last, with no other ready, meets
/// no point. `--stop-on-failure` prints `p0`, explained at the load in the program's frames;
/// `weir run --coins p0` replays it, `--explain-path` explains it alike, and `--trace-steps`
/// shows the pause as choice `#p0`. `explore --conform` offers no pause. A read in one critical
/// section and the write in the next is found after the first; `fetch_add`, a
/// `compare_exchange` loop and one critical section pass every history. A point after which the
/// task ended with no effect takes no child, and an addition after it is an effect, one a fused
/// step takes too (`M::fused_call`): `bumped`, `added` and `added_twice` meet 2, 3 and 3 paths.
#[test]
fn searched_pause_found_explained_and_replayed() {
    let src = fixture(LOST_UPDATE);
    let lost = "halt \"lost update: the count is not 2\"";
    let (code, out) = weir("lost.weir", &src, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        format!(
            "paths: 3 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 2: 2 paths\n  {lost}: 1 paths\n"
        )
    );
    let halt = format!("outcome: {lost} at 61:5\ntrace: fatal:lost update: the count is not 2\n");
    let rare = "rare arms: 1\n  #p0 preempt: the other ready tasks ran after this load at \
                lost.weir:15:20 in bump ← bump_with (lost.weir:37:19) ← task (lost.weir:56:18)\n";
    let (code, out) = weir("lost.weir", &src, &["explore", "--stop-on-failure"]);
    assert_eq!(
        (code, out),
        (
            9,
            format!("paths: 3 (stopped at failure), inconclusive: 0\ncoin: p0\n{rare}{halt}")
        )
    );
    let (code, out) = weir("lost.weir", &src, &["run", "--coins", "p0"]);
    assert_eq!((code, out), (9, halt.clone()));
    let (code, out) = weir(
        "lost.weir",
        &src,
        &["run", "--coins", "p0", "--explain-path"],
    );
    assert_eq!((code, out), (9, format!("{rare}{halt}")));
    let (code, _, err) = run(
        "lost.weir",
        &src,
        &["run", "--coins", "p0", "--trace-steps"],
    );
    assert_eq!(
        (code, traced_choices(&err)),
        (9, vec!["#0 choice = false", "#p0 atomic-preempt = true"])
    );
    let (code, out) = weir("lost.weir", &src, &["explore", "--conform"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 2 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 2: 2 paths\n"
        )
    );
    // `split` and `whole` lock, so `main` takes `Lock` for them only (R-UnusedCap).
    let locking = |src: String| {
        src.replace(
            "fn main() -> Int with Alloc, Panic {",
            "fn main() -> Int with Alloc, Lock, Panic {",
        )
    };
    let split = locking(with_entry(LOST_UPDATE, "    racy()\n", "    split()\n"));
    let (code, out) = weir("split.weir", &split, &["explore", "--stop-on-failure"]);
    assert_eq!(code, 9, "{out}");
    assert!(
        out.starts_with(
            "paths: 3 (stopped at failure), inconclusive: 0\ncoin: p0\nrare arms: 1\n  \
             #p0 preempt: the other ready tasks ran after this critical section at \
             split.weir:43:13 in bump_split ← task (split.weir:69:29)\n"
        ),
        "{out}"
    );
    for (entry, paths) in [("rmw", 2), ("cas", 3), ("whole", 2)] {
        let src = with_entry(LOST_UPDATE, "    racy()\n", &format!("    {entry}()\n"));
        let src = if entry == "whole" { locking(src) } else { src };
        let (code, out) = weir("passes.weir", &src, &["explore"]);
        assert_eq!(
            (code, out),
            (
                0,
                format!(
                    "paths: {paths} (all), inconclusive: 0\noutcome: every path ends in an \
                     outcome\n  value 2: {paths} paths\n"
                )
            ),
            "{entry}"
        );
    }
    for (entry, paths) in [("bumped", 2), ("added", 3), ("added_twice", 3)] {
        let src = with_entry(LOST_UPDATE, "    racy()\n", &format!("    {entry}()\n"));
        let (code, out) = weir("added.weir", &src, &["explore"]);
        assert_eq!(
            (code, out),
            (
                0,
                format!(
                    "paths: {paths} (all), inconclusive: 0\noutcome: every path ends in an \
                     outcome\n  value 2: {paths} paths\n"
                )
            ),
            "{entry}"
        );
    }
}

/// A searched world pauses only when its `kinds` holds `PAUSE` (systems.md §21.17,
/// `M::may_pause`, decision 6333): `tests/std/search_lost_update.weir` under
/// `Draws::Scope(1, ORDER)`, its budget left but no pause looked for, explores the two orders
/// `--conform` does and no pause point.
#[test]
fn searched_world_without_pause_kind_offers_no_pause() {
    let src = fixture(LOST_UPDATE)
        .replace("Draws::Search(1)", "Draws::Scope(1, ORDER)")
        .replace(
            "use std::sim::{world, Draws};",
            "use std::sim::{world, Draws, ORDER};",
        );
    let (code, out) = weir("order.weir", &src, &["explore"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 2 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 2: 2 paths\n"
        )
    );
}

/// A task pauses while another thread's nested allocator run is open (`M::pausable`, decision
/// 10840), `tests/cli/pause-beside-nested.weir`: with no preemption (`--preemptions 0`) the
/// paths differ only by the world's pauses and the hand-overs inside `Up`'s clause, and the
/// two pauses taken while branch 0's run is open add two paths, each losing an update (7
/// paths, one of them value 1, when a pause waited for every nested run to end).
#[test]
fn a_task_pauses_beside_another_threads_nested_allocator_run() {
    let src = fixture("tests/cli/pause-beside-nested.weir");
    let (code, out) = weir("beside.weir", &src, &["explore", "--preemptions", "0"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 9 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 2: 6 paths\n  value 1: 3 paths\n"
        )
    );
}

/// A path that takes a pause and a `coin()` (decision 4592), `tests/cli/pause-mixed.weir`: each
/// space is indexed apart, so `--stop-on-failure` prints `1,p1` (the second pause point, then
/// the second coin-space answer, after the world's pick), `--explain-path` names each by its own
/// index in the order the run took them, and `weir run --coins 1,p1` replays it.
#[test]
fn a_path_mixing_coins_and_pauses_replays_as_explained() {
    let src = fixture("tests/cli/pause-mixed.weir");
    let (code, out) = weir("mixed.weir", &src, &["explore"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 5 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 2: 3 paths\n  value 1: 1 paths\n  halt \"lost update\": 1 paths\n"
        )
    );
    let halt = "outcome: halt \"lost update\" at 22:27\ntrace: fatal:lost update\n";
    let rare = "rare arms: 2\n  \
                #p1 preempt: the other ready tasks ran after this load at mixed.weir:10:20 in \
                bump ← task (mixed.weir:17:18)\n  \
                #1 coin: coin() answered true at mixed.weir:22:18 in main\n";
    let (code, out) = weir("mixed.weir", &src, &["explore", "--stop-on-failure"]);
    assert_eq!(
        (code, out),
        (
            9,
            format!("paths: 5 (stopped at failure), inconclusive: 0\ncoin: 1,p1\n{rare}{halt}")
        )
    );
    let (code, out) = weir(
        "mixed.weir",
        &src,
        &["run", "--coins", "1,p1", "--explain-path"],
    );
    assert_eq!((code, out), (9, format!("{rare}{halt}")));
    let (code, _, err) = run(
        "mixed.weir",
        &src,
        &["run", "--coins", "1,p1", "--trace-steps"],
    );
    assert_eq!(
        (code, traced_choices(&err)),
        (
            9,
            vec![
                "#0 choice = false",
                "#p0 atomic-preempt = false",
                "#p1 atomic-preempt = true",
                "#1 coin = true",
            ]
        )
    );
}

/// Where a pause point is (decisions 4590, 4593, 4596), each entry of
/// `tests/cli/pause-points.weir` explored: a task's own `with` keeps its code its own (a lost
/// update, 3 paths); a clause of a handler installed outside the world has none (2); std's
/// `Watch::get` has one at its return (a lost update); a point after which the task makes a
/// built-in call or performs takes a child (3), one after which it ends takes none (2), and the
/// world's body is no task, so its last point takes one (2, not 1); `Search(0)` and a seed world
/// offer none (1). A clause of std's handler the task installed itself has no point (2: its
/// seed's load and store would add 2). A world in a `par` branch makes a scheduler's choice
/// after each store, so the point before it takes a child though the task then ends (132 paths
/// since std's half of a scope's cancel, decision 14672, 131 at f32577a64 and 132 at 0701dbd34;
/// 127 before the world's `spawn` set its table's label, decision 12899, a store of its own each;
/// 125 before the `par`'s start was a choice, decision 6620, and 85 then if the store's choice
/// were not counted).
#[test]
fn pause_points_are_where_the_task_alone_runs() {
    let lost = "value 2: 2 paths\n  value 1: 1 paths\n";
    let cases = [
        ("inner", 3, lost),
        ("outer", 2, "value 2: 2 paths\n"),
        ("watched", 3, lost),
        ("then_builtin", 3, lost),
        ("then_ping", 3, lost),
        ("then_nothing", 2, "value 2: 1 paths\n  value 1: 1 paths\n"),
        ("body_last", 2, "value 6: 2 paths\n"),
        ("unsearched", 1, "value 2: 1 paths\n"),
        ("seeded", 1, "value 2: 1 paths\n"),
        ("in_std_clause", 2, "value 6: 2 paths\n"),
        ("in_par", 148, "value 2: 96 paths\n  value 1: 52 paths\n"),
    ];
    for (entry, paths, outcomes) in cases {
        // `main` takes what its entry uses, no more (R-UnusedCap).
        let row = match entry {
            "watched" => "Alloc, Lock, Panic",
            "in_par" => "Alloc, Panic, Threads",
            _ => "Alloc, Panic",
        };
        let src = with_entry(
            "tests/cli/pause-points.weir",
            "    inner()\n",
            &format!("    {entry}()\n"),
        )
        .replace(
            "fn main() -> Int with Alloc, Panic {",
            &format!("fn main() -> Int with {row} {{"),
        );
        let (code, out) = weir("points.weir", &src, &["explore"]);
        assert_eq!(
            (code, out),
            (
                0,
                format!(
                    "paths: {paths} (all), inconclusive: 0\noutcome: every path ends in an \
                     outcome\n  {outcomes}"
                )
            ),
            "{entry}"
        );
    }
}

/// A `cancel` of a paused task resumes it (decision 4595): in
/// `tests/std/search_net_cancel_ready.weir`'s `paused` the watcher, paused after its load
/// (`p0`) while the body stops the world, runs on when cancelled (its `event`) to a `park`
/// readied at once, which the world cancels; every one of the 7 paths ends as the world asked,
/// `p0` among them.
#[test]
fn a_cancelled_pause_runs_its_task_on() {
    let src = with_entry(
        "tests/std/search_net_cancel_ready.weir",
        "    (spawned() *% 10 +% ended()) *% 10 +% paused()\n",
        "    paused()\n",
    )
    .replacen(
        "    if flag.load(SeqCst) != 0 { wake(w) };\n",
        "    if flag.load(SeqCst) != 0 { event(\"ran on\"); wake(w) };\n",
        1,
    );
    let (code, out) = weir("paused.weir", &src, &["explore"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 7 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 3: 7 paths\n"
        )
    );
    let (code, out) = weir(
        "paused.weir",
        &src,
        &["run", "--coins", "p0", "--explain-path"],
    );
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "rare arms: 1\n  #p0 preempt: the other ready tasks ran after this load at \
             paused.weir:95:18 in watch ← task (paused.weir:107:36)\noutcome: value 3\ntrace: \
             ran on\n"
        )
    );
}

/// A task of an ended process takes no pause (`may_pause`): in `tests/cli/pause-killed.weir`
/// the crashed server's task, given the request's completion, runs on to its store, which
/// offers none (46 paths; 51 if it did).
#[test]
fn a_task_of_an_ended_process_never_pauses() {
    let src = fixture("tests/cli/pause-killed.weir");
    let (code, out) = weir("killed.weir", &src, &["explore"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 46 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 21: 8 paths\n  value -10: 30 paths\n  value -9: 8 paths\n"
        )
    );
}

/// `--explain-path` names a `pick` among sleepers due at once by the task it ran ahead of the
/// others (`ran ahead of 1 task(s) due at the same time`, at that task's frames), not by the
/// completion after it.
#[test]
fn explain_path_names_the_task_a_pick_ran_ahead() {
    let src = "use std::sim::{net_world, Network, Draws};\n\
               fn main() -> Int with Alloc, Loopback, Panic {\n    \
               let c = atomic(0);\n    \
               net_world(0, Draws::Search(1), Network { fail: 0, short: 0, latency: 0, cut: 0 }, || {\n        \
               spawn(|| { sleep(5); c.store(1, SeqCst) });\n        \
               spawn(|| { sleep(5); c.store(2, SeqCst) });\n        \
               0\n    \
               });\n    \
               c.load(SeqCst)\n\
               }\n";
    let (code, out) = weir("pick.weir", src, &["run", "--coins", "0", "--explain-path"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "rare arms: 1\n  #0 pick: ran ahead of 1 task(s) due at the same time at \
             pick.weir:6:18 in task\noutcome: value 1\ntrace: \n"
        )
    );
}

/// `weir fmt --write` replaces the file whole or not at all (docs/state-machines.md, issue C1):
/// a write that fails partway (here at the file-size limit) leaves the source as it was, where
/// truncating it in place left its first KiB; a symlink is written through, and the file keeps
/// its permissions.
#[test]
fn fmt_write_replaces_whole_or_not_at_all() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Scratch::new("cli-fmt-write");
    let body: String = (0..200)
        .map(|i| format!("fn f{i}()->Int{{ {i} }}\n"))
        .collect();
    let src = format!("{body}fn main()->Int{{ 0 }}\n");
    let path = dir.join("big.weir");
    std::fs::write(&path, &src).expect("write program");
    let limited = Command::new("bash")
        .args([
            "-c",
            r#"trap '' XFSZ; ulimit -f 1; exec "$0" fmt --write "$1""#,
        ])
        .arg(env!("CARGO_BIN_EXE_weir"))
        .arg(&path)
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    assert_eq!(limited.status.code(), Some(2), "{limited:?}");
    assert_eq!(std::fs::read_to_string(&path).expect("read"), src);

    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o640)).expect("chmod");
    let link = dir.join("link.weir");
    std::os::unix::fs::symlink(&path, &link).expect("symlink");
    let (code, _, err) = weir_in(dir.path(), &["fmt", "--write", "link.weir"]);
    assert_eq!(code, 0, "{err}");
    assert!(std::fs::symlink_metadata(&link).expect("link").is_symlink());
    let formatted = std::fs::read_to_string(&path).expect("read");
    assert!(formatted.starts_with("fn f0() -> Int {"), "{formatted}");
    let mode = std::fs::metadata(&path).expect("stat").permissions().mode();
    assert_eq!(mode & 0o777, 0o640);
}

/// `weir fmt --check` on a file that is not canonical exits 6 and prints the file against its
/// canonical layout as a unified diff, one hunk per change with three lines of context; on a
/// canonical file it exits 0 and prints nothing.
#[test]
fn fmt_check_prints_the_diff() {
    let dir = Scratch::new("cli-fmt-check");
    let mid =
        "fn b() -> Int {\n    2\n}\n\nfn c() -> Int {\n    3\n}\n\nfn d() -> Int {\n    4\n}\n";
    let src = format!("fn a()->Int{{ 1 }}\n\n{mid}\nfn e()->Int{{ 5 }}\n");
    std::fs::write(dir.join("x.weir"), &src).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["fmt", "--check", "x.weir"]);
    assert_eq!((code, err.as_str()), (6, "x.weir: not formatted\n"));
    assert_eq!(
        out,
        "--- x.weir\n\
         +++ x.weir (formatted)\n\
         @@ -1,4 +1,6 @@\n\
         -fn a()->Int{ 1 }\n\
         +fn a() -> Int {\n\
         +    1\n\
         +}\n\
         \x20\n\
         \x20fn b() -> Int {\n\
         \x20    2\n\
         @@ -12,4 +14,6 @@\n\
         \x20    4\n\
         \x20}\n\
         \x20\n\
         -fn e()->Int{ 5 }\n\
         +fn e() -> Int {\n\
         +    5\n\
         +}\n"
    );
    let canonical = format!("fn a() -> Int {{\n    1\n}}\n\n{mid}");
    std::fs::write(dir.join("y.weir"), canonical).expect("write program");
    assert_eq!(
        weir_in(dir.path(), &["fmt", "--check", "y.weir"]),
        (0, String::new(), String::new())
    );
}

const UNFORMATTED: &str = "fn b()->Int{ 2 }\n";
const FORMATTED: &str = "fn b() -> Int {\n    2\n}\n";

/// `weir fmt --check <dir>` and `--write <dir>` reach every `.weir` file beneath the directory
/// in path order: not a `.w` file, nor a hidden directory, `target`, or anything behind a
/// symlink, so nothing outside the tree is read or rewritten. `--check` prints each
/// non-canonical file's diff and exits 6; `--write` rewrites those files, prints `wrote <file>`
/// for each and leaves the tree canonical.
#[test]
fn fmt_walks_a_directory() {
    let dir = Scratch::new("cli-fmt-dir");
    write_tree(
        dir.path(),
        &[
            ("d/ok.weir", FORMATTED),
            ("d/bad.weir", UNFORMATTED),
            ("d/sub/deep.weir", UNFORMATTED),
            ("d/zed.weir", UNFORMATTED),
            ("d/core.w", "fn main() -> Int { 1 }\n"),
            ("d/.hidden/h.weir", UNFORMATTED),
            ("d/target/t.weir", UNFORMATTED),
            ("outside/ext.weir", UNFORMATTED),
        ],
    );
    std::os::unix::fs::symlink(dir.join("outside"), dir.join("d/linked")).expect("symlink");
    std::os::unix::fs::symlink(dir.join("outside/ext.weir"), dir.join("d/ext.weir"))
        .expect("symlink");
    let changed = ["d/bad.weir", "d/sub/deep.weir", "d/zed.weir"];
    let skipped = ["d/.hidden/h.weir", "d/target/t.weir", "outside/ext.weir"];
    let (code, out, err) = weir_in(dir.path(), &["fmt", "--check", "d"]);
    assert_eq!(code, 6, "{out}{err}");
    let not_formatted: String = (changed.iter())
        .map(|f| format!("{f}: not formatted\n"))
        .collect();
    assert_eq!(err, not_formatted);
    let headers: Vec<&str> = out.lines().filter(|l| l.starts_with("--- ")).collect();
    assert_eq!(
        headers,
        ["--- d/bad.weir", "--- d/sub/deep.weir", "--- d/zed.weir"],
        "{out}"
    );
    assert!(
        out.contains("+++ d/sub/deep.weir (formatted)\n@@ -1,1 +1,3 @@\n"),
        "{out}"
    );

    let (code, out, err) = weir_in(dir.path(), &["fmt", "--write", "d"]);
    let wrote: String = changed.iter().map(|f| format!("wrote {f}\n")).collect();
    assert_eq!((code, out, err), (0, wrote, String::new()));
    let text = |f: &str| std::fs::read_to_string(dir.join(f)).expect("read");
    for f in changed {
        assert_eq!(text(f), FORMATTED, "{f}");
    }
    for f in skipped {
        assert_eq!(text(f), UNFORMATTED, "{f}");
    }
    for mode in ["--write", "--check"] {
        assert_eq!(
            weir_in(dir.path(), &["fmt", mode, "d"]),
            (0, String::new(), String::new())
        );
    }
}

/// `weir fmt` prints one file; a directory or several paths need `--check` or `--write` (a
/// usage error). Every path is formatted whatever an earlier one did, and the exit is the
/// first of 2 (an unreadable path, a `.w` file named), 1 (`S-Parse`) and 6 (not canonical).
#[test]
fn fmt_over_paths_needs_a_mode_and_exits_with_the_worst() {
    let dir = Scratch::new("cli-fmt-paths");
    write_tree(
        dir.path(),
        &[
            ("p/a_broken.weir", "fn main(\n"),
            ("p/b_bad.weir", UNFORMATTED),
            ("ok.weir", FORMATTED),
            ("bad.weir", UNFORMATTED),
            ("core.w", "fn main() -> Int { 1 }\n"),
        ],
    );
    let fmt = |args: &[&str]| {
        let mut all = vec!["fmt", "--format", "short"];
        all.extend(args);
        weir_in(dir.path(), &all)
    };
    assert_eq!(fmt(&["bad.weir"]), (0, FORMATTED.into(), String::new()));
    let usage = usage_of("fmt");
    let refused =
        format!("weir: a directory or several paths need `--check` or `--write`\n{usage}\n");
    for args in [&["p"][..], &["ok.weir", "bad.weir"]] {
        assert_eq!(fmt(args), (2, String::new(), refused.clone()), "{args:?}");
    }
    let missing = format!("weir: missing <file>\n{usage}\n");
    for args in [&[][..], &["--check"]] {
        assert_eq!(fmt(args), (2, String::new(), missing.clone()), "{args:?}");
    }

    let diff = "--- p/b_bad.weir\n+++ p/b_bad.weir (formatted)\n";
    let cases: [(&[&str], i32, &str); 7] = [
        (&["bad.weir", "ok.weir"], 6, "bad.weir: not formatted\n"),
        (&["ok.weir", "bad.weir"], 6, "bad.weir: not formatted\n"),
        (&["p"], 1, "p/a_broken.weir:2:1: error[S-Parse]"),
        (&["bad.weir", "p"], 1, "p/b_bad.weir: not formatted\n"),
        (&["missing.weir", "p"], 2, "missing.weir: "),
        (&["p", "missing.weir"], 2, "error[S-Parse]"),
        (
            &["core.w", "p"],
            2,
            "core.w: only surface `.weir` files have a formatter",
        ),
    ];
    for (paths, want, said) in cases {
        let mut args = vec!["--check"];
        args.extend(paths);
        let (code, out, err) = fmt(&args);
        assert_eq!(code, want, "{paths:?}: {out}{err}");
        assert!(err.contains(said), "{paths:?}: {err}");
        assert_eq!(paths.contains(&"p"), out.contains(diff), "{paths:?}: {out}");
    }

    // A directory that cannot be listed is an unreadable path; the files beside it are formatted.
    use std::os::unix::fs::PermissionsExt;
    let closed = dir.join("p/closed");
    std::fs::create_dir(&closed).expect("mkdir");
    std::fs::set_permissions(&closed, std::fs::Permissions::from_mode(0o000)).expect("chmod");
    // Root lists it whatever its mode.
    if std::fs::read_dir(&closed).is_err() {
        std::fs::write(dir.join("p/a_broken.weir"), FORMATTED).expect("write");
        let (code, out, err) = fmt(&["--write", "p"]);
        assert_eq!((code, out.as_str()), (2, "wrote p/b_bad.weir\n"), "{err}");
        assert!(err.starts_with("p/closed: "), "{err}");
    }
    std::fs::set_permissions(&closed, std::fs::Permissions::from_mode(0o755)).expect("chmod");
}

#[test]
fn explore_inconclusive_paths() {
    let src = "fn main() -> Int { if coin() { loop { () } } else { if coin() { loop { () } } else { 1 } } }\n";
    let (code, out) = weir("inconclusive.w", src, &["explore"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 3 (all), inconclusive: 2\n\
         outcome: inconclusive (2 of 3 paths exhausted fuel, depth or memory, or deadlocked; \
         2 out of fuel: per-path limit 1000000; raise it with `--max-fuel <n>`)\n\
         partial: 1 of 3 paths end in an outcome\n  value 1: 1 paths\n"
    );
}

#[test]
fn raw_static_views_are_read_only() {
    for op in [
        "ptr_write(p, 2u8)",
        "ptr_mut(p)",
        "ptr_slice_mut(p, 1usize)",
        "destroy_raw(p)",
        "ptr_copy(p, p, 1usize)",
        "ptr_move(p, p, 1usize)",
    ] {
        let src = format!(
            r#"fn main() -> Int {{
    let p = slice_ptr(b"a");
    unsafe {{ let x = {op}; 0 }}
}}"#
        );
        let (code, out, err) = run("static.w", &src, &["run"]);
        assert_eq!(code, 3, "{op}: {err}{out}");
        assert!(
            out.contains("violation[raw]") && out.contains("static byte string"),
            "{op}: {out}"
        );
        // A view of a constant's static is as read-only (W-Const clause 7).
        let table = src
            .replace("fn main", "const T: Array[2] u8 = [97, 98];\nfn main")
            .replace("slice_ptr(b\"a\")", "slice_ptr(array_view(&T))");
        let (code, out, err) = run("table.w", &table, &["run"]);
        assert_eq!(code, 3, "{op}: {err}{out}");
        assert!(
            out.contains("violation[raw]") && out.contains("`const`"),
            "{op}: {out}"
        );
    }
}

/// A raw allocation the machine cannot hold ends the run inconclusive, as fuel does; it once
/// panicked the interpreter (`0 -% 1` slots, found by the mutation fuzzer).
#[test]
fn oversized_raw_allocation_is_inconclusive() {
    let src = "use std::buf::{Buf::with_capacity as buf_with_capacity};\n\
               struct D: destruct { id: Int } drop { () }\n\
               fn main[al: Alloc, fr: Free]() -> Int {\n    \
               let v = buf_with_capacity<D>[al](0 -% 1);\n    \
               destroy[fr] v;\n    0\n}\n";
    let (code, out) = weir("oversized.w", src, &["run"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "outcome: inconclusive (memory limit exhausted)\ntrace: \n"
    );
}

/// A raw allocation counts its element's bytes against the memory limit, not a 16-byte value
/// slot each (decision 14041): 48 live regex caches, each reserving its two lazy DFAs' 2 MiB
/// stores of `u32`s, stay under the limit, where counting 16 bytes a slot ended the run before 20.
#[test]
fn many_live_regexes_fit_the_memory_limit() {
    let src = "use std::buf::{Buf};\nuse std::regex::{Cache, Regex};\n\n\
               fn main() -> usize with Alloc, Panic {\n    \
               let Ok(re) = Regex::new(b\"[a-z]+[0-9]\") else { Panic.panic(\"does not compile\") };\n    \
               let all: Buf<Cache> = Buf::new();\n    \
               for _ in 0..48 { all.push(re.cache()) }\n    \
               let c: usize = 0;\n    \
               for i in 0..all.len() { if re.is_match(&mut all[i], b\"abc1\") { c += 1 } }\n    \
               c\n}\n";
    let (code, out) = weir("regexes.weir", src, &["run"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out, "outcome: value 48\ntrace: \n");
}

/// The explicit-drop monitor names what a value abandons by its count: an `Arc` handle is not
/// called an `Rc` one (decision 775; kills `src/interp/drop.rs:378:17: delete match arm
/// ObjKind::Rc(Count::Atomic)` in `M::abandoned`).
#[test]
fn abandoned_arc_handle_is_named() {
    let src = "struct V: forget { v: Int }\n\
               struct L: linear { r: Arc[heap] V }\n\
               fn main[al: Alloc[heap], fr: Free, f: Fatal]() -> Int {\n    \
               let l = L { r: arc[al](V { v: 1 }) };\n    \
               discard l;\n    f.fatal(\"after\")\n}\n";
    let (code, out) = weir("abandon.w", src, &["run", "--unchecked"]);
    assert_eq!(code, 3, "{out}");
    assert_eq!(
        out,
        "violation[explicit-drop]: `l: L` is discarded owning an `Arc` handle, which is never \
         destroyed at 5:5\ntrace: \n"
    );
}

/// An unchecked run reuses no ended slot, so the borrow-liveness monitor names the local whose
/// scope ended, not a later occupant of its slot (decision 4444; kills `src/check/index.rs:893:9:
/// replace Index<'p>::checked -> bool with true`, which names `m` here).
#[test]
fn unchecked_run_names_the_ended_local_not_its_slot_reuser() {
    let src = include_str!("corpus/reject/R-guard-assign-borrow-escape.w");
    let (code, out) = weir("escape.w", src, &["run", "--unchecked"]);
    assert_eq!(code, 3, "{out}");
    assert_eq!(
        out,
        "violation[borrow-liveness]: `x` is used after its scope ended at 12:5\ntrace: \n"
    );
}

/// A task of an inner one-thread executor's scope parked on the outer executor: R-Held refuses
/// it (decision 12996), but the interpreter still runs it unchecked, and the outer `finally`
/// reads the parked continuation's group in its own table, which has none (`M::group_of`'s
/// table guard, decision 12861): value 1, no halt.
#[test]
fn unchecked_inner_task_parked_on_outer_reads_no_group_of_its_table() {
    let src = include_str!("corpus/reject/R-group-inner-task-parks-on-outer.w");
    let (code, out) = weir("parks.w", src, &["run", "--unchecked"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 1\ntrace: \n"));
}

/// A task handed to the caller's executor holding a handle into a region parameter is refused at
/// the hand-over with what to write instead (decision 13230): the corpus compares only the
/// (rule, line) set. The advice followed, the task forked into a scope the function installs and
/// the write after that scope, checks.
#[test]
fn held_region_param_handle_names_the_scope() {
    let src = include_str!("corpus/reject/R-held-region-param-handle-escape.w");
    let (code, _, err) = run("esc.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "esc.w:64:13: error[R-Escape]: a `held` argument is a task that may run until `Tasks`'s \
         `finally` ends, and it holds a `Ref[q] Node`, whose storage lies in region `q`, which \
         this code binds nowhere: that storage may end first, and code beside the task may write \
         it unseen. Fork it into a scope this code installs over `t`, whose `with` ends first \
         (`with sc = Scope[t](t.open()) { sc.fork(…) }`); or capture a borrow the caller lends \
         instead (a parameter of type `&…`), which `t`'s bound can name `inside(…)`; or hand the \
         task over where `q`'s owner is bound\n"
    );
    let fixed = src.replace(
        "    t.spawn(|| -> Unit { let k = y.v; });\n    t.yield_now();\n    y.v = 2\n",
        "    with s = Scope[t](t.open()) {\n        s.fork(|| -> Unit { let k = y.v; });\n        \
         t.yield_now()\n    };\n    y.v = 2\n",
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("esc.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// In a clause the same hand-over names no scope and no borrow, which a clause cannot write, but
/// the handler's `finally` with a scope over the executor (decision 13230); the advice followed
/// checks.
#[test]
fn held_region_param_handle_in_a_clause_names_finally() {
    let src = include_str!("corpus/reject/R-held-clause-region-param-handle.w");
    let (code, _, err) = run("cl.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "cl.w:64:118: error[R-Escape]: a `held` argument is a task that may run until `Tasks`'s \
         `finally` ends, and it holds a `Ref[q] Node`, whose storage lies in region `q`, which \
         this code binds nowhere: that storage may end first, and code beside the task may write \
         it unseen. A clause can neither install a scope nor name that storage to a bound: hand \
         the task over from the handler's `finally`, inside a scope over the executor; or hand \
         the task over where `q`'s owner is bound\n"
    );
    let fixed = src.replace(
        "tail put() { let p = self.n; t.spawn(|| -> Unit { let k = p.v; }) } }",
        "tail put() { () } finally { let p = self.n; with s = Scope[t](t.open()) { \
         s.fork(|| -> Unit { let k = p.v; }) } } }",
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("cl.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A `noalias` hit through `&mut`s the user's `unsafe` code made with `ptr_mut` is that code's
/// obligation (core.md §8.24 *Reporting*, decision 10820): evaluated at compile time it is
/// R-Comptime with a note at the `unsafe` code, not an internal error naming a soundness bug.
/// The corpus compares only the (rule, line) set, which is R-Comptime either way.
#[test]
fn const_noalias_hit_through_unsafe_ptr_mut_is_the_programs_fault() {
    let src = include_str!("corpus/reject/R-const-noalias-unsafe-ptr-mut.w");
    let (code, _, err) = run("const.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "const.w:19:1: error[R-Comptime]: evaluating `N` trips the `noalias` monitor: `g`'s \
         noalias parameter `a`: a raw slot was read through it and written through another \
         route during the call\n\
         const.w:7:50: note: the `unsafe` code that broke its obligation\n"
    );
}

/// A `par` whose branches each take a `held` parameter is refused at the `par`, with what to
/// write instead (decision 12800). The corpus compares only the (rule, line) set.
#[test]
fn held_task_in_par_names_the_par_and_the_fix() {
    let src = include_str!("corpus/reject/R-exec-held-par-two-branches.w");
    let (code, _, err) = run("par.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "par.w:7:35: error[R-Held]: the branches of `par` may each take `f` with `task(f)`, \
         which makes a task once per branch, on several threads, of an argument its perform \
         site checked as a task that runs once: make the task and hand it on once, before the \
         `par` (`slot_push_ready(self.s, task(f));`), or perform the op once per task at the \
         perform site\n"
    );
    // The advice, followed: the statement it quotes moved before the `par`.
    let take = "slot_push_ready(self.s, task(f))";
    let fixed = src.replace(
        &format!("par[th] i in 0..2 {{ {take} }}"),
        &format!("{take}; par[th] i in 0..2 {{ () }}"),
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("par.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A task calling a callback parameter whose literal captures a local of the executor's `with`
/// names the capture and the two ways out, and the first followed checks: `a` bound before the
/// executor (decision 13070).
#[test]
fn held_task_callback_names_its_capture_and_the_fix() {
    let src = include_str!("corpus/reject/R-held-task-callback-captures-end.w");
    let (code, _, err) = run("cb.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    for want in [
        "cb.w:29:11: error[R-Bound]: the `Tasks` capability supplied for `t` does not satisfy `f`'s bound: the callback passed for `g` captures `a`, which is not bound outside its `with`; `t: inside(g)` required",
        "it calls callback `g`, whose captures its caller bound and which may end first: install the executor inside what `g` captures (`inside(g)` on its bound), or write the code the task runs in its literal",
    ] {
        assert!(err.contains(want), "{err}");
    }
    let fixed = src.replace(
        "    with t = Exec(slots[al]()) {\n        let a = atomic(0);\n",
        "    let a = atomic(0);\n    with t = Exec(slots[al]()) {\n",
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("cb.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    // A borrow parameter's referent the task captures keeps its own words.
    let borrowed = src
        .replace(
            "(g: fn() -> Unit portable) -> Unit {\n    t.spawn(|| -> Unit { g() })",
            "(g: &Atomic[Int]) -> Unit {\n    t.spawn(|| -> Unit { let o = fetch_add(g, 1, SeqCst); () })",
        )
        .replace(
            "f[t](|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });",
            "f[t](&a);",
        );
    assert_ne!(borrowed, src);
    let (code, _, err) = run("cb.w", &borrowed, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("argument `g` borrows `a`, which is not bound outside its `with`")
            && err.contains("and it captures `*g`, which may end first"),
        "{err}"
    );
}

/// A `pub` function's interface names, per callback, the executors whose tasks call it (`called
/// in tasks of t`) or that the function installs its own (`called in a task of its own
/// executor`), and `--check` reads both back (decision 13071).
#[test]
fn interface_names_the_executors_a_callback_runs_under() {
    let src = include_str!("corpus/accept/A-held-task-callback-declared-inside.w").replace(
        "fn main[al: Alloc]() -> Int {",
        "pub fn own[al: Alloc {alloc: tail} portable](g: fn() -> Unit within edges {S} portable) -> Unit {\n    with t = Exec(slots[al]()) { t.spawn(|| -> Unit { g() }); () }\n}\nfn main[al: Alloc]() -> Int {\n    own[al](|| -> Unit { () });",
    );
    let (code, iface) = weir("iface-tasks.w", &src, &["interface"]);
    assert_eq!(code, 0, "{iface}");
    for line in [
        "  callback g: envelope edges {A}; called in tasks of t\n",
        "  callback g: envelope edges {S}; called in a task of its own executor\n",
    ] {
        assert!(iface.contains(line), "{iface}");
    }
    let dir = Scratch::new("cli-tasks");
    let committed = dir.join("tasks.iface");
    std::fs::write(&committed, &iface).expect("write iface");
    let path = committed.to_str().expect("utf-8 path");
    let (code, out) = weir("iface-tasks.w", &src, &["interface", "--check", path]);
    assert_eq!((code, out.as_str()), (0, "ok\n"));
}

/// A callback a task calls takes edges only to that task's executor, as the task's own literal
/// does: the refusal names the callee that calls it in a task and R-Held clause 8, and the
/// advice followed (the handler installed inside the callback) checks (decision 13071).
#[test]
fn held_task_callback_edges_name_the_task() {
    let src = include_str!("corpus/reject/R-held-scope-callback-aborts.w");
    let (code, _, err) = run("ab.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "ab.w:58:35: error[R-Held]: the callback passed for `g`, which `f` calls in a task, may \
         abort through `p`, which is not the executor of the task it runs in: a task runs where \
         `Tasks`'s clauses resume it, outside this code, and takes edges only to that handler \
         (R-Held clause 8); handle the error inside the callback and hand the outcome back \
         through a `Join`, or perform on the executor\n"
    );
    let fixed = src.replace(
        "f[s](|| -> Unit { p.go() });",
        "f[s](|| -> Unit { with q = H { q.go() } });",
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("ab.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A closure supplied for an op parameter declaring an edge limit is held to it at the perform
/// site, as at a call of a function declaring it: the refusal names the parameter, the op and
/// the declared edges, and the closure taking none checks (decision 13745).
#[test]
fn op_edges_limit_names_the_op() {
    let src = include_str!("corpus/reject/R-envelope-op-edges-limit.w");
    let (code, _, err) = run("el.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "el.w:11:32: error[R-Envelope]: the callback passed for `f` takes edges {A, S}, outside \
         `h.go`'s declared envelope {}\n"
    );
    let fixed = src.replace("h.go(|| -> Int { z.y() })", "h.go(|| -> Int { 1 })");
    assert_ne!(fixed, src);
    let (code, out, err) = run("el.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// The same refusal for a `held(g)` parameter names `task_in(g, f)` in the advice, and the
/// advice followed checks (decision 12858).
#[test]
fn held_task_in_par_names_task_in() {
    let src = include_str!("corpus/reject/R-group-task-in-par.w");
    let (code, _, err) = run("par.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "par.w:17:49: error[R-Held]: the branches of `par` may each take `f` with \
         `task_in(g, f)`, which makes a task once per branch, on several threads, of an argument \
         its perform site checked as a task that runs once: make the task and hand it on once, \
         before the `par` (`slot_push_ready(self.s, task_in(g, f));`), or perform the op once \
         per task at the perform site\n"
    );
    let take = "slot_push_ready(self.s, task_in(g, f))";
    let fixed = src.replace(
        &format!("par[th] i in 0..2 {{ {take} }}"),
        &format!("{take}; par[th] i in 0..2 {{ () }}"),
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("par.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A `held(g)` parameter's misuse names `task_in(g, f)` and the group, not `task(f)`, which
/// the corpus's (rule, line) set cannot tell apart (decision 12858).
#[test]
fn held_g_misuse_names_task_in() {
    let src = include_str!("corpus/reject/R-group-held-g-called.w");
    let (code, _, err) = run("called.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "called.w:67:45: error[R-Held]: a `held(g)` op parameter is used only as \
         `task_in(g, f)`, `g` this clause's own group parameter, unassigned: the task counts in \
         the group its perform site named\n\
         called.w:67:5: error[R-Envelope]: clause `hand` calls op argument `f` where R-Edge \
         admits only {S}; an op argument's callback may take {A, S}\n"
    );
}

/// The same wording where the parameter is used as a value, not called.
#[test]
fn held_g_value_use_names_task_in() {
    let src = include_str!("corpus/reject/R-group-held-g-other-call.w");
    let (code, _, err) = run("other.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with(
            "other.w:67:106: error[R-Held]: a `held(g)` op parameter is used only as \
             `task_in(g, f)`, `g` this clause's own group parameter, unassigned: the task counts \
             in the group its perform site named\n"
        ),
        "{err}"
    );
}

/// A task that suspends on, or aborts through, a handler other than its executor is refused
/// where it does, with what to write instead (R-Held clause 8, decision 12940); an abort a
/// capability parameter's bound could rule out reaches the caller as R-Bound, quoting it. The
/// corpus compares only the (rule, line) set.
#[test]
fn held_task_other_handler_names_the_fix() {
    let src = include_str!("corpus/reject/R-spawn-resume-task-suspends-outside.w");
    let (code, _, err) = run("s.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "s.w:22:53: error[R-Held]: this task may suspend on `io`, which is not the executor it \
         is handed to: a task runs where `T`'s clauses resume it, outside this code, and \
         suspends only on that handler; perform on the executor, or install the handler inside \
         the task\n"
    );
    // The advice, followed: the task installs `G` itself.
    let fixed = src.replace("io.y(); event", "with g = G { g.y() }; event");
    assert_ne!(fixed, src);
    let (code, out, err) = run("s.w", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let src = include_str!("corpus/reject/R-held-task-aborts-through-param.w");
    let (code, _, err) = run("a.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "`p.go: tail` required: R-Held: this task may abort through `p`, which is not the \
             executor it is handed to: a task runs where `Tasks`'s clauses resume it, outside \
             this code, and takes edges only to that handler; handle the error inside the task \
             and hand the outcome back through a `Join`, or perform on the executor\n"
        ),
        "{err}"
    );
    // A `std::task::Pool` task waiting on a user `Clock` around the pool, whose `sleep` clause
    // is `once`: its cancellation is no `Throw`, so the advice is the suspension's, and
    // following it (the clock installed inside the closure) checks.
    let src = "use std::task::{Pool};
use std::time::{Clock};
handler Ticks(t: Atomic<Int>): shared for Clock {
    fn now() { self.t.load(SeqCst) }
    once fn sleep(d: Int) cont k { let _ = self.t.fetch_add(d, SeqCst); resume k(()) }
}
fn main() -> Int with Alloc, Reactor, Sys, Threads {
    let out = atomic(0);
    with c = Ticks(atomic(0)) {
        with Pool(slots(), 1, atomic(false)) {
            spawn(|| { c.sleep(5); let _ = out.fetch_add(1, SeqCst); })
        };
        out.fetch_add(c.now(), SeqCst)
    };
    out.load(SeqCst)
}
";
    let (code, _, err) = run("c.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "c.weir:11:24: error[R-Held]: this task may suspend on `Clock`, which is not its \
             executor: a task runs where `std::task::Tasks`'s clauses resume it, outside this \
             code, and suspends only on that handler; perform on the executor, or install the \
             handler inside the closure\n"
        ),
        "{err}"
    );
    assert!(!err.contains("catch"), "{err}");
    let fixed = src.replace(
        "spawn(|| { c.sleep(5);",
        "spawn(|| { with t = Ticks(atomic(0)) { t.sleep(5) };",
    );
    assert_ne!(fixed, src);
    let (code, out, err) = run("c.weir", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A frozen-referent violation names the storage written: a local by name, an object by its
/// type. The corpus compares only the monitor of an `UNCHECKED` line, so this pins the whole
/// violation (decision 6582; kills `src/interp/place.rs` `frozen`'s deleted arms).
#[test]
fn frozen_referent_names_the_storage_written() {
    for (name, src, want) in [
        (
            "whole.w",
            include_str!("corpus/reject/R-frozen-whole-struct-field-written.w"),
            "violation[frozen-referent]: a shared borrow is used after `s`, which it freezes, \
             was written at 10:13\ntrace: \n",
        ),
        (
            "box.w",
            include_str!("corpus/reject/R-frozen-box-field-written.w"),
            "violation[frozen-referent]: a shared borrow is used after a `P`, which it freezes, \
             was written at 10:13\ntrace: \n",
        ),
    ] {
        let (code, out) = weir(name, src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{name}: {out}");
        assert_eq!(out, want, "{name}");
    }
}

/// A region-identity violation names where the storage lies and the region its type names, the
/// root heap as `heap` and another region by its class and number. The corpus compares only the
/// monitor of an `UNCHECKED` line, so this pins the whole violation (decision 12877; kills
/// `src/interp/identity.rs` `region_text`'s mutants).
#[test]
fn region_identity_names_both_regions() {
    let (code, out) = weir(
        "rc.w",
        include_str!("corpus/reject/R-identity-rc-other-region.w"),
        &["run", "--unchecked"],
    );
    assert_eq!(code, 3, "{out}");
    assert_eq!(
        out,
        "violation[region-identity]: parameter `c` of `peek`: an `Rc` cell lies in Arena region \
         1, where its type names `heap` at 11:18\ntrace: \n"
    );
}

/// R-Home's two messages of decisions 13010 and 13011 say what fixed the region and what to
/// write: the owner argument fixes the callee's region parameter, and a handler's second owner
/// field goes into a handler of its own.
#[test]
fn home_owner_brand_and_second_owner_field_say_what_to_write() {
    let (code, _, err) = run(
        "own.w",
        include_str!("corpus/reject/R-identity-owner-arg-other-pool.w"),
        &["check"],
    );
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "argument 2 is in region `q`, but argument 1 fixes region `r` of `val` to `p`"
        ),
        "{err}"
    );
    let (code, _, err) = run(
        "two.w",
        include_str!("corpus/reject/R-identity-two-owner-main-read.w"),
        &["check", "--format", "short"],
    );
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "`K` holds a second region owner in `b`: a handler's one owner field `a` owns the instance's region `_`; hold `b` in a handler of its own, installed beside this one"
        ),
        "{err}"
    );
}

/// Frozen-referent's reach past decision 6500's blind spots (decisions 6700, 6701): a word
/// store through `&mut b` read through `&b`, a vector store through an array's view read
/// through `&arr`, and a write through an `&mut` an `Rc`'s, region cell's or pool node's payload
/// holds, read through a shared borrow of the local holding the handle; and a vector store
/// through the view of a struct's array field, read as the struct whole (the view's home,
/// decision 6702). Each is accepted while hole 6581 (whose word and vector stores the loan
/// stream of round r6700 fixes) is open, so no corpus case can carry it: the unchecked run pins
/// the monitor whatever the checker says.
#[test]
fn frozen_referent_reaches_byte_and_view_stores_and_handle_held_borrows() {
    let at = |who: &str, line: &str| {
        format!(
            "violation[frozen-referent]: a shared borrow is used after `{who}`, which it \
             freezes, was written at {line}\ntrace: \n"
        )
    };
    for (name, src, want) in [
        (
            "store-le.w",
            include_str!("cli/frozen-referent/store-le.w"),
            at("b", "6:29"),
        ),
        (
            "slice-local.w",
            include_str!("cli/frozen-referent/slice-local.w"),
            at("arr", "6:5"),
        ),
        (
            "simd-local-direct.w",
            include_str!("cli/frozen-referent/simd-local-direct.w"),
            at("arr", "6:5"),
        ),
        (
            "byte-slice.w",
            include_str!("cli/frozen-referent/byte-slice.w"),
            at("b", "6:24"),
        ),
        (
            "rc-holder.w",
            include_str!("cli/frozen-referent/rc-holder.w"),
            at("n", "7:13"),
        ),
        (
            "ref-holder.w",
            include_str!("cli/frozen-referent/ref-holder.w"),
            at("n", "8:5"),
        ),
        (
            "gen-holder.w",
            include_str!("cli/frozen-referent/gen-holder.w"),
            at("n", "8:46"),
        ),
        (
            "view-home.w",
            include_str!("cli/frozen-referent/view-home.w"),
            at("s", "7:13"),
        ),
    ] {
        let (code, out) = weir(name, src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{name}: {out}");
        assert_eq!(out, want, "{name}");
    }
}

/// Frozen-referent's reach past the [GAP]s decisions 7100–7102 closed (core.md §8.23 WP7): a
/// read through a shared view of a local array (std `get`, `simd_load`, a `range` sub-view, the
/// surface `&xs[..]`) or of a `Buf`'s storage after the storage was written; a store through a
/// span or view whose holder moved, the struct then copied whole; and a `dyn` box called
/// through a shared borrow after `replace` wrote it. The unchecked run pins the monitor
/// whatever the checker says.
#[test]
fn frozen_referent_reaches_views_moved_homes_and_dyn_calls() {
    let at = |who: &str, line: &str| {
        format!(
            "violation[frozen-referent]: a shared borrow is used after {who}, which it \
             freezes, was written at {line}\ntrace: \n"
        )
    };
    // A read through a view is checked where std's `get` takes the view's pointer.
    let std_get = at("an array", "21:44");
    for (name, src, args, want) in [
        (
            "view-get.w",
            include_str!("cli/frozen-referent/view-get.w"),
            &[][..],
            std_get.clone(),
        ),
        (
            "view-simd-load.w",
            include_str!("cli/frozen-referent/view-simd-load.w"),
            &[],
            at("an array", "6:13"),
        ),
        (
            "view-range.w",
            include_str!("cli/frozen-referent/view-range.w"),
            &[],
            std_get.clone(),
        ),
        (
            "gap-view.weir",
            include_str!("cli/frozen-referent/gap-view.weir"),
            &[],
            std_get.clone(),
        ),
        (
            "buf-slice.weir",
            include_str!("cli/frozen-referent/buf-slice.weir"),
            &[],
            at("a raw slot", "21:44"),
        ),
        (
            "span-home-moved.w",
            include_str!("cli/frozen-referent/span-home-moved.w"),
            &[],
            at("`g`", "9:14"),
        ),
        (
            "view-home-moved.w",
            include_str!("cli/frozen-referent/view-home-moved.w"),
            &[],
            at("`g`", "9:14"),
        ),
        (
            "dyn-call-through-borrow.w",
            include_str!("cli/frozen-referent/dyn-call-through-borrow.w"),
            &[],
            at("`d`", "6:13"),
        ),
    ] {
        let args = [&["run", "--unchecked"][..], args].concat();
        let (code, out) = weir(name, src, &args);
        assert_eq!(code, 3, "{name}: {out}");
        assert_eq!(out, want, "{name}");
    }
}

/// Frozen-referent past a handle (decisions 7105–7107): a shared reborrow made through an `&mut`
/// that was made outside a handle and is held in a handle's storage (an `Rc` in an `Rc`'s
/// payload, a region cell in a region cell, a handler-state field in `finally` before any other
/// clause of the instance runs), read after the write through the `&mut`. Master accepted each;
/// the corpus now carries their verdicts, and this pins what the unchecked run names: the storage frozen
/// and where it was written. The shared borrows of such storage itself (an `Rc` field, a region
/// cell field, a handler-state field in a clause or `finally`) are the reject cases
/// R-loan-handle-field-borrow-* (decision 7210).
#[test]
fn frozen_referent_follows_outside_mut_past_a_handle() {
    let at = |line: &str| {
        format!(
            "violation[frozen-referent]: a shared borrow is used after `n`, which it freezes, \
             was written at {line}\ntrace: \n"
        )
    };
    for (name, src, want) in [
        (
            "rc-in-rc-reborrow-replace.w",
            include_str!("cli/frozen-referent/rc-in-rc-reborrow-replace.w"),
            at("9:13"),
        ),
        (
            "ref-in-ref-reborrow.w",
            include_str!("cli/frozen-referent/ref-in-ref-reborrow.w"),
            at("11:5"),
        ),
        (
            "finally-field-reborrow-mm.w",
            include_str!("cli/frozen-referent/finally-field-reborrow-mm.w"),
            at("2:113"),
        ),
    ] {
        let (code, out) = weir(name, src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{name}: {out}");
        assert_eq!(out, want, "{name}");
    }
}

/// An `effect-row` violation names what did the atom: a root capability as `the root`, a user
/// handler by name (decision 4959; kills `src/interp/row.rs:68:13: delete match arm
/// InstKind::Root(_) in row_inst`).
#[test]
fn effect_row_names_the_root_or_the_handler() {
    for (src, want) in [
        (
            include_str!("corpus/reject/R-alias-supply-root-row.w"),
            "violation[effect-row]: `cb` runs within `realtime`, but `panic` on the root `Panic` inside it does `heap` at ",
        ),
        (
            "effect Lg { tail op log() -> Unit; }\n\
             handler Quiet for Lg { tail log() { () } }\n\
             limit silent = names only {} ground {};\n\
             fn cb[l: Lg]() -> Unit within silent { l.log() }\n\
             fn main() -> Unit { with l = Quiet { cb[l]() } }\n",
            "violation[effect-row]: `cb` runs within `silent`, but `log` on `Quiet` inside it does `Lg.log` at ",
        ),
    ] {
        let (code, out) = weir("row.w", src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{out}");
        assert!(out.starts_with(want), "{out}");
    }
}

/// The bounds a value carries are `effect-row` extents (decisions 7110–7116): a closure handed as
/// `fn(…) within B` (a parameter, a callback handed on, a `let`, an op argument; met with each
/// envelope it was handed as), a `dyn` box's call, a canonical capability's clause and a
/// `terminal` clause's S edges. Their neighbours stay quiet: an edge through a closure's own
/// capability parameter, what a box's supplied capability or a canonical clause's owner argument
/// runs.
#[test]
fn effect_row_bounds_what_a_value_carries() {
    let fires = [
        (
            include_str!("corpus/reject/R-bound-callback-except.w"),
            "violation[effect-row]: a callback runs within `names except {Net}`, but `get` on `N` inside it does `Net.get` at 9:52",
        ),
        (
            include_str!("corpus/reject/R-bound-envelope-subtype-runs.w"),
            "violation[effect-row]: a callback runs within `names only {}`, but `write` on the root `Stdout` inside it does `Stdout.write` at 7:57",
        ),
        (
            include_str!("corpus/reject/R-bound-callback-cap-row-installed.w"),
            "violation[effect-row]: a callback runs within `names only {Log} ground {diverge}`, but `write` on the root `Stdout` inside it does `Stdout.write` at 6:62",
        ),
        (
            include_str!("corpus/reject/R-envelope-let-bound.w"),
            "violation[effect-row]: a callback runs within `names except {Net}`, but `get` on `N` inside it does `Net.get` at 9:85",
        ),
        (
            include_str!("corpus/reject/R-envelope-op-param-bound.w"),
            "violation[effect-row]: a callback runs within `ground {}`, but a call of extern `poke` inside it does `foreign` at 8:62",
        ),
        // The op's declaration alone types the envelope: the clause's parameter omits it.
        (
            include_str!("corpus/reject/R-envelope-op-param-clause-omits.w"),
            "violation[effect-row]: a callback runs within `ground {}`, but a call of extern `poke` inside it does `foreign` at 8:62",
        ),
        (
            "extern \"C\" fn poke(a: Int) -> Int { a }\n\
             fn inner(f: fn() -> Int within ground {}) -> Int { f() }\n\
             fn outer(g: fn() -> Int within names except {Net}) -> Int { inner(g) }\n\
             fn main() -> Int { outer(|| -> Int { poke(1) }) }\n\
             effect Net { tail op get() -> Int; }\n",
            "violation[effect-row]: a callback runs within `names except {Net} + ground {}`, but a call of extern `poke` inside it does `foreign` at 4:43",
        ),
        (
            include_str!("corpus/reject/R-dyn-foreign-direct.w"),
            "violation[effect-row]: a `dyn` box's body runs within `names only {} ground {diverge}`, but a call of extern `grab_c` inside it does `foreign` at 7:46",
        ),
        (
            include_str!("corpus/reject/R-canon-foreign-direct.w"),
            "violation[effect-row]: clause `less` of canonical handler `Less__K` runs within `names only {} ground {diverge}`, but a call of extern `cmp_c` inside it does `foreign` at 8:82",
        ),
        (
            include_str!("corpus/reject/R-terminal-clause-suspends.w"),
            "violation[effect-row]: `terminal` clause `fail` runs within `edges {A}`, but `park` inside it takes edge `S` at 9:82",
        ),
    ];
    for (src, want) in fires {
        let (code, out) = weir("carried.w", src, &["run", "--unchecked"]);
        assert_eq!(code, 3, "{out}");
        assert_eq!(out.lines().next(), Some(want), "{out}");
    }
    for src in [
        include_str!("corpus/accept/A-envelope-callback-own-cap-edge.w"),
        include_str!("corpus/accept/A-envelope-handed-on-within.w"),
        include_str!("corpus/accept/A-dyn-supplied-handler-extern.w"),
        include_str!("corpus/accept/A-loan-generic-hands-owner-ended.w"),
    ] {
        let (code, out) = weir("quiet.w", src, &["run", "--unchecked"]);
        assert_eq!(code, 0, "{out}");
    }
}

/// W-Name at an unbound `foreign` says what the region names and what alone addresses it, at a
/// field as in code; another unbound region keeps its site's message (decisions 5041, 5095; kills
/// `src/check/places.rs:883:26: replace match guard r == FOREIGN_REGION with true` and `with
/// false`, `883:28: replace == with !=`, in `Checker<'p>::resolve_written`).
#[test]
fn unbound_foreign_region_names_what_addresses_it() {
    let src = "struct S: forget { a: Box[foreign] Int, b: Box[q] Int }\n\
               fn f(r: Ref[foreign] Int, s: Ref[q] Int) -> Int { 0 }\n\
               fn main() -> Int { 0 }\n";
    let (code, _, err) = run("regions.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let foreign = "error[W-Name]: `foreign` is not a region in scope: it names memory no Weir region owns, which only a `Ptr[foreign] T` addresses\n";
    assert_eq!(
        err,
        format!(
            "regions.w:1:23: {foreign}\
             regions.w:1:44: error[W-Name]: `q` is not a region in scope: a struct's fields and an enum's payloads name only `home` or `heap`\n\
             regions.w:2:9: {foreign}\
             regions.w:2:30: error[W-Name]: `q` is not a region in scope\n"
        )
    );
}

/// Only R-Dyn rejects storing the borrow; the two slices have the same type.
#[test]
fn boxed_closure_cannot_store_a_slice_parameter() {
    let src = "struct K { f: Box<dyn Fn(&[Int], &mut Option<&[Int]>)> }\nfn main() -> Int with Alloc {\n    let k = K { f: |xs: &[Int], out: &mut Option<&[Int]>| { *out = Some(xs); } };\n    destroy k;\n    0\n}\n";
    let (code, _, err) = run("keep.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "keep.weir:3:20: error[R-Dyn]: the boxed closure stores a borrow where it outlives the call; a `dyn` closure stores none, its parameters' referents included: copy out what it keeps\n"
    );
}

/// W-Name at a field says what to write only where the unbound region is in the signature of a
/// closure the field holds (`closure_names`): an owned `Buf<Int>` parameter of a boxed closure
/// gets the `in heap` advice (a borrowed one is the type's binder, decision 9840), a `Box[q]`
/// holding a closure over `heap` the plain message (mutants `replace closure_names -> bool with
/// false`, `replace == with != in closure_names`).
#[test]
fn boxed_closure_field_region_says_what_to_write() {
    let src = "use std::buf::{Buf};\nstruct Cell { f: Box<dyn Fn(Buf<Int>) -> Int> }\nfn main() -> Int { 0 }\n";
    let (code, _, err) = run("cell.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "cell.weir:2:18: error[W-Name]: `_` is not a region in scope: a struct's fields and an enum's payloads name only `home` or `heap`, and so does the signature of a closure a field holds, where an owned parameter or the result with no `in` names `_` (a borrowed one, `&[T]`, takes a slice from anywhere): write `in heap` there (`f: Box<dyn Fn(Buf<T> in heap) -> Int>`)\n"
    );
    let src =
        "struct S: forget { b: Box[q] dyn fn(Ref[heap] Int) -> Int }\nfn main() -> Int { 0 }\n";
    let (code, _, err) = run("boxed.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "boxed.w:1:23: error[W-Name]: `q` is not a region in scope: a struct's fields and an enum's payloads name only `home` or `heap`\n"
    );
}

/// W-Arity at a method call `x.m(…)` counts the arguments its parentheses hold, the receiver
/// written before the method's name being none of them, for an inherent method, a trait's and a
/// provided one alike (named `Area::twice`, not `Area__twice`); a path call `Struct::func(&s)`
/// counts the receiver it writes (issue 7; `Diag::method`, `SourceMap::method_call`).
#[test]
fn method_call_arity_counts_no_receiver() {
    let src = "struct Struct {\n}\n\nimpl Struct {\n    fn func(&self, _val: Int) {\n    }\n}\n\nfn main() {\n    let struct = Struct {\n    };\n    struct.func();\n}\n";
    let (code, _, err) = run("main.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:12:5: error[W-Arity]: method `Struct::func` takes 1 argument, 0 given\n"
    );
    let src = "struct Struct {}\nimpl Struct {\n    fn func(&self, _val: Int) {}\n}\ntrait Area {\n    fn area(&self) -> Int;\n    fn twice(&self) -> Int {\n        self.area() +% self.area()\n    }\n}\nimpl Area for Struct {\n    fn area(&self) -> Int {\n        0\n    }\n}\nfn main() {\n    let s = Struct {};\n    s.func(1, 2);\n    Struct::func(&s, 1, 2);\n    Struct::func();\n    s.area(1);\n    s.twice(1);\n}\n";
    let (code, _, err) = run("calls.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "calls.weir:18:5: error[W-Arity]: method `Struct::func` takes 1 argument, 2 given\n\
         calls.weir:19:5: error[W-Arity]: `Struct::func` takes 2 arguments, 3 given\n\
         calls.weir:20:5: error[W-Arity]: `Struct::func` takes 2 arguments, 0 given\n\
         calls.weir:21:5: error[W-Arity]: method `area` takes 0 arguments, 1 given\n\
         calls.weir:22:5: error[W-Arity]: method `Area::twice` takes 0 arguments, 1 given\n"
    );
}

/// A row-generic function's copy reports a method call's W-Arity at the call site that
/// instantiates it, counting the parentheses' arguments as the stand-in check does (decision
/// 10092): the copy records the method call too (`Copier::method_calls`). Beside a path call of
/// the wrong count in the same function, whose span in the copy is the same, the copy's one
/// message counts the receiver, as the path call writes it.
#[test]
fn row_copy_method_call_arity_counts_no_receiver() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "R-row-copy-method-call-arity.weir";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "R-row-copy-method-call-arity.weir:19:10: error[W-Arity]: method `Square::area` takes 0 arguments, 1 given\n\
         R-row-copy-method-call-arity.weir:25:5: error[W-Arity]: method `Square::area` takes 0 arguments, 1 given\n\
         R-row-copy-method-call-arity.weir:25:5: note: in `total` at `I::E` = {}\n"
    );
    let src = std::fs::read_to_string(dir.join(f)).expect("read the case");
    let src = src.replace("t +% s.area(2)", "t +% s.area(2) +% Square::area(s, 1)");
    let (code, _, err) = run("mixed.weir", &src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "mixed.weir:19:10: error[W-Arity]: method `Square::area` takes 0 arguments, 1 given\n\
         mixed.weir:19:23: error[W-Arity]: `Square::area` takes 1 argument, 2 given\n\
         mixed.weir:25:5: error[W-Arity]: `Square::area` takes 1 argument, 2 given\n\
         mixed.weir:25:5: note: in `total` at `I::E` = {}\n"
    );
}

/// A byte view's excepted method says why it is none: `b.range(1, 2)` gets the byte row's
/// refusal at the call, naming the view and the function `std::bytes::range`; `b.index(0)`,
/// which the slice row excepts with nothing to say, is an unknown method of `[u8]` at its name
/// (R-surface-byte-view-range-method; `Route::refusal`).
#[test]
fn byte_view_range_method_says_the_view_and_the_function() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "R-surface-byte-view-range-method.weir";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "R-surface-byte-view-range-method.weir:5:5: error[S-Name]: `range` is no method of a byte view: `&b[lo..hi]` is the view, and the function `std::bytes::range(b, lo, hi)` answers `None` where it does not fit (Rust's `b.get(lo..hi)`)\n\
         R-surface-byte-view-range-method.weir:9:7: error[S-Name]: unknown method `index` on `[u8]`\n"
    );
}

/// `&y[0]` of a base nothing has typed yet is one S-Type at the index asking for the indexed
/// value's type, not an inference failure at the closure parameter
/// (S-type-index-borrow-unknown-base; `lower_index_borrow`).
#[test]
fn index_borrow_of_an_untyped_base_asks_for_its_type() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "S-type-index-borrow-unknown-base.weir";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "S-type-index-borrow-unknown-base.weir:4:17: error[S-Type]: the type of the indexed value must be known here: annotate it\n"
    );
}

/// `Simd::store` through a shared borrow of an array is one W-Type naming the `&[u16; 16]` the
/// program wrote: only a borrowed slice view is passed as the view the store takes, so no
/// `&mut` is made of the shared borrow (R-surface-simd-store-shared-array).
#[test]
fn simd_store_through_a_shared_array_names_the_written_borrow() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "R-surface-simd-store-shared-array.weir";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "R-surface-simd-store-shared-array.weir:6:17: error[W-Type]: `simd_store` takes an `&mut Slice` view, found `&[u16; 16]`\n"
    );
}

/// An unknown type that is Rust's spelling or a case slip names the type meant: `bool` and
/// `str` by case against the built-in keywords, `Vec` and `string` by name, a declared struct
/// by case (R-surface-rust-type-spellings; `Checker::unknown_type`).
#[test]
fn unknown_rust_type_names_the_type_meant() {
    let src = "struct Point { x: Int }\n\
               fn a(x: bool) -> Int { 0 }\n\
               fn b(x: str) -> Int { 0 }\n\
               fn c(x: Vec<Int>) -> Int { 0 }\n\
               fn d(x: string) -> Int { 0 }\n\
               fn e(x: point) -> Int { 0 }\n\
               fn main() -> Int { 0 }\n";
    let (code, _, err) = run("rust.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        errors_only(&err),
        "rust.weir:2:9: error[W-Name]: unknown type `bool`; did you mean `Bool`?\n\
         rust.weir:3:9: error[W-Name]: unknown type `str`; did you mean `Str`?\n\
         rust.weir:4:9: error[W-Name]: unknown type `Vec`; did you mean `Buf`? Weir's growable array is `std::buf::Buf` (`use std::buf::{Buf};`)\n\
         rust.weir:5:9: error[W-Name]: unknown type `string`; did you mean `String`?\n\
         rust.weir:6:9: error[W-Name]: unknown type `point`; did you mean `Point`?\n"
    );
}

/// R-Loan from a type parameter's stand-in says what it refused, then that `T` is not `owned`,
/// and prints the help at the parameter (R-surface-generic-stored-borrow; mutants `replace
/// Checker::param_stand_in with None`, `replace Diag::owned_bound with None`, which
/// tests/fixes.rs alone saw while it was outside the mutation pass's binaries).
#[test]
fn stand_in_loan_names_owned_and_its_help() {
    let src = "use std::buf::{Buf};\n\
               struct Tree<T> { label: T, kids: Buf<Tree<T>> }\n\
               impl<T> Tree<T> {\n    \
                   fn reroot(&mut self, c: Tree<T>) with Alloc {\n        \
                       let old = replace(self, c);\n        \
                       self.kids.push(old);\n    \
                   }\n\
               }\n\
               fn main() -> Int { 0 }\n";
    let (code, _, err) = run("tree.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let cause = "; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`: declare `T: owned` (no borrow inside it, as Rust's `T: 'static`)";
    let named = err
        .lines()
        .filter(|l| l.contains("error[R-Loan]: ") && !l.contains("error[R-Loan]: a value"))
        .filter(|l| l.ends_with(cause))
        .count();
    let help = "tree.weir:3:7: help: declare `T: owned`: no value of `T` holds a borrow";
    let helps = err.lines().filter(|l| *l == help).count();
    assert_eq!((named, helps), (1, 1), "{err}");
}

/// On a parameter with a bound already written (`T: copy`), the R-Loan help names the whole
/// bound the author writes, `T: copy + owned`, not the added text (`T + owned`).
#[test]
fn stand_in_loan_help_names_the_whole_bound() {
    let src = "use std::buf::{Buf};\n\
               struct Tree<T: copy> { label: T, kids: Buf<Tree<T>> }\n\
               impl<T: copy> Tree<T> {\n    \
                   fn reroot(&mut self, c: Tree<T>) with Alloc {\n        \
                       let old = replace(self, c);\n        \
                       self.kids.push(old);\n    \
                   }\n\
               }\n\
               fn main() -> Int { 0 }\n";
    let (code, _, err) = run("tree.weir", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("help: declare `T: copy + owned`: no value of `T` holds a borrow"),
        "{err}"
    );
}

/// Every rule a type parameter's missing `owned` causes says so in one wording after what it
/// refused, with the help at the parameter (the R-owned-cause-* cases: R-Loan, R-Store at a
/// block end and at the exit, R-Escape), and an R-Store the bound would not
/// remove (a borrow stored in a concrete `&Int` field) names no `owned` at all.
#[test]
fn owned_cause_cases_name_the_bound() {
    let read = |n: &str| {
        std::fs::read_to_string(format!("{ROOT}/tests/surface/reject/{n}.weir")).expect("case")
    };
    let cause = "; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`: declare `T: owned` (no borrow inside it, as Rust's `T: 'static`)";
    let cases = [
        (
            "R-owned-cause-list-push",
            vec![
                "main.weir:15:17: error[R-Loan]: this expression hands on argument 1, which may write `*self`, together with argument 2, which reaches it too",
                "main.weir:12:22: help: declare `T: drops {Alloc} + owned`: no value of `T` holds a borrow",
            ],
            1,
        ),
        (
            "R-owned-cause-store-exit",
            vec![
                "main.weir:10:17: error[R-Store]: `Cell::fill` may store a borrow of `x` through parameter `self`, into storage that outlives the call",
            ],
            1,
        ),
        (
            "R-owned-cause-store-block",
            vec![
                "main.weir:11:21: error[R-Store]: what parameter `self` points to holds a borrow of `x`, which ends with this block",
            ],
            1,
        ),
        (
            "R-owned-cause-escape-value",
            vec![
                "main.weir:6:9: error[R-Escape]: the value of this block borrows `x`, which ends with it",
            ],
            1,
        ),
        (
            "R-owned-cause-escape-lock-bound",
            vec![
                "main.weir:10:7: note: 2 of the errors reported have this cause: `owned` on `T`, declared here, removes each",
                "main.weir:10:12: help: declare `T: Lk + owned`: no value of `T` holds a borrow",
            ],
            2,
        ),
        (
            "R-owned-cause-lock-relay-loan",
            vec![
                "main.weir:14:15: error[R-Loan]: `t` holds the shared loan `&z`, ended by the write to `z.k`",
                "main.weir:8:12: help: declare `T: Lk + owned`: no value of `T` holds a borrow",
            ],
            1,
        ),
        (
            "R-owned-cause-lock-self-payload",
            vec![
                "main.weir:9:7: note: 3 of the errors reported have this cause: `owned` on `T`, declared here, removes each",
                "main.weir:9:12: help: declare `T: Ls + owned`: no value of `T` holds a borrow",
            ],
            3,
        ),
    ];
    for (case, wants, n) in cases {
        let (code, out, err) = run("main.weir", &read(case), &["check", "--format", "short"]);
        let out = out + &err;
        assert_eq!(code, 1, "{case}: {out}");
        for want in wants {
            assert!(out.contains(want), "{case}: {want}\n{out}");
        }
        let named = out
            .lines()
            .filter(|l| l.contains(": error[") && l.ends_with(cause));
        assert_eq!(named.count(), n, "{case}: {out}");
    }
    let (code, out, err) = run(
        "main.weir",
        &read("R-owned-cause-store-concrete"),
        &["check", "--format", "short"],
    );
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains("main.weir:11:9: error[R-Store]: `Cell::point` may store a borrow of `x` through parameter `self`, into storage that outlives the call\n"),
        "{out}"
    );
    assert!(!out.contains("owned"), "{out}");
}

/// A report names `owned` only where the bound removes it: an ended loan's report merged over
/// a `T` holder and a `&Int` one names none, nor does a borrow into an enum payload taken
/// directly (the payload's variant whatever `T` holds), nor a borrow a `T` holds through the
/// `Mutex` its bound's trait op hands out (R-store-lock-trait-relay-by-value), and the note
/// counting what one edit removes counts by the declaration edited, not by method or
/// parameter name (the R-owned-cause-merged-loan*, -payload-* and -count-items cases).
#[test]
fn owned_cause_only_where_the_bound_removes() {
    let check = |n: &str| {
        let src =
            std::fs::read_to_string(format!("{ROOT}/tests/surface/reject/{n}.weir")).expect("case");
        let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{n}: {out}{err}");
        out + &err
    };
    let ended = ": error[R-Loan]: `t` holds the shared loan `&a`, ended by the write to `a`: while a borrow is live, nothing else borrows its place `&mut` or writes it\n";
    for (case, at) in [
        ("R-owned-cause-merged-loan", "main.weir:18:43"),
        ("R-owned-cause-merged-loan-later", "main.weir:14:38"),
        ("R-owned-cause-merged-loan-read", "main.weir:18:38"),
    ] {
        let out = check(case);
        assert!(out.contains(&format!("{at}{ended}")), "{case}: {out}");
        assert!(out.contains("error[R-Store]: `Cell::fill` may store a borrow of `a` through parameter `self`, into storage that outlives the call; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`"), "{case}: {out}");
    }
    // `t: T` holds `y` through the `Mutex` `T`'s bound hands out, which `owned` leaves holding
    // borrows (R-HandOut clause 7): its R-Escape reports name no cause (decision 15525), for a
    // parameter and for a local.
    // The store into that `Mutex` names none either: with `owned` an R-Escape of `y` in `t`
    // stands at its span (decision 15527's review).
    for (case, at) in [
        ("R-store-lock-trait-relay-by-value", "11:59"),
        ("R-owned-cause-lock-relay-local", "15:9"),
    ] {
        let out = check(case);
        assert!(
            out.contains(&format!("main.weir:{at}: error[R-Escape]: `t` holds a borrow of `y`, which ends with this block\n")),
            "{case}: {out}"
        );
        assert!(!out.contains("owned"), "{case}: {out}");
    }
    // The hand-out's pairs are the path's: a reassignment drops them, a branch that returns
    // keeps them to itself, and an argument typed `T` hands what `owned` closes (L64 items 9,
    // 10): each report but the returning branch's names the cause. Where what `owned` does not
    // close reaches a local (a concrete `&P` payload handed `&y` or `&z`), no report of that
    // call names it, the store's included (L64 item 8 as reviewed).
    let cause =
        "; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`";
    let none: &[&str] = &[];
    for (case, named, unnamed) in [
        (
            "R-owned-cause-lock-relay-reassigned",
            &["17:9", "19:15", "21:1"][..],
            none,
        ),
        (
            "R-owned-cause-lock-relay-branch",
            &["22:9", "24:15", "26:1"],
            &["19:13"],
        ),
        (
            "R-owned-cause-lock-payload-mixed",
            &["12:18: error[R-Store]", "12:18: error[R-Escape]", "14:5"],
            none,
        ),
        (
            "R-owned-cause-lock-relay-concrete",
            &["12:5"],
            &["11:5: error[R-Store]"],
        ),
        (
            "R-owned-cause-lock-payload-mixed-local",
            none,
            &["13:18: error[R-Store]", "13:18: error[R-Escape]"],
        ),
    ] {
        let out = check(case);
        for at in named {
            let line = (out.lines()).find(|l| l.starts_with(&format!("main.weir:{at}")));
            assert!(
                line.is_some_and(|l| l.contains(cause)),
                "{case} {at}: {out}"
            );
        }
        for at in unnamed {
            let line = (out.lines()).find(|l| l.starts_with(&format!("main.weir:{at}")));
            assert!(
                line.is_some_and(|l| !l.contains(cause)),
                "{case} {at}: {out}"
            );
        }
    }
    // Ended by a write, the loan the hand-out gave `t` is its dead generation: still no cause.
    let out = check("R-owned-cause-lock-relay-ended");
    assert!(
        out.contains("main.weir:14:15: error[R-Loan]: `t` holds the shared loan `&y`, ended by the write to `y.k`: while a borrow is live, nothing else borrows its place `&mut` or writes it\n"),
        "{out}"
    );
    assert!(!out.contains("owned"), "{out}");
    for case in [
        "R-owned-cause-payload-int",
        "R-owned-cause-payload-out",
        "R-owned-cause-payload-slot",
    ] {
        let out = check(case);
        assert!(
            out.contains("error[R-Escape]: `out` depends on the shape of"),
            "{case}: {out}"
        );
        assert!(!out.contains("owned"), "{case}: {out}");
    }
    // Per loss: `n` and `out` lost the payload's variant to `T`'s write, `o2` to one that
    // retires it whatever `T` is; a referent holding it only inside a `T` names `T`.
    let escape = "depends on the shape of `*e` it was borrowed from (its variant or its elements), which a write may have changed";
    let cause = "; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`: declare `T: owned` (no borrow inside it, as Rust's `T: 'static`)";
    let out = check("R-owned-cause-payload-after-T-write");
    for at in [
        "12:10: error[R-Escape]: `out`",
        "13:20: error[R-Escape]: `n`",
    ] {
        assert!(
            out.contains(&format!("main.weir:{at} {escape}{cause}\n")),
            "{at}: {out}"
        );
    }
    let o2 = format!("main.weir:13:10: error[R-Escape]: `o2` {escape}\n");
    assert!(out.contains(&o2), "{out}");
    let out = check("R-owned-cause-payload-T-holder");
    let held = format!("main.weir:11:10: error[R-Escape]: `out` {escape}{cause}\n");
    assert!(out.contains(&held), "{out}");
    // One handing report for two pairs, each another parameter's: it names neither.
    let out = check("R-owned-cause-handing-two-params");
    assert!(out.contains("main.weir:20:38: error[R-Loan]: `three(t, r, u)` hands on argument 1, which may write `a`, `&a`, together with argument 2, which reaches them too: the code receiving them takes them for distinct storage\n"), "{out}");
    assert!(!out.contains("help: declare `"), "{out}");
    let out = check("R-owned-cause-count-items");
    let notes: Vec<&str> = out.lines().filter(|l| l.contains(": note: ")).collect();
    let note = "main.weir:20:6: note: 2 of the errors reported have this cause: `owned` on `T`, declared here, removes each";
    assert_eq!(notes, [note, note], "{out}");
    assert!(
        out.contains("main.weir:13:7: help: declare `T: owned`"),
        "{out}"
    );
}

/// A loop head keeps no hand-out pair of the body's first local: `t`, bound by a call with no
/// argument under `if c` and handed `r`, is gone at the head, so the other branch's R-Loan
/// still names `owned` on `T`. A pair kept for it (`head_join`'s `h < n0` as `<=`) withheld
/// the help: the exclusion the round r15526 triage proposed for that mutant was refuted.
#[test]
fn owned_cause_survives_a_loop_whose_first_local_is_a_holder() {
    let src = "struct P { k: Int }\n\
        trait Lk { fn lm(&self) -> &Mutex<Option<&P>>; }\n\
        fn put(m: &Mutex<Option<&P>>, v: &P) with Lock { m.with_lock(|o| { *o = Some(v); }) }\n\
        fn gq<U: Lk>(u: &U, v: &P) with Lock { put(u.lm(), v); }\n\
        fn eat2<U>(_u: U, _k: Int) { () }\n\
        fn wr(p: &mut P) -> Int { p.k = 9; 0 }\n\
        fn gb<T: Lk>(mk: fn(&P) -> T, mk2: fn() -> T, c: Bool, n: Int) -> Int with Lock {\n\
        \x20   let i = 0;\n\
        \x20   let y = P { k: 5 };\n\
        \x20   let r = &y;\n\
        \x20   while i < n {\n\
        \x20       if c {\n\
        \x20           let t = mk2();\n\
        \x20           gq(&t, r);\n\
        \x20       } else {\n\
        \x20           eat2(mk(r), wr(&mut y));\n\
        \x20           r = &y;\n\
        \x20       }\n\
        \x20       i = i +% 1;\n\
        \x20   }\n\
        \x20   0\n\
        }\n\
        fn main() -> Int { 0 }\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        err.contains("main.weir:16:13: error[R-Loan]") && err.contains("declare `T: owned`"),
        "{err}"
    );
    assert!(
        err.contains("main.weir:7:12: help: declare `T: Lk + owned`"),
        "{err}"
    );
}

/// `for _ in a` over a `copy` array reads no element: the loop of three passes runs in 35
/// units of fuel and not in 34. Bound to a name and discarded, each pass read its element
/// and the run needed 41: the exclusion the round r15526 triage proposed for the `"_"` arm of
/// `lower_for_each` was refuted.
#[test]
fn a_discarding_by_value_loop_reads_no_element() {
    let src = "fn main() -> Int {\n    let a = [1, 2, 3];\n    let t = 0;\n    for _ in a { t = t +% 1 }\n    t\n}\n";
    let (code, out, err) = run("main.weir", src, &["run", "--max-fuel", "35"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("outcome: value 3"), "{out}");
    let (code, out, err) = run("main.weir", src, &["run", "--max-fuel", "34"]);
    assert_eq!(code, 4, "{out}{err}");
    assert!(out.contains("fuel limit exhausted"), "{out}{err}");
}

/// The hand-out's pairs (`Flow::elided_gains`) follow the path: a loop's head keeps those of
/// its back edge for the code after the loop (`t` handed `&y` in a loop names no cause), only
/// of the locals outside the loop (a `continue` past a hand-out of `&w`, `w` the body's own,
/// leaves the next pass's `st(&mut t, &w)` named), and a payload `with_lock` lent its body
/// is the lender's storage after it (no cause of `t` holding `m`). Survivors of the round
/// r15526 mutation pass: `head_join`'s filter and `Flow::rename_into`'s `keep` test.
#[test]
fn owned_cause_hand_out_pairs_follow_loops_and_lent_payloads() {
    let head = "struct P { k: Int }\n\
        trait Lk { fn lm(&self) -> &Mutex<Option<&P>>; }\n\
        fn put(m: &Mutex<Option<&P>>, v: &P) with Lock { m.with_lock(|o| { *o = Some(v); }) }\n\
        fn gq<U: Lk>(u: &U, v: &P) with Lock { put(u.lm(), v); }\n";
    let check = |body: &str| {
        let (code, out, err) = run(
            "main.weir",
            &format!("{head}{body}fn main() -> Int {{ 0 }}\n"),
            &["check", "--format", "short"],
        );
        assert_eq!(code, 1, "{out}{err}");
        err
    };
    let in_loop = check(
        "fn ga<T: Lk>(mk: fn(&P) -> T, n: Int) -> Int with Lock {\n\
        \x20   let z = P { k: 1 };\n\
        \x20   let t = mk(&z);\n\
        \x20   let i = 0;\n\
        \x20   {\n\
        \x20       let y = P { k: 5 };\n\
        \x20       while i < n { gq(&t, &y); i = i +% 1; }\n\
        \x20   }\n\
        \x20   let _u = &t;\n\
        \x20   0\n\
        }\n",
    );
    for at in ["12:5", "13:15", "15:1"] {
        assert!(
            in_loop.contains(&format!("main.weir:{at}: error[R-Escape]")),
            "{at}: {in_loop}"
        );
    }
    assert!(!in_loop.contains("owned"), "{in_loop}");
    let cause =
        "; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`";
    let continued = check(
        "fn st<U>(_u: &mut U, _v: &P) { () }\n\
        fn gb<T: Lk>(t: T, n: Int) -> T with Lock {\n\
        \x20   let i = 0;\n\
        \x20   while i < n {\n\
        \x20       let w = P { k: 5 };\n\
        \x20       i = i +% 1;\n\
        \x20       if i == 2 { gq(&t, &w); continue; }\n\
        \x20       st(&mut t, &w);\n\
        \x20   }\n\
        \x20   t\n\
        }\n",
    );
    let line = |out: &str, at: &str| {
        let at = format!("main.weir:{at}: error[R-Escape]");
        (out.lines())
            .find(|l| l.starts_with(&at))
            .map(str::to_string)
    };
    assert!(
        line(&continued, "11:21").is_some_and(|l| !l.contains(cause)),
        "{continued}"
    );
    assert!(
        line(&continued, "12:9").is_some_and(|l| l.contains(cause)),
        "{continued}"
    );
    let lent = check(
        "fn gc<T: Lk>(t: T) -> T with Lock {\n\
        \x20   {\n\
        \x20       let m: Mutex<P> = mutex(P { k: 1 });\n\
        \x20       m.with_lock(|o| { gq(&t, &*o); });\n\
        \x20   }\n\
        \x20   t\n\
        }\n",
    );
    assert!(
        line(&lent, "8:27")
            .is_some_and(|l| l.contains("`t` holds a borrow of `*o`, which ends with the lock")),
        "{lent}"
    );
    assert!(!lent.contains("owned"), "{lent}");
    // A `Self` payload is closed by `owned` on `T`: what `&t2` hands it (`t2: T` holding `z`)
    // is no unclosed borrow, so every report names the cause (`write_back_owned`'s `open`).
    let (code, _, selfish) = run(
        "main.weir",
        "struct P { k: Int }\n\
         trait Ls { fn ls(&self) -> &Mutex<Option<Self>>; }\n\
         fn gs<U: Ls>(u: &U, v: U) -> U with Lock { u.ls().with_lock(|_o| 0); v }\n\
         fn g3<U: Ls>(u: &U, v: U, _w: &U) -> U with Lock { u.ls().with_lock(|_o| 0); v }\n\
         fn gc<T: Ls>(t: T, mk: fn(&P) -> T) -> T with Lock {\n\
         \x20   let y = P { k: 2 };\n\
         \x20   {\n\
         \x20       let z = P { k: 1 };\n\
         \x20       let t2 = mk(&z);\n\
         \x20       let _w = g3(&t, mk(&y), &t2);\n\
         \x20   }\n\
         \x20   t\n\
         }\n\
         fn main() -> Int { 0 }\n",
        &["check", "--format", "short"],
    );
    assert_eq!(code, 1, "{selfish}");
    assert!(
        line(&selfish, "10:18")
            .is_some_and(|l| l.contains("`t` holds a borrow of `z`") && l.contains(cause)),
        "{selfish}"
    );
}

/// `swap` of two `&mut` element borrows of one buffer notes, on each R-Loan it causes, that
/// `v.swap(i, j)` exchanges them in place (round r15526's survivor: the note's rule test).
#[test]
fn swap_of_two_element_borrows_notes_the_slice_swap() {
    let src = include_str!("surface/reject/R-swap-two-elements-unproved.weir");
    let (code, _, err) = run("swap.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let note = "swap.weir:7:5: note: `swap` exchanges two distinct places; two elements of one \
                buffer, slice or array are exchanged in place by `v.swap(i, j)` (`std::slice`), \
                which borrows it once";
    let loans = err.matches("error[R-Loan]").count();
    assert_eq!(loans, 2, "{err}");
    assert_eq!(err.matches(note).count(), loans, "{err}");
}

/// R-Canonical at the shorthand guard of a box names the guard to write, which frees the box; a
/// box of a type that designates no consumer has none to name.
#[test]
fn canonical_guard_of_a_box_names_the_guard_to_write() {
    let case = std::fs::read_to_string(format!("{ROOT}/tests/corpus/reject/R-onabort-boxed.w"))
        .expect("case");
    let (_, _, err) = run("main.w", &case, &["check", "--format", "short"]);
    let want = "error[R-Canonical]: `Box[heap] Tx` is a box, and `rollback` consumes what it holds: move it out, which frees the box, `on_abort { let v = unbox[c](b); rollback(v) }`\n";
    assert!(err.contains(want), "{err}");
    let none = case.replace("#[on_abort = rollback]\n", "");
    let (_, _, err) = run("main.w", &none, &["check", "--format", "short"]);
    let want = "error[R-Canonical]: `Box[heap] Tx` designates no canonical abort consumer\n";
    assert!(err.contains(want), "{err}");
}

/// The cause found along what a report's value or holder reaches (`Checker::owned_path`): an
/// `&mut self` holding a loan its referent was given by a store (`self.head = next`), also
/// where `T: copy` (which admits `&U`), a Core W `&mut I` holding the state a lending handler
/// wrote through it, and the Core W edit after a written bound (`T: forget owned`, not
/// `+ owned`).
#[test]
fn owned_cause_found_along_what_is_reached() {
    let pop = "struct Node<T> {\n    val: T,\n    next: Option<Box<Node<T>>>,\n}\n\n\
               struct List<T> {\n    head: Option<Box<Node<T>>>,\n    len: usize,\n}\n\n\
               impl<T> List<T> {\n    \
                   fn pop(&mut self) -> Option<T> with Free {\n        \
                       let Some(node) = replace(&mut self.head, None) else { return None };\n        \
                       let Node { val, next } = Box::into_inner(node);\n        \
                       self.head = next;\n        \
                       self.len -%= 1;\n        \
                       Some(val)\n    \
                   }\n\
               }\n\n\
               fn main() -> Int {\n    0\n}\n";
    let copied = pop.replace("impl<T>", "impl<T: copy>");
    let read = |n: &str| {
        std::fs::read_to_string(format!("{ROOT}/tests/corpus/reject/{n}.w")).expect("case")
    };
    let cases = [
        (
            "main.weir",
            pop.to_string(),
            "main.weir:15:9: error[R-Loan]: `self.head = next` hands on argument 1, which may write `*self`, together with argument 2, which reaches it too: the code receiving them takes them for distinct storage; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`: declare `T: owned` (no borrow inside it, as Rust's `T: 'static`)\n",
        ),
        (
            "main.weir",
            copied,
            "main.weir:15:9: error[R-Loan]: `self.head = next` hands on argument 1, which may write `*self`, together with argument 2, which reaches it too: the code receiving them takes them for distinct storage; a value of type parameter `T` counts as holding a borrow unless its bound says `owned` (`copy` admits `&U`): declare `T: owned` (no borrow inside it, as Rust's `T: 'static`)\n",
        ),
        (
            "main.w",
            read("R-trait-pull-loop-unbounded"),
            "main.w:14:27: error[R-Loan]: `x` borrows the state of `it`, which this use may enter a clause of while the borrow is held; a value of type parameter `I` counts as holding a borrow unless its bound says `owned`: declare `I: owned` (no borrow inside it, as Rust's `T: 'static`)\nmain.w:12:9: help: declare `I: owned`: no value of `I` holds a borrow\n",
        ),
        (
            "main.w",
            read("R-mut-gate-canon-nested-stateful"),
            "main.w:10:25: help: declare `T: forget owned`: no value of `T` holds a borrow\n",
        ),
    ];
    for (file, src, want) in cases {
        let (code, out, err) = run(file, &src, &["check", "--format", "short"]);
        let out = out + &err;
        assert_eq!(code, 1, "{out}");
        assert!(out.contains(want), "{want}\n{out}");
    }
}

/// R-Canon for a missing `Debug` of the program's own type names the impl to write (decision
/// 12470): the outside user's `walk(b).expect("a program")` over an error with only `Display`
/// (aoc2026 day02.weir), the generic form, the hand-written form where a field is not `Debug`,
/// and `Display`, which has no derive. A std type gets no help.
#[test]
fn missing_debug_impl_names_the_derive() {
    let src = "use std::debug::{Debug, DeriveDebug};\n\
               use std::string::{Display, Fmt, put_str};\n\
               struct NotAColour: copy { at: usize, byte: u8 }\n\
               impl Display for NotAColour {\n    \
                   fn fmt(&self) with Fmt { put_str(\"not a colour\") }\n\
               }\n\
               struct Walk { len: u64 }\n\
               impl Debug for Walk = DeriveDebug;\n\
               fn walk(b: &[u8]) -> Result<Walk, NotAColour> {\n    \
                   if b.len() == 0 { Err(NotAColour { at: 0, byte: 0 }) } else { Ok(Walk { len: 1 }) }\n\
               }\n\
               enum Wrap<T> { One(T) }\n\
               struct NoShow { x: Int }\n\
               struct Holder { n: NoShow }\n\
               struct Point { x: Int }\n\
               fn program(b: &[u8]) -> Walk with Panic {\n    \
                   walk(b).expect(\"a program\")\n\
               }\n\
               fn main() -> Int with Panic, Stdout {\n    \
                   let a: Result<Int, Wrap<Int>> = Ok(1);\n    \
                   let h: Result<Int, Holder> = Ok(2);\n    \
                   let k: Result<Int, std::json::DataError> = Ok(3);\n    \
                   std::string::println(&Point { x: 1 });\n    \
                   let w = program(b\"r\");\n    \
                   a.unwrap() + h.unwrap() + k.unwrap() + w.len.sat::<Int>()\n\
               }\n";
    let (code, _, err) = run("day02.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    // Five R-Canon, the fifth on `std::json::DataError` with no help.
    let canon = err
        .lines()
        .filter(|l| l.contains(": error[R-Canon]: "))
        .count();
    assert_eq!(canon, 5, "{err}");
    let helps: Vec<&str> = err.lines().filter(|l| l.contains(": help: ")).collect();
    assert_eq!(
        helps,
        [
            "day02.weir:17:5: help: write `impl Debug for NotAColour = DeriveDebug;` beside `NotAColour`'s declaration, with `use std::debug::{Debug, DeriveDebug};`",
            "day02.weir:23:5: help: `Display` has no derive: write `impl Display for Point { fn fmt(&self) with Fmt { … } }` beside `Point`'s declaration, with `use std::string::{Display, Fmt};`",
            "day02.weir:25:5: help: write `impl<T: Debug> Debug for Wrap<T> = DeriveDebug;` beside `Wrap`'s declaration, with `use std::debug::{Debug, DeriveDebug};`",
            "day02.weir:25:18: help: `DeriveDebug` does not apply to `Holder`: field `n: NoShow` of `Holder` has no canonical `Debug`; write `impl Debug for Holder { fn debug(&self) with Fmt { … } }` by hand, with `use std::debug::{Debug};` and `use std::string::{Fmt};`",
        ],
        "{err}"
    );
}

/// S-Cap at `next` on a slice says to loop over it or call `iter()`, and prints the unfixed item
/// type as `_`; at a `for` over a struct value no `Iterator` serves, the plain message (mutants
/// of `resolve_cap_param`'s match guard);
/// over a borrow of a struct with neither an indexed form nor an `iter(&self)`, `S-Type` naming
/// both (S-surface-for-ref-no-iter).
#[test]
fn slice_as_an_iterator_says_to_make_one() {
    let src = "fn first(s: &[Int]) { let _ = s.next(); }\n\
               fn main() { first(&[1]) }\n";
    let (code, _, err) = run("slice.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "slice.weir:1:31: error[S-Cap]: no `std::iter::Iterator<&[Int], _>` capability in scope: a slice is no iterator; loop over it, `for x in s`, or make an iterator of it, `s.iter()`: `next` here is trait `Iterator`'s method, which `&[Int]` does not implement\n"
    );
    let src = "struct S { a: Int }\n\
               fn main() -> Int {\n    \
                   let s = S { a: 1 };\n    \
                   let t = 0;\n    \
                   for x in s { t +%= 1 }\n    \
                   t\n\
               }\n";
    let (code, _, err) = run("struct.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "struct.weir:5:5: error[S-Cap]: no `std::iter::Iterator<S, _>` capability in scope\n"
    );
    let (code, _, err) = run(
        "struct.weir",
        &src.replace("in s", "in &s"),
        &["check", "--format", "short"],
    );
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "struct.weir:5:14: error[S-Type]: `for … in &e` iterates a type with an inherent `iter(&self)` method or an indexed form (inherent `len()` and `get(i: usize)`), and `S` has neither: give it an `iter(&self)` returning an iterator, or loop over an iterator written out\n"
    );
}

/// A canonical declaration of a handler that is not region-bound keeps the regions it writes:
/// R-DropRow names the `heap` the box frees in, not the `_` a region-bound handler's
/// declaration reads it as (R-Canon clause 8; decision 5412: binding them anyway changes only
/// this text, since such a handler's pools hold no capability serving a region).
#[test]
fn unbound_canon_declaration_names_its_written_region() {
    let src = "effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }\n\
               handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }\n\
               struct V: forget { x: Int }\n\
               struct P<U>: destruct { u: U }\n\
               canon Consume<P<Box[heap] V>> = DropIt<P<Box[heap] V>>;\n\
               fn main() -> Int { 0 }\n";
    let (code, _, err) = run("unbound.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "unbound.w:5:33: error[R-DropRow]: destroying `P<Box[heap] V>` frees storage in region `heap`, which the row of `Consume` (what an installation supplies canonical handler `DropIt`, serving its region `_`) does not supply\n"
    );
}

/// `[v] {}` over a type one of whose variants has a payload field names that variant and the
/// form that builds it; over a `reflect` parameter it says no bound promises it (W-FieldLoop
/// clause 5, decision 12551).
#[test]
fn fieldless_variant_literal_names_the_variant_with_a_field() {
    let enum_src = "enum Shape: forget copy { Dot, Seg(Int) }\n\
                    fn main() -> Int { comptime for v in variants<Shape>() { let s = [v] {}; () }; 0 }\n";
    let (code, _, err) = run("payload.w", enum_src, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "payload.w:2:66: error[W-FieldLoop]: `[v] {}` builds a variant with no payload field, but variant `Seg` of `Shape` has a payload field: build it with `[v] { [f]: e }`\n"
        )
    );
    let param_src = "fn first<T: reflect>() -> Option<T> {\n    \
                     comptime for v in variants<T>() { return Some<T>([v] {}) };\n    None<T>()\n}\n\
                     fn main() -> Int { 0 }\n";
    let (code, _, err) = run("param.w", param_src, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "param.w:2:54: error[W-FieldLoop]: `[v] {}` builds a variant with no payload field, but `T` is a type parameter, and no bound promises its variants have no payload field: build it with `[v] { [f]: e }`\n"
        )
    );
}

/// A diagnostic in a copy of an item generic in an associated row renders at the site that
/// instantiates it, with a note naming the item and its rows (decisions 5021, 5095; kills
/// `src/surface/mod.rs:389:9: replace Names::set_copy_notes with ()`).
#[test]
fn associated_row_copy_diagnostic_names_its_rows() {
    let src = "trait Step {\n    row E;\n    fn step(&mut self) -> Int terminates with Self::E;\n}\n\n\
               struct Count {\n    n: Int,\n}\n\n\
               impl Step for Count {\n    fn step(&mut self) -> Int with Alloc {\n        \
               let b: Box<Int> = Box::new(self.n);\n        *b\n    }\n}\n\n\
               limit pure = names only {} ground {};\n\n\
               fn first<S: Step>(s: &mut S) -> Int within pure with S::E {\n    s.step()\n}\n\n\
               fn main() -> Int with Alloc {\n    let c = Count { n: 1 };\n    first(&mut c)\n}\n";
    let (code, _, err) = run("copy.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("copy.weir:25:5: note: in `first` at `S::E` = {Alloc}\n"),
        "{err}"
    );
}

/// A loop that forks forks a strand per iteration, and each fork pays a fuel per strand so far,
/// the entries of the vector clock it copies, so the run ends at the fuel limit; unpaid, the
/// clocks grew with the square of the iterations until the machine's memory ran out (found by
/// the mutation fuzzer, with a nursery's children; a `par`'s branches fork the same way).
#[test]
fn fork_loop_ends_at_fuel() {
    let src = "effect E { tail op go() -> Unit; }\n\
               handler H[th: Threads] for E shared cross { tail go() { loop { par[th] i in 0..2 { () }; } } }\n\
               fn main[th: Threads]() -> Int { with h = H[th] { h.go() }; 0 }\n";
    let (code, out) = weir("spawn-loop.w", src, &["run", "--max-fuel", "1000000"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "outcome: inconclusive (fuel limit exhausted: per-run limit 1000000; raise it with `--max-fuel <n>`, or run it compiled, with no fuel: `weir build -O`)\n\
         trace: \n"
    );
}

/// `weir run`'s default fuel (`Limits::RUN_FUEL`, a hundred million) runs a 200 000-iteration
/// loop to its end, which the million `weir explore` gives a path called inconclusive (the
/// agent benchmark's `fuel.weir`, r8900). `run_max_fuel` pins the line naming the limit.
#[test]
fn run_default_fuel_is_tens_of_seconds() {
    let src = "fn main() -> Int {\n    let t = 0;\n    for i in 0..200000 { t +%= i }\n    t\n}\n";
    let (code, out) = weir("fuel.weir", src, &["run"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 19999900000\ntrace: \n")
    );
    let (code, out) = weir("fuel.weir", src, &["explore", "--jobs", "1"]);
    assert_eq!(code, 4, "{out}");
}

/// `weir run --max-fuel` sets the one run's fuel: a run that needs more ends inconclusive at the
/// limit it names, and finishes under a larger one.
#[test]
fn run_max_fuel() {
    let (code, out) = weir("fuel.w", COINS, &["run", "--max-fuel", "1"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "outcome: inconclusive (fuel limit exhausted: per-run limit 1; raise it with `--max-fuel <n>`, or run it compiled, with no fuel: `weir build -O`)\n\
         trace: \n"
    );
    let (code, out) = weir("fuel.w", COINS, &["run", "--max-fuel", "1000"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 2\ntrace: \n"));
    let (code, _) = weir("fuel.w", COINS, &["run", "--max-fuel", "0"]);
    assert_eq!(code, 2);
    let (code, _) = weir("fuel.w", COINS, &["run", "--total-fuel", "1000"]);
    assert_eq!(code, 2, "`run` is one run: it has no total");
}

/// `weir run --unchecked` out of fuel names `--max-fuel` alone: its program may be one the checker
/// rejects, which `weir build -O` would refuse (here R-OverflowFact at `10 / d`).
#[test]
fn unchecked_run_out_of_fuel_names_no_build() {
    let src = "fn main() -> u64 {\n    let t: u64 = 0;\n    \
               for _i in 0..10000000 {\n        let d = t +% 1;\n        t = t +% 10 / d;\n    }\n    \
               t\n}\n";
    let (code, _) = weir("unchecked.weir", src, &["check"]);
    assert_eq!(code, 1, "the program is rejected");
    let (code, out) = weir(
        "unchecked.weir",
        src,
        &["run", "--unchecked", "--max-fuel", "1000"],
    );
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "outcome: inconclusive (fuel limit exhausted: per-run limit 1000; raise it with `--max-fuel <n>`)\n\
         trace: \n"
    );
}

/// `weir explore --max-fuel` is each path's fuel, not the paths' total: a path that needs more
/// ends inconclusive, and the summary names the per-path limit.
#[test]
fn explore_max_fuel_is_per_path() {
    let src = "fn main() -> Int { if coin() { 1 } else { let s = 0; for i in 0..100 { s = s +% i }; s } }\n";
    let (code, out) = weir("per-path.w", src, &["explore", "--max-fuel", "50"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 2 (all), inconclusive: 1\n\
         outcome: inconclusive (1 of 2 paths exhausted fuel, depth or memory, or deadlocked; \
         1 out of fuel: per-path limit 50; raise it with `--max-fuel <n>`)\n\
         partial: 1 of 2 paths end in an outcome\n  value 1: 1 paths\n"
    );
    let (code, out) = weir("per-path.w", src, &["explore", "--max-fuel", "100000"]);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn explore_path_budget() {
    let (code, out) = weir("budget.w", COINS, &["explore", "--max-paths", "2"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 2 (budget reached), inconclusive: 0\n\
         budget: the path budget (2 paths) ran out first; raise it with `--max-paths <n>`\n\
         partial: 2 of 2 paths end in an outcome\n  value 2: 1 paths\n  value 1: 1 paths\n"
    );
    let (code, out) = weir("budget.w", COINS, &["explore", "--max-paths", "3"]);
    assert_eq!(
        code, 0,
        "a budget of exactly the path count explores all: {out}"
    );
    let (code, _) = weir("budget.w", COINS, &["explore", "--max-paths", "0"]);
    assert_eq!(code, 2);
}

/// The fuel the paths spend together is a budget too: it is checked between paths, so the path
/// that crosses it ends on its own limits.
#[test]
fn explore_fuel_budget() {
    let (code, out) = weir("budget.w", COINS, &["explore", "--total-fuel", "1"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 1 (budget reached), inconclusive: 0\n\
         budget: the total fuel budget (1 fuel over all paths) ran out first; raise it with `--total-fuel <n>`\n\
         partial: 1 of 1 paths end in an outcome\n  value 2: 1 paths\n"
    );
    let (code, out) = weir("budget.w", COINS, &["explore", "--total-fuel", "1000"]);
    assert_eq!(
        code, 0,
        "a budget the paths do not spend explores all: {out}"
    );
    let (code, _) = weir("budget.w", COINS, &["explore", "--total-fuel", "0"]);
    assert_eq!(code, 2);
}

/// On the root's `Loopback`, `slot_fail_at` and `slot_short_at` say how an entry completes, and
/// neither makes a `device-fault` choice (R-Device clause 12, decision 1766): with a fault
/// budget, the corpus cases that complete every entry through them still explore one path.
#[test]
fn loopback_named_completions_make_no_fault_choice() {
    for case in ["A-io-loopback-short-at", "A-io-loopback-fail-at"] {
        let path = Path::new(ROOT).join(format!("tests/corpus/accept/{case}.w"));
        let src = std::fs::read_to_string(path).expect("read case");
        let (code, out) = weir("named.w", &src, &["explore", "--io-faults", "1"]);
        assert_eq!(code, 0, "{case}: {out}");
        assert!(
            out.starts_with("paths: 1 (all), inconclusive: 0\n"),
            "{case}: {out}"
        );
    }
}

/// A cancelled entry completes with no `device-fault` choice: the fault would fail an op that
/// never runs (R-Device clause 12, decision 1920). Under a fault budget the exploration of
/// A-io-cancel-completion-wins makes the choice only on the entries that complete, 46 paths;
/// offering it on the cancelled `recv` too made 57, each the same outcome.
#[test]
fn cancelled_completion_makes_no_fault_choice() {
    let path = Path::new(ROOT).join("tests/corpus/accept/A-io-cancel-completion-wins.w");
    let src = std::fs::read_to_string(path).expect("read case");
    let (code, out) = weir("cancel.w", &src, &["explore", "--io-faults", "1"]);
    assert_eq!(code, 4, "{out}");
    assert!(
        out.starts_with("paths: 46 (all), inconclusive: 1\n"),
        "{out}"
    );
}

/// IRIW [from the C11 litmus tests, Batty et al., POPL 2011]: two branches store 1 to `x` and
/// to `y`, two load both in opposite orders, and value 1 is the readers disagreeing on which
/// store came first (core.md §4 *Weak memory*). `weir explore --weak 1` meets it with `Relaxed`
/// accesses and with `Release` stores and `Acquire` loads, which RC11 does not order across
/// cells, never with `SeqCst` ones; with no weak-memory budget, never. No preemption is needed:
/// the branches' ends hand over.
#[test]
fn weak_memory_iriw_readers_disagree_below_seqcst() {
    let iriw = |store: &str, load: &str| {
        format!(
            "effect E {{ tail op run() -> Int; }}
handler C[th: Threads] for E shared cross {{
    tail run() {{
        let x = atomic(0);
        let y = atomic(0);
        let p = atomic(0);
        let q = atomic(0);
        par[th] i in 0..4 {{
            if i == 0 {{
                atomic_store(&x, 1, {store})
            }} else if i == 1 {{
                atomic_store(&y, 1, {store})
            }} else if i == 2 {{
                let a = atomic_load(&x, {load});
                let b = atomic_load(&y, {load});
                atomic_store(&p, a *% 10 +% b, Relaxed)
            }} else {{
                let c = atomic_load(&y, {load});
                let d = atomic_load(&x, {load});
                atomic_store(&q, c *% 10 +% d, Relaxed)
            }}
        }};
        if atomic_load(&p, SeqCst) == 10 {{ if atomic_load(&q, SeqCst) == 10 {{ 1 }} else {{ 0 }} }} else {{ 0 }}
    }}
}}
fn main[th: Threads]() -> Int {{ with c = C[th] {{ c.run() }} }}
"
        )
    };
    for (store, load, weak) in [
        ("Relaxed", "Relaxed", true),
        ("Release", "Acquire", true),
        ("SeqCst", "SeqCst", false),
    ] {
        let src = iriw(store, load);
        for (budget, disagree) in [("0", false), ("1", weak)] {
            let args = ["explore", "--preemptions", "0", "--weak", budget];
            let (code, out) = weir("iriw.w", &src, &args);
            assert_eq!(code, 0, "{store}/{load} --weak {budget}: {out}");
            assert_eq!(
                out.contains("value 1:"),
                disagree,
                "{store}/{load} --weak {budget}: {out}"
            );
        }
    }
}

/// A seeded bug only weak memory shows (core.md §4 *Weak memory*): a seqlock reader that loads
/// the version again with no `fence(Acquire)` before it [Boehm, MSPC 2012] validates a torn
/// snapshot of two `Relaxed` cells. The interleavings alone never show it (`weir explore
/// --stop-on-failure`, exit 0); under `--weak 1` the search stops at it (exit 9) on a path whose
/// `stale-read` deviation is in the `w` index space, and `weir run --coins` replays that path
/// to the same halt with no `--weak`. A-weak-seqlock-fenced is the fenced reader.
#[test]
fn weak_memory_finds_a_seqlock_reader_missing_its_fence() {
    const SEQLOCK: &str = "effect E { tail op run() -> Int; }
handler C[th: Threads, f: Fatal] for E shared cross {
    tail run() {
        let s = atomic(0);
        let a = atomic(0);
        let b = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&s, 1, Relaxed);
                fence(Release);
                atomic_store(&a, 1, Relaxed);
                atomic_store(&b, 1, Relaxed);
                atomic_store(&s, 2, Release)
            } else {
                let v1 = atomic_load(&s, Acquire);
                let x = atomic_load(&a, Relaxed);
                let y = atomic_load(&b, Relaxed);
                let v2 = atomic_load(&s, Relaxed);
                if v1 == v2 { if v1 == 1 { () } else { if x == y { () } else { f.fatal(\"torn snapshot\") } } } else { () }
            }
        };
        atomic_load(&a, SeqCst)
    }
}
fn main[th: Threads, f: Fatal]() -> Int { with c = C[th, f] { c.run() } }
";
    let (code, out) = weir("seqlock.w", SEQLOCK, &["explore", "--stop-on-failure"]);
    assert_eq!(code, 0, "{out}");
    let args = ["explore", "--stop-on-failure", "--weak", "1"];
    let (code, out) = weir("seqlock.w", SEQLOCK, &args);
    assert_eq!(code, 9, "{out}");
    assert!(out.contains("outcome: halt \"torn snapshot\""), "{out}");
    assert!(
        out.contains(" stale-read: the load read the store "),
        "{out}"
    );
    let coins = (out.lines())
        .find_map(|l| l.strip_prefix("coin: "))
        .expect("the path");
    assert!(coins.split(',').any(|c| c.starts_with('w')), "{out}");
    let (_, out) = weir("seqlock.w", SEQLOCK, &["run", "--coins", coins]);
    assert!(out.contains("outcome: halt \"torn snapshot\""), "{out}");
}

/// `std::lockfree`'s epoch under weak memory (decision 15376): `lfm_pin` reads the epoch again
/// after publishing its record and re-pins until the two agree, and the thread that unlinks a
/// node stamps it by a read-modify-write of the epoch. Before, `weir explore --weak 1` met a
/// use-after-free (`raw`) on both programs: in tests/std/lockfree.weir a reader whose record
/// became visible two epochs behind, in tests/std/lockfree_epoch.weir a reader pinned at the
/// epoch an advance stored that never saw the unlink; each read the link the unlink overwrote
/// (a stale read) and followed it into the freed node. Every path now ends in the one outcome,
/// on more paths than with no weak-memory budget, so stale reads were offered.
#[test]
fn lockfree_epoch_holds_under_weak_memory() {
    let paths = |out: &str| -> Option<usize> {
        let line = out.lines().next()?;
        let n = line.strip_prefix("paths: ")?.split(' ').next()?;
        n.parse().ok()
    };
    for (path, value) in [
        ("tests/std/lockfree.weir", 2050),
        ("tests/std/lockfree_epoch.weir", 1010),
    ] {
        let src = fixture(path);
        let mut seen = Vec::new();
        for budget in ["0", "1"] {
            let (code, out) = weir("map.weir", &src, &["explore", "--weak", budget]);
            assert_eq!(code, 0, "{path} --weak {budget}: {out}");
            let n = paths(&out).unwrap_or_else(|| panic!("{path}: {out}"));
            let all = format!(
                "paths: {n} (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
                 value {value}: {n} paths\n"
            );
            assert_eq!(out, all, "{path} --weak {budget}");
            seen.push(n);
        }
        assert!(seen[1] > seen[0], "{path}: {seen:?}");
    }
}

/// A weak-memory deviation that spends the path's last unit offers only answers the rest of
/// the path can tell apart (decision 15377, core.md §4 *Weak memory*): after it every load reads
/// a cell's latest store. At `--preemptions 0` the writer runs first. A reader loading twice
/// after `Relaxed` stores of 1, 2 and 1 is offered the 2 and the initial 0 at `--weak 1`, not
/// the first 1, alike the latest (3 paths); at `--weak 2` its first read still may take the
/// first 1, so the second reads the 2 after it (value 12). A store of 5 beside stores of 1 and
/// 2 goes before them at one place, not two (2 paths). A store of 1 that does not release,
/// followed by a `Release` store of 1, is still offered: read by an `Acquire` load it acquires
/// nothing, and the reader's read of the slot the release published races (`--unchecked`).
#[test]
fn weak_memory_offers_no_answer_the_path_cannot_tell_apart() {
    const READS: &str = "effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        let r = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, Relaxed);
                atomic_store(&x, 2, Relaxed);
                atomic_store(&x, 1, Relaxed)
            } else {
                let a = atomic_load(&x, Relaxed);
                let b = atomic_load(&x, Relaxed);
                atomic_store(&r, a *% 10 +% b, Relaxed)
            }
        };
        atomic_load(&r, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
";
    const STORES: &str = "effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, Relaxed);
                atomic_store(&x, 2, Relaxed)
            } else {
                atomic_store(&x, 5, Relaxed)
            }
        };
        atomic_load(&x, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
";
    const RELEASED: &str = "effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc[heap], fr: Free[heap]] for E shared cross {
    tail run() {
        let n = alloc_raw<Int>[al](1usize);
        let src = atomic(n);
        let flag = atomic(0);
        let done = atomic(0);
        let out = atomic(0);
        par[th] i in 0..2 {
            let p = atomic_load(&src, Relaxed);
            if i == 0 {
                unsafe { ptr_write(p, 7) };
                atomic_store(&flag, 1, Relaxed);
                atomic_store(&flag, 1, Release);
                atomic_store(&done, 1, Relaxed)
            } else {
                if atomic_load(&done, Relaxed) == 1 {
                    if atomic_load(&flag, Acquire) == 1 {
                        let o = fetch_add(&out, ptr_read(p), Relaxed);
                        ()
                    } else {
                        ()
                    }
                } else {
                    ()
                }
            }
        };
        unsafe { free_raw[fr](n, 1usize) };
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.run() } }
";
    let explore = |src: &str, weak: &str| {
        let args = ["explore", "--preemptions", "0", "--weak", weak];
        weir("weak.w", src, &args)
    };
    let (code, out) = explore(READS, "1");
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 3 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
         value 11: 1 paths\n  value 21: 1 paths\n  value 1: 1 paths\n"
    );
    let (code, out) = explore(READS, "2");
    assert_eq!(code, 0, "{out}");
    assert!(
        out.starts_with("paths: 8 (all)") && out.contains("  value 12: 1 paths\n"),
        "{out}"
    );
    let (code, out) = explore(STORES, "1");
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 2 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
         value 5: 1 paths\n  value 2: 1 paths\n"
    );
    let unchecked = |weak: &str| {
        let args = [
            "explore",
            "--unchecked",
            "--stop-on-failure",
            "--weak",
            weak,
        ];
        weir("released.w", RELEASED, &args)
    };
    let (code, out) = unchecked("0");
    assert_eq!(code, 0, "{out}");
    let (code, out) = unchecked("1");
    assert_eq!(code, 3, "{out}");
    assert!(
        out.contains("violation[data-race]: read of `slot 0"),
        "{out}"
    );
}

/// The weak model's per-cell rules, each on a two-branch program at `--preemptions 0` (the
/// first branch runs whole, then the second) and `--weak 1`, by its exact outcome counts
/// (core.md §4 *Weak memory*, decisions 15370–15378): an RMW goes right after an older store it
/// reads, one place per store it would read alike (`rmws`), a `compare_exchange` only after one
/// holding its expected value (`cas`); a `Relaxed` RMW is no cell's `SeqCst` store (`rmw_sc`),
/// a `SeqCst` store bounds only `SeqCst` loads (`sc_floor`), and a `SeqCst` load finds the
/// cell's `SeqCst` store by its own stamp, after a store before the fork too (`stamps`,
/// `prefork`); a store alike the latest takes no place (`alike`), one of the same value but
/// another clock does (`released`), stores alike by a fence's clock read alike (`fenced`), and
/// a cell keeps four stores (`history`). A `SeqCst` fence at `--weak 0`, and any other fence,
/// writes no cell, so sleep sets commute it with another thread's atomics (`fence_sc`). A stale
/// read followed by a coin replays by `weir run --coins`, the coin numbered past the weak answer
/// and the weak answer in its own space, each explanation counting the stores it skipped, and a
/// later load or store taking no deviation leaves the explanation as it was.
#[test]
fn weak_memory_cells_replay_and_explain() {
    let program = |body: &str| {
        format!(
            "effect E {{ tail op run() -> Int; }}
handler C[th: Threads] for E shared cross {{
    tail run() {{
        let x = atomic(0);
        let r = atomic(0);
{body}
    }}
}}
fn main[th: Threads]() -> Int {{ with c = C[th] {{ c.run() }} }}
"
        )
    };
    let two = |first: &str, second: &str, result: &str| {
        program(&format!(
            "        par[th] i in 0..2 {{ if i == 0 {{ {first} }} else {{ {second} }} }};\n        {result}"
        ))
    };
    let read = "let a = atomic_load(&x, SeqCst); atomic_store(&r, a, Relaxed)";
    let cases = [
        (
            "fenced",
            two(
                "fence(Release); atomic_store(&x, 1, Relaxed); atomic_store(&x, 2, Relaxed); \
                 atomic_store(&x, 1, Relaxed)",
                "let a = atomic_load(&x, Relaxed); let b = atomic_load(&x, Relaxed); \
                 atomic_store(&r, a *% 10 +% b, Relaxed)",
                "atomic_load(&r, SeqCst)",
            ),
            vec![(11, 1), (21, 1), (1, 1)],
        ),
        (
            "alike",
            two(
                "atomic_store(&x, 2, Relaxed)",
                "atomic_store(&x, 2, Relaxed)",
                "atomic_load(&x, SeqCst)",
            ),
            vec![(2, 1)],
        ),
        (
            "released",
            two(
                "atomic_store(&x, 2, Release)",
                "atomic_store(&x, 2, Release)",
                "atomic_load(&x, SeqCst)",
            ),
            vec![(2, 2)],
        ),
        (
            "history",
            two(
                "atomic_store(&x, 1, Relaxed); atomic_store(&x, 2, Relaxed); \
                 atomic_store(&x, 3, Relaxed); atomic_store(&x, 4, Relaxed); \
                 atomic_store(&x, 5, Relaxed)",
                "let a = atomic_load(&x, Relaxed); atomic_store(&r, a, Relaxed)",
                "atomic_load(&r, SeqCst)",
            ),
            vec![(5, 1), (4, 1), (3, 1), (2, 1)],
        ),
        (
            "rmws",
            two(
                "atomic_store(&x, 1, Relaxed); atomic_store(&x, 1, Relaxed); \
                 atomic_store(&x, 2, Relaxed)",
                "let a = fetch_add(&x, 10, Relaxed); atomic_store(&r, a, Relaxed)",
                "atomic_load(&r, SeqCst) *% 100 +% atomic_load(&x, SeqCst)",
            ),
            vec![(212, 1), (102, 1), (2, 1)],
        ),
        (
            "cas",
            two(
                "atomic_store(&x, 1, Relaxed)",
                "let v = match compare_exchange(&x, 0, 5, Relaxed, Relaxed) { Ok(o) => o, \
                 Err(o) => 10 +% o }; atomic_store(&r, v, Relaxed)",
                "atomic_load(&r, SeqCst) *% 100 +% atomic_load(&x, SeqCst)",
            ),
            vec![(1101, 1), (1, 1)],
        ),
        (
            "rmw_sc",
            two(
                "let o = fetch_add(&x, 1, Relaxed); ()",
                "let a = atomic_load(&x, SeqCst); atomic_store(&x, a, Relaxed)",
                "atomic_load(&x, SeqCst)",
            ),
            vec![(1, 1), (0, 1)],
        ),
        (
            "sc_floor",
            two(
                "atomic_store(&x, 1, SeqCst)",
                "let a = atomic_load(&x, Relaxed); atomic_store(&r, a, Relaxed)",
                "atomic_load(&r, SeqCst)",
            ),
            vec![(1, 1), (0, 1)],
        ),
        (
            "stamps",
            two(
                "atomic_store(&x, 1, Relaxed); atomic_store(&x, 2, SeqCst)",
                read,
                "atomic_load(&r, SeqCst)",
            ),
            vec![(2, 1)],
        ),
        (
            "prefork",
            two(
                "atomic_store(&x, 2, SeqCst); atomic_store(&x, 1, Relaxed)",
                read,
                "atomic_load(&r, SeqCst)",
            )
            .replace(
                "        par[th]",
                "        atomic_store(&x, 5, Relaxed);\n        par[th]",
            ),
            vec![(1, 1), (2, 1)],
        ),
    ];
    let explained = |src: &str, args: &[&str]| {
        let mut all = vec!["run", "--explain-path"];
        all.extend(args);
        weir("explain.w", src, &all)
    };
    let rmws = &cases.iter().find(|c| c.0 == "rmws").expect("rmws").1;
    assert_eq!(
        explained(rmws, &["--coins", "w0,w1,w2"]),
        (
            0,
            "rare arms: 1\n  #w0 store-order: the store went before 3 later store(s) its thread \
             did not know\noutcome: value 2\ntrace: \n"
                .to_string()
        )
    );
    // With budget left, a later load or store that takes no deviation leaves the explanation.
    let reads = two(
        "atomic_store(&x, 1, Relaxed); atomic_store(&x, 2, Relaxed); atomic_store(&x, 1, Relaxed)",
        "let a = atomic_load(&x, Relaxed); let b = atomic_load(&x, Relaxed); \
         atomic_store(&r, a *% 10 +% b, Relaxed)",
        "atomic_load(&r, SeqCst)",
    );
    assert_eq!(
        explained(&reads, &["--weak", "2", "--coins", "w0"]),
        (
            0,
            "rare arms: 1\n  #w0 stale-read: the load read the store 1 before the latest\n\
             outcome: value 21\ntrace: \n"
                .to_string()
        )
    );
    let stores = two(
        "atomic_store(&x, 1, Relaxed); atomic_store(&x, 2, Relaxed)",
        "atomic_store(&x, 5, Relaxed); atomic_store(&x, 6, Relaxed)",
        "atomic_load(&x, SeqCst)",
    );
    assert_eq!(
        explained(&stores, &["--weak", "2", "--coins", "w0,w1"]),
        (
            0,
            "rare arms: 1\n  #w0 store-order: the store went before 2 later store(s) its thread \
             did not know\noutcome: value 6\ntrace: \n"
                .to_string()
        )
    );
    for (name, src, outcomes) in &cases {
        let args = ["explore", "--preemptions", "0", "--weak", "1"];
        let (code, out) = weir("cell.w", src, &args);
        let n: usize = outcomes.iter().map(|o| o.1).sum();
        let mut want =
            format!("paths: {n} (all), inconclusive: 0\noutcome: every path ends in an outcome\n");
        for (v, k) in outcomes {
            want += &format!("  value {v}: {k} paths\n");
        }
        assert_eq!((code, out), (0, want), "{name}");
    }
    let fence_sc = program(
        "        let y = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                fence(SeqCst);
                atomic_store(&x, 1, Relaxed);
                fence(Acquire)
            } else {
                let a = atomic_load(&y, Relaxed);
                atomic_store(&y, a +% 1, Relaxed)
            }
        };
        atomic_load(&x, SeqCst)",
    );
    let args = ["explore", "--reduction", "sleep-sets", "--weak", "0"];
    let (code, out) = weir("fence.w", &fence_sc, &args);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 2 (all), inconclusive: 0, pruned: 5\noutcome: every path ends in an outcome\n  \
             value 1: 2 paths\n"
        )
    );
    const STALE_COIN: &str = "effect E { tail op run() -> Int; }
handler C[th: Threads, f: Fatal] for E shared cross {
    tail run() {
        let x = atomic(0);
        let done = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                atomic_store(&x, 1, Relaxed);
                atomic_store(&done, 1, Relaxed)
            } else {
                if atomic_load(&done, Relaxed) == 1 {
                    let a = atomic_load(&x, Relaxed);
                    if coin() { if a == 1 { () } else { f.fatal(\"stale, then a coin\") } } else { () }
                } else {
                    ()
                }
            }
        };
        atomic_load(&x, SeqCst)
    }
}
fn main[th: Threads, f: Fatal]() -> Int { with c = C[th, f] { c.run() } }
";
    let args = ["explore", "--stop-on-failure", "--weak", "1"];
    let (code, out) = weir("stale.w", STALE_COIN, &args);
    assert_eq!(code, 9, "{out}");
    assert!(out.contains("\ncoin: 3,w1\n"), "{out}");
    let args = ["run", "--coins", "3,w1", "--explain-path"];
    let (code, out) = weir("stale.w", STALE_COIN, &args);
    assert_eq!(
        (code, out.as_str()),
        (
            9,
            "rare arms: 2\n  #w1 stale-read: the load read the store 1 before the latest\n  \
             #3 coin: coin() answered true\noutcome: halt \"stale, then a coin\" at 13:57\n\
             trace: fatal:stale, then a coin\n"
        )
    );
    let stores = two(
        "atomic_store(&x, 1, Relaxed); atomic_store(&x, 2, Relaxed)",
        "atomic_store(&x, 5, Relaxed)",
        "atomic_load(&x, SeqCst)",
    );
    let args = ["run", "--coins", "w0", "--explain-path"];
    let (code, out) = weir("stores.w", &stores, &args);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "rare arms: 1\n  #w0 store-order: the store went before 1 later store(s) its thread \
             did not know\noutcome: value 2\ntrace: \n"
        )
    );
}

/// A path that allocates, shrinks and regrows a raw block of 2²⁰ slots twenty times did work
/// per slot while paying a unit per 512 of them, 0.4 s a path: the 1366 paths a 64-million fuel
/// budget (the default before decision 4312) allowed took 15 minutes on a loaded machine. The
/// slots are now only those written, so the
/// exploration ends in a fraction of a second (decision 694, found by the mutation fuzzer).
#[test]
fn explore_raw_resize_ends_at_fuel_budget() {
    let src = include_str!("cli/raw-resize-paths.w");
    let (code, out) = weir("resize.w", src, &["explore", "--total-fuel", "64000000"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(
        out,
        "paths: 1368 (budget reached), inconclusive: 0\n\
         budget: the total fuel budget (64000000 fuel over all paths) ran out first; raise it with `--total-fuel <n>`\n\
         partial: 1368 of 1368 paths end in an outcome\n  value 0: 1 paths\n  value 20: 1367 paths\n"
    );
}

/// Decision 1980: the data-race monitor sees `OnceCell`'s `Release`/`Acquire` edge. The prelude
/// core's protocol with both orderings weakened to `Relaxed` checks (the orderings are the
/// `unsafe` code's obligation, systems.md §3.8 "modes") and races: the reader's slot read is
/// reported against the setter's write. With `Release` on the publishing store and `Acquire`
/// on the reader's load, as `once_set` and `once_get` have them, every path ends in value 42.
#[test]
fn once_cell_relaxed_publication_races() {
    let relaxed = include_str!("cli/oncecell-relaxed.w");
    let (code, out) = weir("relaxed.w", relaxed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"));
    let (code, out) = weir("relaxed.w", relaxed, &["explore"]);
    assert_eq!(code, 3, "{out}");
    assert_eq!(
        out,
        "paths: 1 (stopped at violation), inconclusive: 0\n\
         coin: (none)\n\
         violation[data-race]: read of `slot 0 of a raw allocation` on thread 2 races with a \
         write on thread 1 at 31:68\ntrace: \n"
    );
    let ordered = relaxed
        .replace("2u8, Relaxed) }; Ok", "2u8, Release) }; Ok")
        .replace(
            "atomic_load(unsafe { &c.state }, Relaxed) == 2u8 { Some",
            "atomic_load(unsafe { &c.state }, Acquire) == 2u8 { Some",
        );
    let (code, out) = weir("ordered.w", &ordered, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 10 (all), inconclusive: 0\n\
         outcome: every path ends in an outcome\n  \
         value 42: 10 paths\n"
    );
}

/// Threads on disjoint atomics commute, so sleep sets cut 10 paths to 2. Four increments of one
/// atomic all conflict: 8 paths stay. Unreduced, the default, runs 10 in both (7 before a
/// `par`'s start was a scheduling point, decision 6620).
#[test]
fn explore_reduction_prunes_only_commuting_threads() {
    let disjoint = include_str!("cli/por-disjoint.w");
    let shared = include_str!("cli/por-shared.w");
    let (code, out) = weir("disjoint.w", disjoint, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 10 (all), inconclusive: 0\n\
         outcome: every path ends in an outcome\n  \
         value 4: 10 paths\n"
    );
    let sleep = ["explore", "--reduction", "sleep-sets"];
    let (code, out) = weir("disjoint.w", disjoint, &sleep);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 2 (all), inconclusive: 0, pruned: 8\n\
         outcome: every path ends in an outcome\n  \
         value 4: 2 paths\n"
    );
    let (code, out) = weir("shared.w", shared, &sleep);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 8 (all), inconclusive: 0, pruned: 2\n\
         outcome: every path ends in an outcome\n  \
         value 4: 8 paths\n"
    );
    let (code, _) = weir("disjoint.w", disjoint, &["explore", "--reduction", "bogus"]);
    assert_eq!(code, 2);
}

/// Two workers run two tasks on disjoint atomics from one slot table. Its waker slots, ready
/// queue positions and per-thread hands and counts are resources of their own (decision 890), and
/// so are the shadows of what a transition made itself (decision 1181), so one worker's table
/// operations commute with the other's task: sleep sets cut 51 paths to 14.
#[test]
fn explore_reduction_commutes_slot_table_parts() {
    let src = include_str!("cli/por-slots.w");
    let (code, out) = weir("slots.w", src, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 51 (all), inconclusive: 0\n\
         outcome: every path ends in an outcome\n  \
         value 2: 51 paths\n"
    );
    let (code, out) = weir("slots.w", src, &["explore", "--reduction", "sleep-sets"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 14 (all), inconclusive: 0, pruned: 29\n\
         outcome: every path ends in an outcome\n  \
         value 2: 14 paths\n"
    );
}

/// `por-disjoint.w` with each branch also reading local `n`, made before the `par`. A read
/// updates the location's race shadow (the read list, whose order picks the thread a race
/// message names), so two reads of a location the running transition did not make do not
/// commute (decision 1181, `own_loc`): sleep sets cut 10 paths to 4, not to `por-disjoint.w`'s 2.
#[test]
fn explore_reduction_orders_shared_reads() {
    let src = include_str!("cli/por-shared-read.w");
    let (code, out) = weir("shared-read.w", src, &["explore"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 10 (all), inconclusive: 0\n\
         outcome: every path ends in an outcome\n  \
         value 6: 10 paths\n"
    );
    let (code, out) = weir(
        "shared-read.w",
        src,
        &["explore", "--reduction", "sleep-sets"],
    );
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "paths: 4 (all), inconclusive: 0, pruned: 6\n\
         outcome: every path ends in an outcome\n  \
         value 6: 4 paths\n"
    );
}

#[test]
fn explore_unchecked_violation() {
    let src =
        "struct L: linear {}\nfn main() -> Int { let l = L {}; if coin() { 1 } else { 2 } }\n";
    let (code, _) = weir("violation.w", src, &["explore"]);
    assert_eq!(code, 1, "the checker rejects it (R-Linear)");
    let (code, out) = weir("violation.w", src, &["explore", "--unchecked"]);
    assert_eq!(code, 3, "{out}");
    let lines: Vec<&str> = out.lines().collect();
    assert!(
        matches!(
            lines[..],
            ["paths: 1 (stopped at violation), inconclusive: 0", "coin: (none)", v, "trace: "]
                if v.starts_with("violation[linear]: ")
        ),
        "{out}"
    );
}

/// Each task of a `cross` handler runs on a strand of its own (decision 2550): a race between two
/// tasks one worker runs shows on the default path, which `weir run --unchecked` takes, where the
/// worker's program order hid it before (decision 1180's witness among them).
#[test]
fn cross_task_race_shows_on_the_default_path() {
    // `weir run` reaches the host's files (R-Path clause 3), and R-io-race-needs-reorder creates one.
    let cwd = std::env::temp_dir().join(format!("weir-cli-race-{}", std::process::id()));
    std::fs::create_dir_all(&cwd).expect("scratch directory");
    for case in [
        "R-cross-tasks-one-worker-plain-default",
        "R-io-race-needs-reorder",
    ] {
        let file = Path::new(ROOT).join(format!("tests/corpus/reject/{case}.w"));
        let (code, out, _) = weir_in(
            &cwd,
            &[
                OsStr::new("run"),
                OsStr::new("--unchecked"),
                file.as_os_str(),
            ],
        );
        assert_eq!(code, 3, "{case}: {out}");
        assert!(out.starts_with("violation[data-race]: "), "{case}: {out}");
    }
    std::fs::remove_dir_all(&cwd).expect("remove scratch directory");
}

/// `explore --conform` prints the steps outside the check's run-order graph and exits 8 when
/// every path still ended in an outcome: `helper`'s envelope for `g` excludes A (its guard's
/// `div_proved` knows no fact on `d`, the result of a `pub` function, which infers none), so
/// the check never ran the guard at
/// `g()`, which the unchecked run does, on the path whose `coin()` answers `true`, which the
/// line names as `weir run --coins` takes it.
#[test]
fn explore_conform_reports_unchecked_edges() {
    let src = "handler Catch for Throw { raise throw(m: Str) { event(\"caught\") } }\n\
               pub fn five() -> Int { 5 }\n\
               fn helper(g: fn() -> Unit) -> Unit {\n    \
               let d = five();\n    \
               { g() } on_abort { let q = div_proved(10, d); () };\n    \
               ()\n\
               }\n\
               fn main() -> Unit { with t = Catch { if coin() { helper(|| -> Unit { t.throw(\"x\") }) } else { () } } }\n";
    let (code, _) = weir("conform.w", src, &["explore", "--conform"]);
    assert_eq!(code, 1, "the checker rejects it (R-Envelope)");
    let (code, out) = weir("conform.w", src, &["explore", "--conform", "--unchecked"]);
    assert_eq!(code, 8, "{out}");
    let miss = out.lines().find(|l| l.starts_with("unconformed: "));
    assert_eq!(
        miss,
        Some(
            "unconformed: conform.w:5:7: the guard of the expression at conform.w:5:5 ran for an \
             abort here, which the check never ran it at (--coins 0)"
        ),
        "{out}"
    );
    let (code, out) = weir("outcomes.w", COINS, &["explore", "--conform"]);
    assert_eq!(code, 0, "{out}");
}

const FIXTURE: &str = include_str!("cli/interface.w");
const IFACE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/cli/interface.iface");

#[test]
fn interface_prints_the_fixture() {
    let (code, out) = weir("iface-print.w", FIXTURE, &["interface"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out, std::fs::read_to_string(IFACE).expect("fixture"));
}

/// A footprint keeps no slot `[i]` that a `[..]` of the same storage covers (R-Footprint
/// clause 6): a slot write then a raw write through `v` print `{[..]}` alone (found by the
/// mutation pass, `footprint::insert`'s `Step::Elems` arm).
#[test]
fn interface_footprint_drops_a_slot_its_elements_cover() {
    let src = "struct R: forget { d: Ptr[heap] Int }\npub fn f(v: &mut R, i: usize, p: Ptr[heap] Int) -> Unit { unsafe { ptr_write(ptr_offset(v.d, i), 1); let r = ptr_mut(p); *r = 2 } }\nfn main() -> Int { 0 }\n";
    let (code, out) = weir("iface-elems.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("  writes through v: {[..]}\n"), "{out}");
}

/// A slot `[i]` names the slot at the index parameter `i` holds at entry, so a body that
/// writes `i` before indexing by it writes some slot: `{[..]}` (R-Footprint clause 6; found
/// by the mutation pass, `check_fn_body`'s `fixed_params` `&&`).
#[test]
fn interface_footprint_names_no_slot_by_a_written_index() {
    let src = "struct R: forget { d: Ptr[heap] Int }\npub fn put(v: &mut R, i: usize) -> Unit { i = i +% 1usize; unsafe { ptr_write(ptr_offset(v.d, i), 1) } }\nfn main() -> Int { 0 }\n";
    let (code, out) = weir("iface-written-index.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("  writes through v: {[..]}\n"), "{out}");
}

/// A handler of a root-only effect itself is W-Root without naming an including effect;
/// `, which X includes` is said only of an effect that includes the root-only one (found by
/// the mutation pass, `check_decls`' `r.name() == h.effect`).
#[test]
fn root_only_handler_names_no_including_effect_of_itself() {
    let src = "handler MyThreads for Threads { tail start() { () } }\nfn main() -> Int { 0 }\n";
    let (code, _, err) = run("root-only.w", src, &["check", "--format", "short"]);
    assert_ne!(code, 0, "{err}");
    assert!(
        err.contains("error[W-Root]: only the root implements `Threads`: it is"),
        "{err}"
    );
}

/// A program's handler of a feature effect is W-Root naming the prelude's handler, without
/// `, which X includes`; one of an effect including a feature says which effect includes it
/// (found by the mutation pass, `check_decls`' `f.effect() == h.effect`; systems.md §18.4).
#[test]
fn feature_handler_names_the_including_effect_only_when_another() {
    let src = "effect Wide : Avx2 { tail op go() -> Int; }\nhandler Forged for Avx2 {}\nhandler AlsoForged for Wide { tail go() { 1 } }\nfn main() -> Int { 0 }\n";
    let (code, _, err) = run("feature-handler.w", src, &["check", "--format", "short"]);
    assert_ne!(code, 0, "{err}");
    assert!(
        err.contains("error[W-Root]: only the prelude's `HasAvx2` implements `Avx2`: its"),
        "{err}"
    );
    assert!(
        err.contains(
            "error[W-Root]: only the prelude's `HasAvx2` implements `Avx2`, which `Wide` includes: its"
        ),
        "{err}"
    );
}

/// R-Bound names the values a call holds across an abort with what they owe said once when
/// they owe the same: two linear parameters held across a cancelling `park` read "linear `l: L`
/// and `m: L`" (found by the mutation pass, `supply_check`'s `*o == owed`).
#[test]
fn held_values_owing_alike_share_one_owed_word() {
    let src = "effect Park { once op park() -> Unit; }\nhandler Cancel for Park { once park() cont k { cancel k } }\nstruct L: linear {}\nfn h[c: Park](l: L, m: L) -> L { c.park(); discard m; l }\nfn main() -> Int { with c = Cancel { let l = h[c](L {}, L {}); discard l }; 1 }\n";
    let (code, _, err) = run("held-two.w", src, &["check"]);
    assert_ne!(code, 0, "{err}");
    assert!(
        err.contains("holds linear `l: L` and `m: L` across aborts"),
        "{err}"
    );
}

#[test]
fn interface_check_passes_unchanged_and_private_edits() {
    let (code, out) = weir("iface.w", FIXTURE, &["interface", "--check", IFACE]);
    assert_eq!((code, out.as_str()), (0, "ok\n"));
    // `helper` is not `pub`: its summary changing is no API change.
    let src = FIXTURE.replace(r#"{ l.log("h") }"#, "{ let p = P { x: 0 }; destroy[l] p }");
    let (code, out) = weir("iface-private.w", &src, &["interface", "--check", IFACE]);
    assert_eq!((code, out.as_str()), (0, "ok\n"));
}

/// A committed entry is a declaration the body must stay below (R-Interface): calling the
/// callback last no longer pins `l` (R-Migrate), which narrows `twice`'s interface, so the
/// check passes and reports the entry as narrowable; the body checked against the narrowed
/// entry pins `l` again, which widens it, and that fails.
#[test]
fn interface_check_orders_a_pub_summary_change() {
    let src = FIXTURE.replace(
        r#"{ l.log("a"); f(); l.log("b") }"#,
        r#"{ l.log("a"); l.log("b"); f() }"#,
    );
    let (code, out) = weir("iface-pub.w", &src, &["interface", "--check", IFACE]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.starts_with("ok\nnarrowable: ")
            && out.contains("-   callback f: envelope edges {A, S}; pinned: l not portable\n")
            && out.contains("+   callback f: envelope edges {A, S}\n"),
        "{out}"
    );
    let dir = Scratch::new("cli-narrowed");
    let narrowed = dir.join("narrowed.iface");
    let committed = std::fs::read_to_string(IFACE).expect("fixture");
    let pin = "  callback f: envelope edges {A, S}; pinned: l not portable\n";
    assert!(committed.contains(pin), "{committed}");
    let text = committed.replace(pin, "  callback f: envelope edges {A, S}\n");
    std::fs::write(&narrowed, text).expect("write iface");
    let args = [
        "interface",
        "--check",
        narrowed.to_str().expect("utf-8 path"),
    ];
    let (code, out) = weir("iface-wider.w", FIXTURE, &args);
    assert_eq!(code, 6, "{out}");
    assert!(
        out.contains("+   callback f: envelope edges {A, S}; pinned: l not portable\n"),
        "{out}"
    );
}

/// A parameter's limit on the outer `fn` type and the same limit on the inner one are two
/// entries: the Core W printer parenthesises a result ending in a `fn` type whose limit slot is
/// open, so `weir interface --check` refuses the limit moved inward, which flips a caller's
/// verdict (R-Envelope against `ok`).
#[test]
fn interface_check_tells_an_outer_limit_from_an_inner_one() {
    let dir = Scratch::new("cli-iface-limit");
    std::fs::write(dir.join("weir.pkg"), "package pk\n").expect("write weir.pkg");
    let outer = "pub limit nodiv = ground { halt };\n\
                 pub fn t1(_f: fn() -> (fn() -> Int) within nodiv) -> Int { 0 }\n";
    std::fs::write(dir.join("rt.weir"), outer).expect("write rt.weir");
    let (code, out, err) = weir_in(dir.path(), &["interface", "--bless", "rt.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    let iface = std::fs::read_to_string(dir.join("rt.iface")).expect("blessed");
    assert!(
        iface.contains("(_f: fn() -> (fn() -> Int) within nodiv__pk__rt)"),
        "{iface}"
    );
    let inner = outer.replace("(fn() -> Int) within", "fn() -> Int within");
    std::fs::write(dir.join("rt.weir"), inner).expect("write rt.weir");
    let (code, out, err) = weir_in(dir.path(), &["interface", "--check", "rt.iface", "rt.weir"]);
    assert_ne!(code, 0, "{out}{err}");
    assert!(
        (out.clone() + &err).contains("`t1`'s signature differs from its entry in `rt.iface`"),
        "{out}{err}"
    );
}

/// A committed footprint `{[..]}` covers each slot of the element storage (R-Footprint clause
/// 6): a body writing only slot `[i]` is narrower than it, not wider (found by the mutation
/// pass, `declared::below`'s slot-under-elements arm).
#[test]
fn interface_check_orders_a_slot_below_its_elements() {
    let src = "struct R: forget { d: Ptr[heap] Int }\npub fn put(v: &mut R, i: usize) -> Unit { unsafe { ptr_write(ptr_offset(v.d, i), 1) } }\nfn main() -> Int { 0 }\n";
    let (code, printed) = weir("iface-slot.w", src, &["interface"]);
    assert_eq!(code, 0, "{printed}");
    let slot = "  writes through v: {[i]}\n";
    assert!(printed.contains(slot), "{printed}");
    let dir = Scratch::new("cli-slot");
    let wider = dir.join("wider.iface");
    std::fs::write(
        &wider,
        printed.replace(slot, "  writes through v: {[..]}\n"),
    )
    .expect("write iface");
    let args = ["interface", "--check", wider.to_str().expect("utf-8 path")];
    let (code, out) = weir("iface-slot.w", src, &args);
    assert_eq!(code, 0, "{out}");
    assert!(out.starts_with("ok\nnarrowable: "), "{out}");
}

/// Renaming a `pub` function removes one item and adds another.
#[test]
fn interface_check_reports_a_renamed_pub_item() {
    let src = FIXTURE.replace("pub fn pause[", "pub fn wait[");
    let (code, out) = weir("iface-rename.w", &src, &["interface", "--check", IFACE]);
    assert_eq!(code, 6, "{out}");
    assert!(
        out.contains("- pub fn pause[l: Lg, io: Io]() -> Unit\n")
            && out.contains("+ pub fn wait[l: Lg, io: Io]() -> Unit\n"),
        "{out}"
    );
}

/// Result facts are part of the signature (R-EnsureFact clause 6): `weir interface` prints
/// `ensures` after `requires`, and `--check` reads a changed `ensures` as a changed item.
#[test]
fn interface_prints_and_compares_ensures() {
    let src = "pub fn upto(n: usize) -> usize requires n <= 100 ensures result <= 31 { if n <= 31usize { n } else { 31usize } }\nfn main() -> Int { 0 }\n";
    let (code, out) = weir("iface-ensures.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    let header = "pub fn upto(n: usize) -> usize requires n <= 100 ensures result <= 31\n";
    assert!(out.contains(header), "{out}");
    let iface =
        std::env::temp_dir().join(format!("weir-iface-ensures-{}.iface", std::process::id()));
    std::fs::write(&iface, &out).expect("write the interface");
    let path = iface.to_str().expect("a UTF-8 path");
    let (code, same) = weir("iface-ensures.w", src, &["interface", "--check", path]);
    assert_eq!((code, same.as_str()), (0, "ok\n"));
    let changed = src.replace("ensures result <= 31", "ensures result <= 32");
    let (code, diff) = weir("iface-ensures.w", &changed, &["interface", "--check", path]);
    std::fs::remove_file(&iface).expect("remove the interface");
    assert_eq!(code, 6, "{diff}");
    assert!(diff.contains(&format!("- {header}")), "{diff}");
}

/// A payload guard is part of the result fact `weir interface` prints and `--check` compares
/// (R-EnsureFact clauses 1, 6): a changed guarded fact is a changed item.
#[test]
fn interface_prints_and_compares_payload_ensures() {
    let src = "pub fn find(n: usize) -> Option<usize> ensures Some(i) => i < n { None<usize>() }\nfn main() -> Int { 0 }\n";
    let (code, out) = weir("iface-payload.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    let header = "pub fn find(n: usize) -> Option<usize> ensures Some(i) => i < n\n";
    assert!(out.contains(header), "{out}");
    let dir = Scratch::new("cli-payload-ensures");
    let committed = dir.join("payload.iface");
    std::fs::write(&committed, &out).expect("write iface");
    let path = committed.to_str().expect("utf-8 path");
    let (code, same) = weir("iface-payload.w", src, &["interface", "--check", path]);
    assert_eq!((code, same.as_str()), (0, "ok\n"));
    let changed = src.replace("ensures Some(i) => i < n", "ensures Some(i) => i <= n");
    let (code, diff) = weir("iface-payload.w", &changed, &["interface", "--check", path]);
    assert_eq!(code, 6, "{diff}");
    assert!(diff.contains(&format!("- {header}")), "{diff}");
}

/// A private function whose body needs a fact of its parameters writes it (decision 12742): the
/// index is R-EntryFact at its site, naming the function and the `requires` to write, which the
/// machine-applicable fix inserts before its body (tests/fixes.rs applies it), moving the
/// obligation to its callers.
#[test]
fn an_undeclared_entry_fact_names_the_requires_to_write() {
    let src = include_str!("surface/reject/R-entry-fact-undeclared.weir");
    let (code, _, err) = run("undeclared.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let want = "establish it with a dominating `if`, write `requires i < v.len` on `at` so its callers establish it, or call a checked form";
    assert!(err.contains(want), "{err}");
    let (_, json) = weir("undeclared.weir", src, &["check", "--format", "json"]);
    let fix = r#""title":"write `requires i < v.len` on `at`""#;
    assert!(json.contains(fix), "{json}");
    assert!(
        json.contains(r#""new_text":"requires i < v.len ""#),
        "{json}"
    );
}

/// The `requires` fixes compose (decision 12744): a method's names `self` as written, not its
/// elaborated receiver; a function needing two atoms gets one edit writing both, on its first
/// report, the second's a suggestion (an editor's fix-all and one fix at a time both end in a
/// checking program), and with one atom written the other extends that clause; a recursive
/// helper is offered the weaker atom its guard completes, as a suggestion.
#[test]
fn requires_fixes_compose_and_name_what_the_author_writes() {
    use weir::json::Json;
    let fixes = |name: &str, src: &str| {
        let (_, json, _) = run(name, src, &["check", "--format", "json"]);
        let doc = Json::parse(&json).expect("json");
        let mut out = Vec::new();
        let ds = doc.get("diagnostics").and_then(Json::as_arr);
        for d in ds.unwrap_or_default() {
            for f in d.get("fixes").and_then(Json::as_arr).unwrap_or_default() {
                let edits = f.get("edits").and_then(Json::as_arr).unwrap_or_default();
                let edit = edits.first().expect("an edit");
                let text = edit.get("new_text").and_then(Json::as_str).unwrap_or("");
                // A `requires` fix inserts: its edit's start is its end.
                if text.starts_with("requires ") || text.starts_with(", ") {
                    let l = edit.get("location").expect("location");
                    let at = |k| l.get(k).and_then(Json::as_i64);
                    let (start, end) = ((at("line"), at("col")), (at("end_line"), at("end_col")));
                    assert_eq!(start, end, "{json}");
                }
                let class = f.get("class").and_then(Json::as_str).unwrap_or("");
                out.push((class.to_string(), text.to_string()));
            }
        }
        out
    };
    let machine = |t: &str| ("machine-applicable".to_string(), t.to_string());
    let suggest = |t: &str| ("suggestion".to_string(), t.to_string());
    let method = include_str!("surface/reject/R-entry-fact-method-self.weir");
    assert_eq!(
        fixes("m.weir", method),
        [machine("requires self.head < 8 ")]
    );
    let two = include_str!("surface/reject/R-entry-fact-two-atoms.weir");
    assert_eq!(
        fixes("two.weir", two),
        [
            machine("requires lo <= hi, hi <= v.len "),
            suggest("requires hi <= v.len ")
        ]
    );
    let one = include_str!("surface/reject/R-entry-fact-extend-requires.weir");
    assert_eq!(fixes("one.weir", one), [machine(", hi <= v.len")]);
    let rec = include_str!("surface/reject/R-entry-fact-recursive-weaker.weir");
    let got = fixes("rec.weir", rec);
    assert!(got.contains(&suggest("requires i <= v.len ")), "{got:?}");
    // A local equal to a parameter's entry value names it; a parameter assigned or lent `&mut`
    // in the body, or a field of an `&mut` one a call may write, names no entry value: no fix.
    let copy = "fn at(v: &[u8], i: usize) -> u8 {\n    let j = i;\n    v[j]\n}\n\nfn main() -> u8 {\n    let a = [1u8, 2, 3, 4];\n    if 1 < a.len() { at(&a, 1) } else { 0 }\n}\n";
    assert_eq!(fixes("copy.weir", copy), [machine("requires i < v.len ")]);
    let written = "struct Cell {\n    i: usize,\n}\n\nfn bump(c: &mut Cell) {\n    c.i = 9;\n}\n\nfn moved(v: &[u8], i: usize) -> u8 {\n    i = i +% 1;\n    v[i]\n}\n\nfn through(v: &[u8], c: &mut Cell) -> u8 {\n    bump(c);\n    v[c.i]\n}\n\nfn lent(v: &[u8], c: Cell) -> u8 {\n    bump(&mut c);\n    v[c.i]\n}\n\nfn main() -> u8 {\n    let a = [1u8, 2, 3, 4];\n    let c = Cell { i: 1 };\n    moved(&a, 1) +% through(&a, &mut c) +% lent(&a, Cell { i: 1 })\n}\n";
    assert_eq!(fixes("written.weir", written), []);
    // A field assigned writes its parameter; another parameter's assignment writes none.
    let field = "struct Cell {\n    i: usize,\n}\n\nfn set(v: &[u8], c: Cell) -> u8 {\n    c.i = c.i +% 1;\n    v[c.i]\n}\n\nfn main() -> u8 {\n    let a = [1u8, 2, 3, 4];\n    set(&a, Cell { i: 1 })\n}\n";
    assert_eq!(fixes("field.weir", field), []);
    let other = "fn other(v: &[u8], i: usize, j: usize) -> u8 {\n    j = i;\n    v[j]\n}\n\nfn main() -> u8 {\n    let a = [1u8, 2, 3, 4];\n    if 1 < a.len() { other(&a, 1, 0) } else { 0 }\n}\n";
    assert_eq!(fixes("other.weir", other), [machine("requires i < v.len ")]);
    // A new clause goes before the header's `ensures`, a keyword only as a whole word.
    let before = include_str!("surface/reject/R-entry-fact-before-ensures.weir");
    assert_eq!(
        fixes("before.weir", before),
        [machine("requires x_ensures < v.len ")]
    );
    let (_, json, _) = run("before.weir", before, &["check", "--format", "json"]);
    let at = r#""line":3,"col":80,"end_line":3,"end_col":80"#;
    assert!(json.contains(at), "{json}");
}

/// A lockstep `for` without `Panic` whose lengths nothing proves equal is one error a source,
/// asking for the equality, not for one of the two bounds its lowering proves; the `requires` it
/// offers, where the checker names both lengths by parameters, makes the function check.
#[test]
fn unproved_lockstep_lengths_ask_for_their_equality() {
    use weir::json::Json;
    // Per diagnostic: its message, and its `requires` fix's class, text and `line:col`.
    type Found = Vec<(String, Option<(String, String, (usize, usize))>)>;
    let check = |src: &str| -> Found {
        let (_, json, _) = run("lockstep.weir", src, &["check", "--format", "json"]);
        let doc = Json::parse(&json).expect("json");
        let ds = doc.get("diagnostics").and_then(Json::as_arr);
        let errors = (ds.unwrap_or_default().iter())
            .filter(|d| d.get("severity").and_then(Json::as_str) == Some("error"));
        let str = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).expect("str").to_string();
        errors
            .map(|d| {
                let fixes = d.get("fixes").and_then(Json::as_arr).unwrap_or_default();
                assert!(fixes.len() <= 1, "{json}");
                let fix = fixes.first().map(|f| {
                    let edits = f.get("edits").and_then(Json::as_arr).expect("edits");
                    let at = edits[0].get("location").expect("location");
                    let n = |k| at.get(k).and_then(Json::as_i64).expect("int") as usize;
                    let place = (n("line"), n("col"));
                    (str(f, "class"), str(&edits[0], "new_text"), place)
                });
                (str(d, "message"), fix)
            })
            .collect()
    };
    let main = "\nfn main() {}\n";
    // The one error's fix, applied, leaves the function checking.
    let machine = "machine-applicable";
    let fixed = |f: &str, equal: &str, text: &str| {
        let src = format!("{f}{main}");
        let found = check(&src);
        let [(msg, Some((c, t, (line, col))))] = &found[..] else {
            panic!("{f}: {found:?}");
        };
        assert!(msg.contains("must be equal: "), "{msg}");
        assert!(msg.contains(&format!("proves `{equal}`; ")), "{msg}");
        assert!(!msg.contains("<="), "{msg}");
        assert_eq!((c.as_str(), t.as_str(), *line), (machine, text, 1), "{f}");
        let mut out = src.clone();
        out.insert_str(col - 1, t);
        assert_eq!(check(&out), [], "{out}");
    };
    let both = "a.len() == b.len()";
    let run_ab = "{ for _ in a, _ in b { event(\"x\") } }";
    let ab = "fn f(a: &[i32], b: &[i32])";
    let new = "requires a.len == b.len ";
    fixed(&format!("{ab} {run_ab}"), both, new);
    let half = format!("{ab} requires a.len() <= b.len() {run_ab}");
    fixed(&half, both, ", a.len == b.len");
    let clause = format!("fn f<T>(a: &[T], b: &[T]) where T: copy {run_ab}");
    fixed(&clause, both, new);
    let ensures = format!("{ab} -> usize ensures result <= 3 {{ {run_ab}; 2 }}");
    fixed(&ensures, both, new);
    let array = format!("fn f(a: &[i32; 2], b: &[i32]) {run_ab}");
    fixed(&array, both, "requires b.len == 2 ");
    let array = format!("fn f(a: &[i32], b: &[i32; 2]) {run_ab}");
    fixed(&array, both, "requires a.len == 2 ");
    let alias = format!("fn f(a: &[i32], c: &[i32]) {{ let b = c; {run_ab} }}");
    fixed(&alias, both, "requires a.len == c.len ");
    let by_value = "struct S: copy { xs: &[i32] }\nfn f(s: S, b: &[i32]) { for _ in s.xs, _ in b { event(\"x\") } }";
    let found = check(&format!("{by_value}{main}"));
    let [(_, Some((_, t, (2, _))))] = &found[..] else {
        panic!("{found:?}");
    };
    assert_eq!(t, "requires s.xs.len == b.len ");
    // A name bound in several scopes is the one the loop reads.
    let three = "fn f(a: &[i32], b: &[i32], c: &[i32])";
    let siblings = "{ { let d = b; for _ in a, _ in d { event(\"x\") } } { let d = c; for _ in d { event(\"y\") } } }";
    fixed(&format!("{three} {siblings}"), "a.len() == d.len()", new);
    let cycle = "{ { let d = b; let e = d; for _ in a, _ in e { event(\"x\") } } { let e = id(b); let d = e; for _ in d { event(\"y\") } } } fn id(x: &[i32]) -> &[i32] { x }";
    fixed(&format!("{ab} {cycle}"), "a.len() == e.len()", new);
    // Without the checker's word on which parameters' lengths these are, only the guard: one
    // bound known, a slice behind `&mut`, a parameter written, callers not in view.
    let unfixed = |f: &str, equal: &str| {
        let found = check(&format!("{f}{main}"));
        let [(msg, None)] = &found[..] else {
            panic!("{f}: {found:?}");
        };
        assert!(msg.contains(equal) && !msg.contains("requires"), "{msg}");
        assert!(msg.contains("run the loop under an `if`"), "{msg}");
    };
    let half = format!("{ab} requires b.len() <= a.len() {run_ab}");
    unfixed(&half, both);
    let written = "fn f(a: &[i32], out: &mut [i32]) { for x in a, y in &mut *out { *y = *x } }";
    unfixed(written, "`a.len() == out.len()`");
    unfixed(&format!("pub {ab} {run_ab}"), both);
    unfixed(&format!("{three} {{ loop {{ {run_ab}; a = c; }} }}"), both);
    // A closure's parameters are not the function's of the same names.
    let closure = format!(
        "{ab} {{ let g = |a: &[i32], b: &[i32]| {run_ab}; if b.len() == 3 {{ g(b, &[1i32, 2]) }} }}{main}"
    );
    for (msg, fix) in check(&closure) {
        assert!(msg.contains(both), "{msg}");
        assert_eq!(fix, None);
    }
    // Each later source is its own error, their atoms one edit.
    let src = format!("{three} {{ for _ in a, _ in b, _ in c {{ event(\"x\") }} }}{main}");
    let texts: Vec<_> = (check(&src).into_iter())
        .map(|(_, f)| f.map(|(c, t, _)| (c, t)))
        .collect();
    let some = |c: &str, t: &str| Some((c.to_string(), t.to_string()));
    let want = [
        some(machine, "requires a.len == b.len, a.len == c.len "),
        some("suggestion", "requires a.len == c.len "),
    ];
    assert_eq!(texts, want);
    // A call written as the source keeps its own failure, at the same place.
    let src = format!(
        "fn tail(b: &[i32], n: usize) -> &[i32] requires n <= b.len() {{ &b[n..] }}\nfn f(a: &[i32], b: &[i32], n: usize) {{ for _ in a, _ in tail(b, n) {{ event(\"x\") }} }}{main}"
    );
    let found = check(&src);
    let [(own, Some((_, atom, _))), (msg, None)] = &found[..] else {
        panic!("{found:?}");
    };
    assert!(own.contains("which requires `n <= b.len`"), "{own}");
    assert_eq!(atom, "requires n <= b.len ");
    assert!(msg.contains("a.len() == tail(b, n).len()"), "{msg}");
    // A copy of a row-generic function has no header where it is instantiated: only the
    // function's own report offers an edit.
    let src = format!(
        "use std::iter::{{Iterator}};\nfn drain<I: Iterator<Item = i32>>(it: I, a: &[i32], b: &[i32]) with I::E {{ {run_ab} for x in it {{ event(\"y\") }} }}\nfn main() {{ let xs = [1i32, 2]; drain((&xs).iter(), &xs, &xs); }}\n"
    );
    let lines: Vec<_> = (check(&src).into_iter())
        .filter_map(|(_, f)| f.map(|(_, t, (line, _))| (t, line)))
        .collect();
    assert_eq!(lines, [("requires a.len == b.len ".to_string(), 2)]);
}

/// `ensures result …` of an `Option` result is refused, and its message names the guard that
/// reaches the payload (R-EnsureFact clause 1; std-rough-edges.md E9's program).
#[test]
fn ensures_of_an_option_result_names_the_guard() {
    let src = "fn f(b: &[u8]) -> Option<usize> ensures result <= b.len {\n    if b.len() > 2 { Some(1) } else { None }\n}\nfn main() -> u8 { 0 }\n";
    let (code, _, err) = run("ensures_option.weir", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("`Some(x) => x < …`"), "{err}");
}

/// A `Write` handler answering the length of an `if`-picked view is told the rewrite std's
/// handlers use: compute the count, then slice by it (R-EnsureFact clause 7).
#[test]
fn ensures_on_a_picked_view_suggests_the_count_first() {
    let path = format!("{ROOT}/tests/surface/reject/R-ensures-write-picked-view.weir");
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("compute the count first and slice by it"),
        "{err}"
    );
}

/// A linear type's obligation is its module's (R-Linear clause 3, surface.md §11 "Linear
/// types"): a user file's `discard` of a `std::fs` `Writer`, and its `..` taking one apart, each
/// name the module and the consuming method; a type parameter's tells generic code what to do,
/// naming the parameter it discards, or the `T` an `Option<T>` may hold.
#[test]
fn discard_linear_outside_module_names_module_and_consumer() {
    let case = |n: &str| format!("{ROOT}/tests/surface/reject/{n}.weir");
    let path = case("R-discard-linear-std-writer");
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "`discard` abandons `w: Writer`, which only module `std::fs`, declaring it, may \
             discard (R-Linear clause 3); consume it with one of its methods `buffered`, `close`"
        ),
        "{err}"
    );
    assert!(
        err.contains(
            "pattern `Writer { … }` takes apart a linear `Writer` outside module `std::fs`, and \
             drops its private fields `fd`, `at`"
        ),
        "{err}"
    );
    let path = case("R-discard-linear-generic");
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
    assert_eq!(code, 1, "{err}");
    let tail = "and `T` may be any linear type, which only the module declaring it may discard \
                (R-Linear clause 3): hand the value on, or take a consumer `fn(T)` from the caller";
    assert_eq!(
        err,
        format!(
            "{path}:4:32: error[S-Name]: `discard` abandons `x: T`, {tail}\n\
             {path}:7:41: error[S-Name]: `discard` abandons the `T` that `o: Option<T>` may \
             hold, {tail}\n"
        )
    );
}

/// Outside the module declaring a struct with drop glue, binding its field by value names the
/// struct, its module and its consuming method (W-Move clause 3, surface.md §5 "Patterns"); a
/// field of a struct with no glue, read in place inside one whose glue keeps it whole, names
/// that glue instead of the inner struct's module.
#[test]
fn take_apart_refusal_names_the_struct_with_glue() {
    let case = |n: &str| format!("{ROOT}/tests/surface/reject/{n}.weir");
    let path = case("R-take-apart-glue-foreign");
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
    assert_eq!(code, 1, "{err}");
    let msg = "error[S-Match]: binding field `part` by value would take `Sealed` apart, which runs \
               no drop glue for it, and only module `vault::seal`, declaring it, may: match on a \
               borrow (`match &e`) to bind it, or consume it with its method `open`";
    assert_eq!(
        err,
        format!("{path}:5:18: {msg}\n{path}:12:18: {msg}\n{path}:19:23: {msg}\n")
    );
    let path = case("R-take-apart-glue-kept-nested");
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        format!(
            "{path}:6:32: error[S-Match]: binding field `t` by value would move it out of its \
             struct, whose drop glue keeps it whole: match on a borrow (`match &e`) to bind it\n"
        )
    );
}

/// The committed fixture `tests/cli/pkg/ensures`: module `lib::util` guards a payload of its own
/// enum, `ensures At(i) => i < b.len`, whose variant's Core name is mangled; the guard is
/// resolved as a pattern is, so `main.weir` indexes by the payload with no test.
#[test]
fn package_payload_guard_names_a_module_variant() {
    let dir = Path::new(ROOT).join("tests/cli/pkg/ensures");
    let (code, out, err) = weir_in(&dir, &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 114\ntrace: \n"),
        "{err}"
    );
}

/// The committed fixture `tests/cli/pkg/factconst`: module `lib::table`'s facts name constant
/// expressions (`i < WPS.len()`, `j < SIDE * 3 + 1` under a destructuring guard), which its
/// committed interface writes as their values (decision 11912), so `main.weir`, checked against
/// those headers, indexes by both payloads with no test.
#[test]
fn package_fact_constants_reach_a_dependent_as_values() {
    let dir = Path::new(ROOT).join("tests/cli/pkg/factconst");
    let iface = std::fs::read_to_string(dir.join("lib/table.iface")).expect("fixture");
    assert!(
        iface.contains("ensures Some(i) => i < 6\n") && iface.contains("__payload._1 < 7\n"),
        "{iface}"
    );
    let (code, out, err) = weir_in(&dir, &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 78\ntrace: \n"),
        "{err}"
    );
}

/// The `const` a fact's constant expression elaborates to is numbered in its file (surface.md
/// §10), and the interface writes its value, not its name (decision 11912): an edit adding one
/// before it leaves the entry unchanged, and a changed value is a changed entry.
#[test]
fn interface_writes_a_fact_constant_as_its_value() {
    let src = "const N: usize = 4;\npub fn get(i: usize) -> usize requires i < N * 2 ensures result < N + N { i }\nfn main() -> u8 { 0 }\n";
    let (code, out) = weir("iface-factconst.weir", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    let header = "pub fn get(i: usize) -> usize requires i < 8 ensures result < 8\n";
    assert!(out.contains(header), "{out}");
    let dir = Scratch::new("cli-factconst");
    let committed = dir.join("factconst.iface");
    std::fs::write(&committed, &out).expect("write iface");
    let path = committed.to_str().expect("utf-8 path");
    let before = src.replace(
        "pub fn get",
        "fn helper(i: usize) -> usize requires i < N * 3 { i }\npub fn get",
    );
    let (code, same) = weir(
        "iface-factconst.weir",
        &before,
        &["interface", "--check", path],
    );
    assert_eq!((code, same.as_str()), (0, "ok\n"));
    let changed = src.replace("const N: usize = 4;", "const N: usize = 5;");
    let (code, diff) = weir(
        "iface-factconst.weir",
        &changed,
        &["interface", "--check", path],
    );
    assert_eq!(code, 6, "{diff}");
    assert!(diff.contains(&format!("- {header}")), "{diff}");
}

/// A fact term's constant part prints as its operands, each with its own sign (decision
/// 11915), and only a name module scope cannot read, here a parameter, carries the note that
/// the constant part is read there: a private `const` does not.
#[test]
fn fact_constant_operands_print_with_their_signs() {
    let src = "const A: usize = 5;\nconst B: usize = 3;\nfn f(x: usize) -> usize requires x < 9 - A + B { x }\nfn main() -> usize { f(7) }\n";
    let (code, _, err) = run("fact-shown.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("`7usize < -A + B + 9`"), "{err}");
    let src = "use std::hash;\nconst N: usize = 3;\nfn g(a: usize, b: usize) -> usize requires b < a * N { b }\nfn h(x: u32) -> u32 requires x < hash::CRC32_TABLES[0][1] { x }\nfn main() -> usize { 0 }\n";
    let (code, _, err) = run("fact-hint.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let lines: Vec<&str> = err.lines().collect();
    assert_eq!(lines.len(), 2, "{err}");
    let hint = "`a` is not in scope; a fact term's constant part is read at module scope";
    assert!(lines[0].contains(hint), "{err}");
    assert!(lines[1].ends_with("`CRC32_TABLES` is private"), "{err}");
}

/// A parameter a fact's constant part writes is read only by the function whose fact writes it
/// (`Uses::spoken_in` takes the names spoken within the function's signature): `k`'s and `m`'s
/// own `a`, before and after `g`'s `a * N`, are still unused.
#[test]
fn a_name_a_fact_speaks_is_read_by_its_function_alone() {
    let src = "const N: usize = 3;\nfn k(a: usize) -> usize { 0 }\nfn g(a: usize, b: usize) -> usize requires b < a * N { b }\nfn m(a: usize) -> usize { 1 }\nfn main() -> usize { k(1) + g(1, 0) + m(2) }\n";
    let (code, _, err) = run("spoken.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let unused = "warning[S-UnusedVar]: unused variable `a`";
    let warned: Vec<&str> = (err.lines()).filter(|l| l.contains(unused)).collect();
    assert_eq!(warned.len(), 2, "{err}");
    assert!(warned[0].starts_with("spoken.weir:2:6:"), "{err}");
    assert!(warned[1].starts_with("spoken.weir:4:6:"), "{err}");
}

/// An `inside` bound component is part of the declaration `--check` compares (decision 1820):
/// dropping `nest`'s `inside(n)` is a difference.
#[test]
fn interface_check_compares_inside() {
    let src = FIXTURE.replace("[l: Lg inside(n)]", "[l: Lg]");
    assert_ne!(src, FIXTURE);
    let (code, out) = weir("iface-inside.w", &src, &["interface", "--check", IFACE]);
    assert_eq!(code, 6, "{out}");
    assert!(
        out.contains("-   bound l: Lg any inside(n)\n") && out.contains("+   bound l: Lg any\n"),
        "{out}"
    );
}

/// A callback run under a lock says so (`runs under a lock`, R-Envelope clause 8, decision
/// 3640), `--check` reads it back, a body that stops locking narrows the entry, and an entry
/// without it is below a body that locks, which fails.
#[test]
fn interface_check_orders_runs_under_a_lock() {
    let src = "pub fn crit[l: Lock](m: &Mutex[Int], f: fn(&mut Int) -> Int within edges {A}) -> Int { l.with_lock(m, f) }\nfn main[l: Lock]() -> Int { let m = mutex(1); crit[l](&m, |p: &mut Int| -> Int { *p }) }\n";
    let (code, iface) = weir("iface-lock.w", src, &["interface"]);
    assert_eq!(code, 0, "{iface}");
    let line = "  callback f: envelope edges {A}; handed to l; runs under a lock\n";
    assert!(iface.contains(line), "{iface}");
    let dir = Scratch::new("cli-lock");
    let committed = dir.join("lock.iface");
    std::fs::write(&committed, &iface).expect("write iface");
    let path = committed.to_str().expect("utf-8 path");
    let (code, out) = weir("iface-lock.w", src, &["interface", "--check", path]);
    assert_eq!((code, out.as_str()), (0, "ok\n"));
    // `l` stays used, by a lock around another closure, not around `f` (R-UnusedCap).
    let unlocked = src.replace(
        "l.with_lock(m, f)",
        "let y = l.with_lock(m, |p: &mut Int| -> Int { *p }); let x = 0; y +% f(&mut x)",
    );
    let (code, out) = weir(
        "iface-unlocked.w",
        &unlocked,
        &["interface", "--check", path],
    );
    assert_eq!(code, 0, "{out}");
    assert!(
        out.starts_with("ok\nnarrowable: ") && out.contains(&format!("- {line}")),
        "{out}"
    );
    let lost = dir.join("lost.iface");
    let text = iface.replace(line, "  callback f: envelope edges {A}; handed to l\n");
    std::fs::write(&lost, text).expect("write iface");
    let args = ["interface", "--check", lost.to_str().expect("utf-8 path")];
    let (code, out) = weir("iface-lock-wider.w", src, &args);
    assert_eq!(code, 6, "{out}");
    assert!(out.contains(&format!("+ {line}")), "{out}");
}

/// Bound components and summary facts the fixture has none of.
#[test]
fn interface_prints_bounds_and_loans() {
    let src = r#"effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int) for Rd shared { tail peek() { &self.n } tail bump() { event("bump") } }
pub fn look[e: Rd]() -> &Int { e.peek() }
pub fn quiet[c: Rd terminates]() -> Unit { c.bump() }
pub fn rowed[c: Rd row { Signal }]() -> Unit { c.bump() }
pub fn moveable[e: Rd portable]() -> Unit { e.bump() }
pub fn held[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn main() -> Int { with e = H(1) { quiet[e](); rowed[e](); moveable[e](); let r = look[e](); held[e](|| -> Unit { () }) +% *r } }
"#;
    let (code, out) = weir("iface-bounds.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    for line in [
        "  loan of e across calls of g\n",
        "  result borrows the state of e\n",
        "  bound e: Rd any portable\n",
        "  bound c: Rd any terminates\n",
        "  bound c: Rd any row {Signal}\n",
    ] {
        assert!(out.contains(line), "{line}in\n{out}");
    }
}

/// The `aborts` fact names the ops a body may abort through, not every aborting op it is
/// supplied with (decision 341): `undo` performs only the `tail` `log`, so it has none, and
/// a body edit that makes it query is an interface change.
#[test]
fn interface_prints_and_checks_aborts() {
    let src = r#"effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; }
handler Conn for Db { tail log(m: Str) { event(m) } fallible query(n: Int) { n } }
pub fn undo[db: Db]() -> Unit { db.log("undo") }
pub fn load[db: Db](n: Int) -> Int { db.log("load"); db.query(n) }
fn main() -> Int { with db = Conn { undo[db](); load[db](1) } }
"#;
    let (code, out) = weir("iface-aborts.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.matches("aborts:").count(), 1, "{out}");
    assert!(out.contains("  aborts: db.query\n"), "{out}");
    let dir = Scratch::new("cli-aborts");
    let iface = dir.join("aborts.iface");
    std::fs::write(&iface, &out).expect("write iface");
    let edited = src.replace(r#"{ db.log("undo") }"#, r#"{ db.query(0); }"#);
    let args = ["interface", "--check", iface.to_str().expect("utf-8 path")];
    let (code, out) = weir("iface-aborts-edit.w", &edited, &args);
    assert_eq!(code, 6, "{out}");
    assert!(out.contains("+   aborts: db.query\n"), "{out}");
}

#[test]
fn interface_exit_codes() {
    let (code, _) = weir("iface-bad.w", "fn main() -> Int { x }\n", &["interface"]);
    assert_eq!(code, 1, "diagnostics");
    let missing = &["interface", "--check", "/nonexistent/weir.iface"];
    let (code, _) = weir("iface-missing.w", FIXTURE, missing);
    assert_eq!(code, 2, "an unreadable artifact");
}

/// `weir interface --diff base.w cur.w` on those two texts: (exit code, stdout, stderr).
fn interface_diff(base: &str, cur: &str) -> (i32, String, String) {
    let dir = Scratch::new("cli-diff");
    std::fs::write(dir.join("base.w"), base).expect("write base");
    std::fs::write(dir.join("cur.w"), cur).expect("write program");
    let args = [
        "interface",
        "--format",
        "short",
        "--diff",
        "base.w",
        "cur.w",
    ];
    weir_in(dir.path(), &args)
}

/// `--diff` classes each item by what its callers can observe, worst first: a renamed `pub`
/// function is one removed and one added, a changed return type a signature, a declared bound
/// that lost a component and a handler's facts are in no order, `twice` calling its callback
/// last is below its base (R-Migrate pins nothing), a struct's fields are a declaration, and
/// `fill` writing another value moved nothing a caller reads. The three `pub` items and the two
/// structs `kill`'s header reaches, which a caller of the base may no longer check against,
/// make the change breaking, exit 6.
#[test]
fn interface_diff_classes_each_item() {
    let cur = FIXTURE
        .replace(
            r#"{ l.log("a"); f(); l.log("b") }"#,
            r#"{ l.log("a"); l.log("b"); f() }"#,
        )
        .replace("pub fn pause[", "pub fn wait[")
        .replace("-> Unit { destroy c }", "-> Int { destroy c; 0 }")
        .replace("[l: Lg inside(n)]", "[l: Lg]")
        .replace(
            r#"finally { let m = self.n; l.log("f") }"#,
            r#"finally { l.log("f") }"#,
        )
        .replace("{ x: Int }", "{ x: Int, y: Int }")
        .replace("P { x: 4 }", "P { x: 5, y: 0 }")
        .replace("P { x: 1 }", "P { x: 1, y: 0 }");
    let (code, out, err) = interface_diff(FIXTURE, &cur);
    let want = "\
removed   pub fn pause[l: Lg, io: Io]() -> Unit
signature pub fn kill<r: region>(c: Cache[r]) -> Int
  was pub fn kill<r: region>(c: Cache[r]) -> Unit
changed   handler Counter[l: Lg, al: Alloc] for St
  - finally reads fields n
changed   pub fn nest[l: Lg](n: &Int) -> Unit
  - bound l: Lg any inside(n)
  + bound l: Lg any
narrowed  pub fn twice[l: Lg](f: fn() -> Unit) -> Unit
  - callback f: envelope edges {A, S}; pinned: l not portable
  + callback f: envelope edges {A, S}
added     pub fn wait[l: Lg, io: Io]() -> Unit
decl      struct Cache
decl      struct P
body      pub fn fill<r: region>(a: &mut Arena[r]) -> Int
9 items differ from base.w
";
    assert_eq!((code, out.as_str()), (6, want), "{err}");
}

/// An effect's own `canon` handler is no item of the text: a program and its copy differ in
/// nothing, and a change of the effect is that declaration's and its handler's interface.
#[test]
fn interface_diff_of_a_canon_effect() {
    let base =
        "effect Mkr<S: destruct> { tail op mkr() -> S row { Alloc }; }\nfn main() -> Int { 1 }\n";
    let (code, out, err) = interface_diff(base, base);
    let same = "no item differs from base.w\n";
    assert_eq!((code, out.as_str()), (0, same), "{err}");
    let (_, out, err) = interface_diff(base, &base.replace("{ Alloc }", "{ Alloc, Free }"));
    assert!(out.starts_with("signature handler canon Mkr"), "{out}{err}");
    assert!(out.contains("\ndecl      effect Mkr\n"), "{out}{err}");
}

/// `--diff` reads the words of an item's text to find what a `pub` item reaches, each name
/// plain: a struct named as a built-in type, which source text writes `r#Group`, reaches no
/// private struct named `r`, and is shown under its own name.
#[test]
fn interface_diff_names_items_plainly() {
    let base = "\
use std::cmp::{Eq};
pub struct Group { x: Int }
struct r(Int);
impl Eq for Group { fn eq(&self, o: &Group) -> Bool { self.x == o.x } }
pub fn f(g: &Group) -> Int { let q = r(1); g.x +% q.0 }
fn main() -> Int { f(&Group { x: 1 }) }
";
    let dir = Scratch::new("cli-diff-plain");
    let widened =
        (base.replace("struct r(Int);", "struct r(Int, Int);")).replace("r(1)", "r(1, 2)");
    let without = base.replace("use std::cmp::{Eq};\n", "");
    let without: String = (without.split_inclusive('\n'))
        .filter(|l| !l.starts_with("impl"))
        .collect();
    for (name, text) in [("base", base), ("widened", &widened), ("without", &without)] {
        std::fs::write(dir.join(format!("{name}.weir")), text).expect("write program");
    }
    let diff = |a: &str, b: &str| {
        let args = ["interface", "--format", "short", "--diff", a, b];
        weir_in(dir.path(), &args)
    };
    let (code, out, err) = diff("base.weir", "widened.weir");
    assert!(
        code == 0 && out.contains("decl      struct r\n"),
        "{code} {out}{err}"
    );
    let (_, out, err) = diff("without.weir", "base.weir");
    assert!(
        out.contains("added     canon Eq<Group> = ") && !out.contains("r#"),
        "{out}{err}"
    );
}

/// The order is R-Interface's, read both ways: the base calling the callback last makes the
/// fixture's `twice` wider, which a caller may not survive (exit 6), while a private function
/// that performs less is narrowed and breaks nobody (exit 0).
#[test]
fn interface_diff_orders_a_summary_change() {
    let last = FIXTURE.replace(
        r#"{ l.log("a"); f(); l.log("b") }"#,
        r#"{ l.log("a"); l.log("b"); f() }"#,
    );
    let (code, out, err) = interface_diff(&last, FIXTURE);
    let want = "\
widened   pub fn twice[l: Lg](f: fn() -> Unit) -> Unit
  - callback f: envelope edges {A, S}
  + callback f: envelope edges {A, S}; pinned: l not portable
1 item differs from base.w
";
    assert_eq!((code, out.as_str()), (6, want), "{err}");
    let quiet = FIXTURE.replace(r#"{ l.log("h") }"#, "{ let p = P { x: 0 }; destroy[l] p }");
    let (code, out, err) = interface_diff(FIXTURE, &quiet);
    let want = "\
narrowed  fn helper[l: Lg]() -> Unit
  - scheduling point: l not quiet
1 item differs from base.w
";
    assert_eq!((code, out.as_str()), (0, want), "{err}");
}

/// Layout and comments are no difference; a base that is rejected is its diagnostics (exit 1)
/// and one that cannot be read exit 2, neither printing a comparison.
#[test]
fn interface_diff_exit_codes() {
    let laid_out = format!(
        "// moved\n{}",
        FIXTURE.replace("{ destroy c }", "{\n    destroy c\n}")
    );
    assert_ne!(laid_out.len(), FIXTURE.len() + "// moved\n".len());
    let (code, out, err) = interface_diff(FIXTURE, &laid_out);
    assert_eq!(
        (code, out.as_str()),
        (0, "no item differs from base.w\n"),
        "{err}"
    );
    let (code, out, err) = interface_diff("fn main() -> Int { x }\n", FIXTURE);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.ends_with("weir: the base program base.w is rejected\n") && err.contains("W-Name"),
        "{err}"
    );
    let missing = &["interface", "--diff", "/nonexistent/base.w"];
    let (code, out, _) = run("diff-missing.w", FIXTURE, missing);
    assert_eq!((code, out.as_str()), (2, ""));
}

/// A `pub fn` that starts using a capability it declared `reserve` changes nothing its callers
/// see: the base's entry carried the facts a use adds (R-UnusedCap clause 6), so `--diff` finds
/// only its body changed, though the header no longer prints `reserve`, while the same use of a
/// capability the base did not declare at all is a new signature.
#[test]
fn interface_diff_reserved_capability_coming_into_use_is_same() {
    let used = r#"pub fn pause[l: Lg, io: Io migrates]() -> Unit { l.log("p"); io.readable() }"#;
    assert!(FIXTURE.contains(used));
    let reserved = FIXTURE.replace(
        used,
        r#"pub fn pause[l: Lg, reserve io: Io migrates]() -> Unit { l.log("p") }"#,
    );
    let (code, out, err) = interface_diff(&reserved, FIXTURE);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "body      pub fn pause[l: Lg, io: Io]() -> Unit\n1 item differs from base.w\n"
        ),
        "{err}"
    );
    let absent = FIXTURE.replace(used, r#"pub fn pause[l: Lg]() -> Unit { l.log("p") }"#);
    let (code, out, err) = interface_diff(&absent, FIXTURE);
    assert_eq!(code, 6, "{out}{err}");
    assert!(
        out.starts_with("signature pub fn pause[l: Lg, io: Io]"),
        "{out}"
    );
}

/// `--since <rev>` is `--diff` against the file as a revision of its repository has it, read
/// from that revision's tree in the cache, and `--blame <item>` walks the commits that changed
/// the program's files back to the newest one that moved the item's interface: a commit that
/// only edits a body or another file is passed over, an item no commit moved was added by the
/// oldest, and an uncommitted move is the working tree's.
#[test]
fn interface_since_and_blame_read_the_repository() {
    let dir = Scratch::new("cli-blame");
    let (repo, home) = (dir.join("repo"), dir.join("cache"));
    std::fs::create_dir_all(repo.join("src")).expect("mkdir");
    let file = repo.join("src/interface.w");
    let last = FIXTURE.replace(
        r#"{ l.log("a"); f(); l.log("b") }"#,
        r#"{ l.log("a"); l.log("b"); f() }"#,
    );
    std::fs::write(&file, &last).expect("write");
    let first = commit_all(&repo, "twice calls its callback last");
    std::fs::write(&file, last.replace("P { x: 4 }", "P { x: 5 }")).expect("write");
    commit_all(&repo, "fill writes five");
    let logged = FIXTURE.replace("P { x: 4 }", "P { x: 5 }");
    std::fs::write(&file, &logged).expect("write");
    let widening = commit_all(&repo, "twice logs after the callback");
    std::fs::write(repo.join("NOTES"), "another file\n").expect("write");
    commit_all(&repo, "notes");
    let weir = |args: &[&str]| weir_home(&repo, &home, args);
    let twice = "\
widened   pub fn twice[l: Lg](f: fn() -> Unit) -> Unit
  - callback f: envelope edges {A, S}
  + callback f: envelope edges {A, S}; pinned: l not portable
";
    let fill = "pub fn fill<r: region>(a: &mut Arena[r]) -> Int\n";

    let (code, out, err) = weir(&["interface", "--since", &first, "src/interface.w"]);
    let want = format!("{twice}body      {fill}2 items differ from {first}\n");
    assert_eq!((code, out.as_str()), (6, want.as_str()), "{err}");
    let (code, out, err) = weir(&["interface", "--since", "HEAD~1", "src/interface.w"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "no item differs from HEAD~1\n"),
        "{err}"
    );

    // `in <short id> <date> <author>: <subject>`, the id a prefix of the commit's.
    let blamed = |item: &str, moved: &str, commit: &str, subject: &str| {
        let (code, out, err) = weir(&["interface", "--blame", item, "src/interface.w"]);
        assert_eq!(code, 0, "{err}");
        let line = out.strip_prefix(moved).expect(&out);
        let id = line.strip_prefix("in ").and_then(|l| l.split(' ').next());
        assert!(id.is_some_and(|id| commit.starts_with(id)), "{out}");
        assert!(
            line.ends_with(&format!(" 2026-11-07 weir: {subject}\n")),
            "{out}"
        );
    };
    blamed("twice", twice, &widening, "twice logs after the callback");
    blamed(
        "fill",
        &format!("added     {fill}"),
        &first,
        "twice calls its callback last",
    );
    std::fs::write(&file, logged.replace("[l: Lg inside(n)]", "[l: Lg]")).expect("write");
    let (code, out, err) = weir(&["interface", "--blame", "nest", "src/interface.w"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.starts_with("changed   pub fn nest[l: Lg](n: &Int) -> Unit\n")
            && out.ends_with("\nin the working tree, not committed\n"),
        "{out}"
    );

    let (code, out, err) = weir(&["interface", "--since", "nope", "src/interface.w"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert!(err.contains("`nope` names no commit of "), "{err}");
    let (code, out, err) = weir(&["interface", "--blame", "nope", "src/interface.w"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert!(err.contains("no item `nope` with an interface"), "{err}");
    // A file in no repository has no revision to read.
    let loose = Scratch::new("cli-blame-loose");
    std::fs::write(loose.join("x.w"), FIXTURE).expect("write");
    let (code, _, err) = weir_home(
        loose.path(),
        &home,
        &["interface", "--since", "HEAD", "x.w"],
    );
    assert_eq!(code, 2, "{err}");
}

/// What a dependent's `weir check` does against a revision of the package it depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dependent {
    Checks,
    Fails,
}

/// A module takes the address of a C function that another, read by its `.iface`, links: `fn_addr`
/// names it by its symbol alone.
#[test]
fn fn_addr_reaches_an_extern_of_a_module_read_by_its_interface() {
    let dir = Scratch::new("cli-fn-addr");
    let takes = "use std::raw::{fn_addr};\nuse links::{c_pid};\n\n\
                 pub fn at() -> Ptr<u8> in foreign {\n    fn_addr(c_pid)\n}\n";
    for (file, text) in [
        ("weir.pkg", "package lib\nunsafe links\n"),
        (
            "links.weir",
            "pub extern \"C\" fn c_pid() -> i32 with {block} link \"getpid\";\n",
        ),
        ("takes.weir", takes),
    ] {
        std::fs::write(dir.join(file), text).expect("write");
    }
    let (code, _, err) = weir_in(dir.path(), &["interface", "--bless", "--lib", "takes.weir"]);
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = weir_in(dir.path(), &["check", "--lib", "takes.weir"]);
    assert_eq!(code, 0, "{err}");
}

/// A change to a package `lib` and a dependent `app` that uses it: what `weir interface --since`
/// is judged against. Each version's files are `lib.weir` and any other module, with
/// `weir.pkg` `package lib` unless the list holds one.
struct Release {
    v1: &'static [(&'static str, &'static str)],
    v2: &'static [(&'static str, &'static str)],
    /// `app`'s `main.weir`.
    app: &'static str,
    /// What follows `dep lib path ../lib<n>` on `app`'s `dep` line.
    dep: &'static str,
    /// What `app` does against `v2`; it checks against `v1`.
    against_v2: Dependent,
    /// The last line `--since <v1>` prints at `v2`.
    verdict: String,
}

/// The verdict's oracle: builds `lib` at each revision (blessed, committed in one repository
/// and copied apart as a path dependency) and `app` against each copy, then asserts the last
/// line and exit of `--since`, that `app` checks against the first revision and does what
/// `release` says against the second, and that a dependent that fails is one the verdict says
/// breaks, or whose `const` it says runs a new body.
fn release_oracle(name: &str, release: &Release) {
    let dir = Scratch::new(&format!("cli-release-{name}"));
    let (repo, home) = (dir.join("repo"), dir.join("cache"));
    std::fs::create_dir_all(&repo).expect("mkdir");
    let mut revs = Vec::new();
    for (n, files) in [(1, release.v1), (2, release.v2)] {
        let lib = dir.join(format!("lib{n}"));
        std::fs::create_dir_all(&lib).expect("mkdir");
        std::fs::write(lib.join("weir.pkg"), "package lib\n").expect("write");
        for (file, text) in files {
            std::fs::write(lib.join(file), text).expect("write");
        }
        for (file, _) in files.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let (code, _, err) = weir_in(&lib, &["interface", "--bless", file]);
            assert_eq!(code, 0, "{name}: bless {file} at v{n}: {err}");
        }
        for e in std::fs::read_dir(&repo)
            .expect("read repo")
            .map(|e| e.expect("entry"))
        {
            if e.file_name() != ".git" {
                std::fs::remove_file(e.path()).expect("remove");
            }
        }
        for e in std::fs::read_dir(&lib)
            .expect("read lib")
            .map(|e| e.expect("entry"))
        {
            std::fs::copy(e.path(), repo.join(e.file_name())).expect("copy");
        }
        revs.push(commit_all(&repo, &format!("v{n}")));
        let app = dir.join(format!("app{n}"));
        std::fs::create_dir_all(&app).expect("mkdir");
        std::fs::write(app.join("main.weir"), release.app).expect("write");
        let manifest = format!("package app\ndep lib path ../lib{n}{}\n", release.dep);
        std::fs::write(app.join("weir.pkg"), manifest).expect("write");
    }
    let (code, out, err) = weir_home(
        &repo,
        &home,
        &["interface", "--since", &revs[0], "lib.weir"],
    );
    let breaking = release.verdict.contains(": breaking (");
    assert_eq!(
        (code, out.lines().last()),
        (if breaking { 6 } else { 0 }, Some(release.verdict.as_str())),
        "{name}: {out}{err}"
    );
    for (n, want) in [(1, Dependent::Checks), (2, release.against_v2)] {
        let (code, _, err) = weir_in(&dir.join(format!("app{n}")), &["check", "main.weir"]);
        let got = match code {
            0 => Dependent::Checks,
            1 => Dependent::Fails,
            c => panic!("{name}: the dependent against v{n} exits {c}: {err}"),
        };
        assert_eq!(got, want, "{name}: the dependent against v{n}: {err}");
    }
    let flagged = breaking || release.verdict.contains(" runs its new body");
    assert!(
        release.against_v2 == Dependent::Checks || flagged,
        "{name}: a dependent fails and the verdict does not say why"
    );
    // A `ceiling` item lists what it names that the base's `pub fn`s did not.
    let ceilings = out.lines().filter(|l| l.starts_with("ceiling "));
    let named = out
        .matches(", which no `pub fn` of the base names\n")
        .count();
    assert_eq!(ceilings.count(), named, "{name}: {out}");
}

const MAJOR: &str = "a minor release before 1.0, a major one from 1.0";
const MINOR: &str = "a patch release before 1.0, a minor one from 1.0";

/// Each change a dependent's check fails on is breaking, exit 6: a `pub fn` renamed; a type,
/// effect, handler or field made private; a `pub fn` naming an effect no `pub fn` named, against
/// a ceiling; a blanket impl overlapping the dependent's own; a first `unsafe` grant; a rename
/// in a module the entry does not load; a `pub handler`'s answer; a type reached only through
/// another (reach runs to a fixpoint); an impl at a `pub` type, though one at the prelude's
/// `Option` of a private type is not counted.
#[test]
fn interface_since_flags_what_breaks_a_dependent() {
    let cases = [
        (
            "rename",
            Release {
                v1: &[("lib.weir", "pub fn one() -> Int { 1 }\n")],
                v2: &[("lib.weir", "pub fn uno() -> Int { 1 }\n")],
                app: "use lib::lib::{one};\nfn main() -> Int { one() }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: removed `lib::lib::one`): {MAJOR}"
                ),
            },
        ),
        (
            "tvis",
            Release {
                v1: &[(
                    "lib.weir",
                    "pub struct Point: copy { pub x: Int }\npub fn zero() -> Int { 0 }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "struct Point: copy { pub x: Int }\npub fn zero() -> Int { 0 }\n",
                )],
                app: "use lib::lib::{Point};\nfn main() -> Int { let p = Point { x: 1 }; p.x }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: removed `struct lib::lib::Point`): {MAJOR}"
                ),
            },
        ),
        (
            "evis",
            Release {
                v1: &[(
                    "lib.weir",
                    "pub effect Log { tail fn log(n: Int); }\npub handler Quiet for Log { tail fn log(n) { } }\npub fn zero() -> Int { 0 }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "effect Log { tail fn log(n: Int); }\nhandler Quiet for Log { tail fn log(n) { } }\npub fn zero() -> Int { 0 }\n",
                )],
                app: "use lib::lib::{Log, Quiet};\nfn f() with Log { log(1) }\nfn main() -> Int { with Quiet { f() }; 0 }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (2 items: removed `effect lib::lib::Log`, removed `lib::lib::Quiet`): {MAJOR}"
                ),
            },
        ),
        (
            "fvis",
            Release {
                v1: &[(
                    "lib.weir",
                    "pub struct Point: copy { pub x: Int }\npub fn zero() -> Point { Point { x: 0 } }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "pub struct Point: copy { x: Int }\npub fn zero() -> Point { Point { x: 0 } }\n",
                )],
                app: "use lib::lib::{Point, zero};\nfn main() -> Int { let p = zero(); p.x }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: decl `struct lib::lib::Point`): {MAJOR}"
                ),
            },
        ),
        (
            "ceil",
            Release {
                v1: &[("lib.weir", "pub fn zero() -> Int { 0 }\n")],
                v2: &[(
                    "lib.weir",
                    "pub fn zero() -> Int { 0 }\npub fn say() with Stdout { Stdout.write(\"hi\"); }\n",
                )],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: " with { Panic }",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: ceiling `lib::lib::say`): {MAJOR}; a dependent's ceiling must admit `Stdout`"
                ),
            },
        ),
        (
            "blanket",
            Release {
                v1: &[(
                    "lib.weir",
                    "pub trait Show {\n    fn show(&self) -> Int;\n}\npub fn zero() -> Int { 0 }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "pub trait Show {\n    fn show(&self) -> Int;\n}\nimpl<T: copy> Show for T {\n    fn show(&self) -> Int { 0 }\n}\npub fn zero() -> Int { 0 }\n",
                )],
                app: "use lib::lib::{Show};\nstruct D: copy { x: Int }\nimpl Show for D {\n    fn show(&self) -> Int { self.x }\n}\nfn main() -> Int { let d = D { x: 1 }; d.show() }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: blanket `canon<T: copy> lib::lib::Show<T>`): {MAJOR}"
                ),
            },
        ),
        (
            "uns",
            Release {
                v1: &[
                    (
                        "lib.weir",
                        "use fast;\npub fn zero() -> Int { fast::one() -% 1 }\n",
                    ),
                    ("fast.weir", "pub fn one() -> Int { 1 }\n"),
                ],
                v2: &[
                    ("weir.pkg", "package lib\nunsafe fast\n"),
                    (
                        "lib.weir",
                        "use fast;\npub fn zero() -> Int { fast::one() -% 1 }\n",
                    ),
                    ("fast.weir", "pub fn one() -> Int { unsafe { 1 } }\n"),
                ],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: grant `weir.pkg`): {MAJOR}"
                ),
            },
        ),
        (
            "mod",
            Release {
                v1: &[
                    ("lib.weir", "pub fn zero() -> Int { 0 }\n"),
                    ("util.weir", "pub fn one() -> Int { 1 }\n"),
                ],
                v2: &[
                    ("lib.weir", "pub fn zero() -> Int { 0 }\n"),
                    ("util.weir", "pub fn uno() -> Int { 1 }\n"),
                ],
                app: "use lib::util::{one};\nfn main() -> Int { one() }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: removed `lib::util::one`): {MAJOR}"
                ),
            },
        ),
        (
            "answer",
            Release {
                v1: &[(
                    "lib.weir",
                    "pub effect Log { raise fn log(n: Int); }\npub handler Quiet for Log { raise fn log(n) { () } }\npub fn zero() -> Int { 0 }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "pub effect Log { raise fn log(n: Int); }\npub handler Quiet for Log -> Int { raise fn log(n) { n } }\npub fn zero() -> Int { 0 }\n",
                )],
                app: "use lib::lib::{Log, Quiet};\nfn f() with Log { log(1) }\nfn main() -> Int { let u: Unit = with Quiet { f() }; 0 }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: changed `lib::lib::Quiet`): {MAJOR}"
                ),
            },
        ),
        (
            "late",
            Release {
                v1: &[(
                    "lib.weir",
                    "struct A: copy { pub x: Int }\nstruct B: copy { pub a: A }\npub fn mk() -> B { B { a: A { x: 1 } } }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "struct A: copy { pub x: Bool }\nstruct B: copy { pub a: A }\npub fn mk() -> B { B { a: A { x: true } } }\n",
                )],
                app: "use lib::lib::{mk};\nfn main() -> Int { mk().a.x }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: decl `struct lib::lib::A`): {MAJOR}"
                ),
            },
        ),
        (
            "impl",
            Release {
                v1: &[(
                    "lib.weir",
                    "pub trait Show {\n    fn show(&self) -> Int;\n}\npub struct Pub: copy { pub x: Int }\nstruct Priv: copy { x: Int }\nimpl Show for Pub {\n    fn show(&self) -> Int { self.x }\n}\nimpl Show for Option<Priv> {\n    fn show(&self) -> Int { 3 }\n}\npub fn none() -> Option<Int> { None }\n",
                )],
                v2: &[(
                    "lib.weir",
                    "pub trait Show {\n    fn show(&self) -> Int;\n}\npub struct Pub: copy { pub x: Int }\nstruct Priv: copy { x: Int }\npub fn none() -> Option<Int> { None }\n",
                )],
                app: "use lib::lib::{Pub, Show};\nfn main() -> Int { let p = Pub { x: 1 }; p.show() }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (2 items: removed `canon lib::lib::Show<lib::lib::Pub>`, removed `impl Show for lib::lib::Pub`): {MAJOR}"
                ),
            },
        ),
        (
            "foreign",
            Release {
                v1: &[
                    ("weir.pkg", "package lib\nunsafe lib\n"),
                    (
                        "lib.weir",
                        "pub effect Desc {\n    fn close(fd: i32) -> i32;\n}\nextern \"C\" fn c_close(fd: i32) -> i32 with {block} link \"close\";\nhandler DescLib: link for Desc {\n    fn close(fd: i32) { c_close(fd) }\n}\nhandler DescSim: model for Desc {\n    fn close(fd: i32) { 0i32 }\n}\npub fn zero() -> Int { 0 }\n",
                    ),
                ],
                v2: &[
                    ("weir.pkg", "package lib\nunsafe lib\n"),
                    (
                        "lib.weir",
                        "pub effect Desc {\n    fn close(fd: i32) -> i32;\n}\nextern \"C\" fn c_close(fd: i32) -> i32 with {block} link \"close\";\nhandler DescLib: link for Desc {\n    fn close(fd: i32) { c_close(fd) }\n}\nhandler DescSim: model for Desc {\n    fn close(fd: i32) { 0i32 }\n}\npub fn zero() -> Int { 0 }\npub fn shut(fd: i32) -> i32 with Desc { close(fd) }\n",
                    ),
                ],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: " unsafe with { Panic }",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: ceiling `lib::lib::shut`): {MAJOR}; a dependent's ceiling must admit `lib::lib::Desc`"
                ),
            },
        ),
        (
            "unmark",
            Release {
                v1: &[("lib.weir", "pub const fn three() -> usize { 3 }\n")],
                v2: &[("lib.weir", "pub fn three() -> usize { 3 }\n")],
                app: "use lib::lib::{three};\nconst N: usize = three();\nfn main() -> usize { N }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: format!(
                    "compatibility of package `lib`: breaking (1 item: signature `lib::lib::three`): {MAJOR}"
                ),
            },
        ),
    ];
    for (name, release) in &cases {
        release_oracle(name, release);
    }
}

/// What breaks no dependent is not breaking, exit 0: a `pub fn` added, or made `pub` with a
/// struct, is additive; a body that no `const` can run and a private struct removed are internal.
#[test]
fn interface_since_passes_what_no_dependent_sees() {
    let cases = [
        (
            "added",
            Release {
                v1: &[("lib.weir", "pub fn zero() -> Int { 0 }\n")],
                v2: &[("lib.weir", "pub fn zero() -> Int { 0 }\npub fn two() -> Int { 2 }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: format!("compatibility of package `lib`: additive (1 item: added `lib::lib::two`): {MINOR}"),
            },
        ),
        (
            "own",
            Release {
                v1: &[("lib.weir", "pub fn zero() -> Int { 0 }\n")],
                v2: &[("lib.weir", "pub effect Log { tail fn log(n: Int); }\npub handler Quiet for Log { tail fn log(n) { } }\npub fn note() with Log { log(1) }\npub fn zero() -> Int { 0 }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: " with { Panic }",
                against_v2: Dependent::Checks,
                verdict: format!("compatibility of package `lib`: additive (3 items: added `effect lib::lib::Log`, added `lib::lib::Quiet`, added `lib::lib::note`): {MINOR}"),
            },
        ),
        (
            "impl",
            Release {
                v1: &[("lib.weir", "pub trait Show {\n    fn show(&self) -> Int;\n}\npub fn zero() -> Int { 0 }\n")],
                v2: &[("lib.weir", "pub trait Show {\n    fn show(&self) -> Int;\n}\npub struct P: copy { pub x: Int }\nimpl Show for P {\n    fn show(&self) -> Int { self.x }\n}\npub fn zero() -> Int { 0 }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: format!("compatibility of package `lib`: additive (3 items: added `canon lib::lib::Show<lib::lib::P>`, added `impl Show for lib::lib::P`, added `struct lib::lib::P`): {MINOR}"),
            },
        ),
        (
            "private-blanket",
            Release {
                v1: &[("lib.weir", "trait Show {\n    fn show(&self) -> Int;\n}\npub fn zero() -> Int { 0 }\n")],
                v2: &[("lib.weir", "trait Show {\n    fn show(&self) -> Int;\n}\nimpl<T: copy> Show for T {\n    fn show(&self) -> Int { 0 }\n}\npub fn zero() -> Int { 0 }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: "compatibility of package `lib`: internal (2 items: blanket `canon<T: copy> lib::lib::Show<T>`, added `impl Show for T`): a patch release".to_string(),
            },
        ),
        (
            "mkpub",
            Release {
                v1: &[("lib.weir", "fn one() -> Int { 1 }\nstruct P: copy { pub x: Int }\npub fn zero() -> Int { one() -% 1 }\n")],
                v2: &[("lib.weir", "pub fn one() -> Int { 1 }\npub struct P: copy { pub x: Int }\npub fn zero() -> Int { one() -% 1 }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: format!("compatibility of package `lib`: additive (2 items: added `lib::lib::one`, added `struct lib::lib::P`): {MINOR}"),
            },
        ),
        (
            "body",
            Release {
                v1: &[("lib.weir", "pub fn zero() -> Int { 0 }\npub fn say() with Stdout { Stdout.write(\"hi\"); }\n")],
                v2: &[("lib.weir", "pub fn zero() -> Int { 0 }\nfn hello() with Stderr { Stderr.write(\"x\"); }\npub fn say() with Stdout { Stdout.write(\"ho\"); }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: "compatibility of package `lib`: internal (2 items: added `lib::lib::hello`, body `lib::lib::say`): a patch release".to_string(),
            },
        ),
        (
            "private",
            Release {
                v1: &[("lib.weir", "struct Point: copy { pub x: Int }\npub fn zero() -> Int { 0 }\n")],
                v2: &[("lib.weir", "pub fn zero() -> Int { 0 }\n")],
                app: "use lib::lib::{zero};\nfn main() -> Int { zero() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: "compatibility of package `lib`: internal (1 item: removed `struct lib::lib::Point`): a patch release".to_string(),
            },
        ),
        (
            "mark",
            Release {
                v1: &[("lib.weir", "pub fn three() -> usize { 3 }\n")],
                v2: &[("lib.weir", "pub const fn three() -> usize { 3 }\n")],
                app: "use lib::lib::{three};\nfn main() -> usize { three() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: format!("compatibility of package `lib`: additive (1 item: narrowed `lib::lib::three`): {MINOR}"),
            },
        ),
        (
            "unmarked-body",
            Release {
                v1: &[("lib.weir", "pub fn three() -> usize { 3 }\n")],
                v2: &[("lib.weir", "pub fn three() -> usize { 4 }\n")],
                app: "use lib::lib::{three};\nfn main() -> usize { three() }\n",
                dep: "",
                against_v2: Dependent::Checks,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::three`): a patch release".to_string(),
            },
        ),
    ];
    for (name, release) in &cases {
        release_oracle(name, release);
    }
}

/// A body a dependent's `const` runs, that of a `pub const fn` or of what it reaches, is named
/// after the verdict, which stays what the items give: a `const` array length that moves, and
/// a `const` whose evaluation now halts. The reach is the check's: through the package's own
/// impl (`via_canon`) and own `const` (`via_const`); and an impl, handler or drop glue another
/// package's `const` runs unmarked (`impl`, `assoc`, `handler`, `drop`) is named by its `canon`
/// declaration, handler or struct.
#[test]
fn interface_since_names_what_a_dependent_const_runs() {
    let cases = [
        (
            "cfn",
            Release {
                v1: &[("lib.weir", "pub const fn three() -> usize { 3 }\n")],
                v2: &[("lib.weir", "pub const fn three() -> usize { 4 }\n")],
                app: "use lib::lib::{three};\nconst N: usize = three();\nfn main() -> Int { let a: [Int; N] = [1, 2, 3]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::three`): a patch release; a dependent's `const` evaluating `lib::lib::three` runs its new body".to_string(),
            },
        ),
        (
            "cfn2",
            Release {
                v1: &[("lib.weir", "fn half_of(x: Int) -> Int with Panic { x / 2 }\npub const fn half(x: Int) -> Int with Panic { half_of(x) }\n")],
                v2: &[("lib.weir", "fn half_of(x: Int) -> Int with Panic { if x > 1 { x / 2 } else { 1 / (x - x) } }\npub const fn half(x: Int) -> Int with Panic { half_of(x) }\n")],
                app: "use lib::lib::{half};\nconst H: Int = half(1);\nfn main() -> Int { H }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::half_of`): a patch release; a dependent's `const` evaluating `lib::lib::half` runs its new body".to_string(),
            },
        ),
        (
            "via_canon",
            Release {
                v1: &[("lib.weir", "fn g() -> usize { 3 }\npub struct K { pub x: usize }\npub trait Run { fn run(&self) -> usize; }\nimpl Run for K { fn run(&self) -> usize { g() } }\npub const fn call(k: K) -> usize { k.run() }\n")],
                v2: &[("lib.weir", "fn g() -> usize { 4 }\npub struct K { pub x: usize }\npub trait Run { fn run(&self) -> usize; }\nimpl Run for K { fn run(&self) -> usize { g() } }\npub const fn call(k: K) -> usize { k.run() }\n")],
                app: "use lib::lib::{K, call};\nconst N: usize = call(K { x: 1 });\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::g`): a patch release; a dependent's `const` evaluating `canon lib::lib::Run<lib::lib::K>`, `lib::lib::call` runs its new body".to_string(),
            },
        ),
        (
            "via_const",
            Release {
                v1: &[("lib.weir", "fn g() -> usize { 3 }\nconst C: usize = g();\npub const fn f() -> usize { C }\n")],
                v2: &[("lib.weir", "fn g() -> usize { 4 }\nconst C: usize = g();\npub const fn f() -> usize { C }\n")],
                app: "use lib::lib::{f};\nconst N: usize = f();\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (2 items: signature `lib::lib::C`, body `lib::lib::g`): a patch release; a dependent's `const` evaluating `lib::lib::f` runs its new body".to_string(),
            },
        ),
        (
            "impl",
            Release {
                v1: &[("lib.weir", "pub fn g() -> usize { 3 }\npub struct K { pub x: usize }\npub trait Run { fn run(&self) -> usize; }\nimpl Run for K { fn run(&self) -> usize { g() } }\n")],
                v2: &[("lib.weir", "pub fn g() -> usize { 4 }\npub struct K { pub x: usize }\npub trait Run { fn run(&self) -> usize; }\nimpl Run for K { fn run(&self) -> usize { g() } }\n")],
                app: "use lib::lib::{K, Run};\nconst N: usize = K { x: 1 }.run();\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::g`): a patch release; a dependent's `const` evaluating `canon lib::lib::Run<lib::lib::K>` runs its new body".to_string(),
            },
        ),
        (
            "handler",
            Release {
                v1: &[("lib.weir", "fn hidden() -> usize { 3 }\npub effect Get { fn get() -> usize; }\npub handler H for Get { fn get() { hidden() } }\n")],
                v2: &[("lib.weir", "fn hidden() -> usize { 4 }\npub effect Get { fn get() -> usize; }\npub handler H for Get { fn get() { hidden() } }\n")],
                app: "use lib::lib::{Get, H};\nconst N: usize = with H { Get.get() };\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::hidden`): a patch release; a dependent's `const` evaluating `lib::lib::H` runs its new body".to_string(),
            },
        ),
        (
            "handler_pub_callee",
            Release {
                v1: &[("lib.weir", "pub fn hidden() -> usize { 3 }\npub effect Get { fn get() -> usize; }\npub handler H for Get { fn get() { hidden() } }\n")],
                v2: &[("lib.weir", "pub fn hidden() -> usize { 4 }\npub effect Get { fn get() -> usize; }\npub handler H for Get { fn get() { hidden() } }\n")],
                app: "use lib::lib::{Get, H};\nconst N: usize = with H { Get.get() };\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::hidden`): a patch release; a dependent's `const` evaluating `lib::lib::H` runs its new body".to_string(),
            },
        ),
        (
            "drop",
            Release {
                v1: &[("lib.weir", "fn spin(n: usize) -> usize { let i = 0; while i < n { i = i +% 1; } i }\nfn amount() -> usize { 3 }\npub struct G { pub x: usize } drop { let _ = spin(amount()); () }\n")],
                v2: &[("lib.weir", "fn spin(n: usize) -> usize { let i = 0; while i < n { i = i +% 1; } i }\nfn amount() -> usize { 100000000 }\npub struct G { pub x: usize } drop { let _ = spin(amount()); () }\n")],
                app: "use lib::lib::{G};\nconst N: usize = { let g = G { x: 3 }; g.x };\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::amount`): a patch release; a dependent's `const` evaluating `drop lib::lib::G` runs its new body".to_string(),
            },
        ),
        (
            "assoc",
            Release {
                v1: &[("lib.weir", "fn hidden() -> usize { 3 }\npub trait Shape { const SIDES: usize; }\npub struct Tri {}\nimpl Shape for Tri { const SIDES: usize = hidden(); }\n")],
                v2: &[("lib.weir", "fn hidden() -> usize { 4 }\npub trait Shape { const SIDES: usize; }\npub struct Tri {}\nimpl Shape for Tri { const SIDES: usize = hidden(); }\n")],
                app: "use lib::lib::{Shape, Tri};\nconst N: usize = Tri::SIDES;\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n",
                dep: "",
                against_v2: Dependent::Fails,
                verdict: "compatibility of package `lib`: internal (1 item: body `lib::lib::hidden`): a patch release; a dependent's `const` evaluating `canon lib::lib::Shape<lib::lib::Tri>` runs its new body".to_string(),
            },
        ),
    ];
    for (name, release) in &cases {
        release_oracle(name, release);
    }
}

/// R-Comptime clause 8 across packages: `lib`'s `pub const fn` naming `base`'s unmarked `one` is
/// refused in `lib`, the package whose mark promises it; `app`'s `const`s calling `lib`'s
/// unmarked `three` are refused at each call, through `app`'s own helper too (a note at the
/// `const` running it); marking `three` clears them. Exact short output.
#[test]
fn const_crosses_into_another_package_only_through_a_const_fn() {
    let dir = Scratch::new("cli-const-mark");
    let write = |pkg: &str, files: &[(&str, &str)]| {
        let root = dir.join(pkg);
        std::fs::create_dir_all(&root).expect("mkdir");
        for (file, text) in files {
            std::fs::write(root.join(file), text).expect("write");
        }
    };
    let base = |one: &str| format!("pub {one}fn one() -> usize {{ 1 }}\n");
    let lib = |three: &str| {
        format!(
            "use base::base::{{one}};\npub {three}fn three() -> usize {{ 3 }}\npub const fn four() -> usize {{ one() +% 3 }}\n"
        )
    };
    let app = "use lib::lib::{three, four};\nfn helper() -> usize { three() }\nconst N: usize = three();\nconst M: usize = helper() +% four();\nfn main() -> usize { N +% M }\n";
    write(
        "base",
        &[("weir.pkg", "package base\n"), ("base.weir", &base(""))],
    );
    write(
        "lib",
        &[
            ("weir.pkg", "package lib\ndep base path ../base\n"),
            ("lib.weir", &lib("")),
        ],
    );
    write(
        "app",
        &[
            ("weir.pkg", "package app\ndep lib path ../lib\n"),
            ("main.weir", app),
        ],
    );
    let bless = |pkg: &str, file: &str| {
        let (code, _, err) = weir_in(&dir.join(pkg), &["interface", "--bless", file]);
        assert_eq!(code, 0, "bless {pkg}: {err}");
    };
    let check = |pkg: &str, args: &[&str]| {
        let (code, _, err) = weir_in(&dir.join(pkg), args);
        let lines: Vec<String> = err.lines().map(String::from).collect();
        (code, lines)
    };
    let why = "runs at compile time here, but its interface does not mark it `const fn`: another package's function runs at compile time only when declared `pub const fn`";
    let crossing = |at: &str, name: &str, pkg: &str| {
        format!("{at}: error[R-Comptime]: `{name}` of package `{pkg}` {why}")
    };
    bless("base", "base.weir");
    let (code, lines) = check("lib", &["check", "--lib", "--format", "short", "lib.weir"]);
    assert_eq!(code, 1, "{lines:?}");
    assert_eq!(
        lines[..2],
        [
            crossing("lib.weir:3:32", "one", "base"),
            "../base/base.weir:1:1: note: `base::base::one` is declared here".to_string(),
        ]
    );
    write("base", &[("base.weir", &base("const "))]);
    bless("base", "base.weir");
    bless("lib", "lib.weir");
    let (code, lines) = check("app", &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{lines:?}");
    let declared = "../lib/lib.weir:2:1: note: `lib::lib::three` is declared here";
    assert_eq!(
        lines,
        [
            crossing("main.weir:2:24", "three", "lib"),
            declared.to_string(),
            "main.weir:4:1: note: `const` `M` runs it at compile time".to_string(),
            crossing("main.weir:3:18", "three", "lib"),
            declared.to_string(),
        ]
    );
    write("lib", &[("lib.weir", &lib("const "))]);
    // Marked in source, not yet blessed: the committed entry decides, and the message says so.
    let (code, lines) = check("app", &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{lines:?}");
    assert_eq!(
        lines[0],
        format!(
            "{}; its source marks it, but its committed entry does not: bless `../lib/lib.iface` again",
            crossing("main.weir:2:24", "three", "lib")
        )
    );
    bless("lib", "lib.weir");
    let (code, lines) = check("app", &["check", "main.weir"]);
    assert_eq!(code, 0, "{lines:?}");
}

/// A `const` gets its own fuel, ten million units, ten times a test's (R-Comptime
/// clause 5): `loop {}` exhausts it in about a second of a gate build, and the message names the
/// limit and what to write instead.
#[test]
fn const_fuel_names_its_limit_and_the_way_out() {
    let src = "const N: Int = loop {};\n\nfn main() -> Int {\n    N\n}\n";
    let (code, _, err) = run("spin.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let errors: Vec<&str> = err.lines().filter(|l| l.contains(": error[")).collect();
    assert_eq!(
        errors,
        [
            "spin.weir:1:1: error[R-Comptime]: evaluating `N` exhausts its 10 million units of fuel per `const`: split the computation over several `const`s, or compute the value at start-up"
        ],
        "{err}"
    );
}

/// `weir check` reads std as headers, whose declared functions have no body: a `const` runs a
/// std `const fn`'s body all the same (A-const-mark-std, value 7 under `weir run`), and a
/// `const` reaching an undeclared one is not run, so its one report is the crossing, never an
/// internal error from a bodiless run (decision 92).
#[test]
fn check_runs_a_header_const_fn_and_no_undeclared_one() {
    for case in [
        "tests/corpus/accept/A-const-mark-std.w",
        "tests/surface/accept/A-const-mark-std.weir",
    ] {
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", case]);
        assert_eq!(code, 0, "{case}: {err}");
    }
    let src = "use std::path::{is_separator};\n\nfn pick(x: u8) -> u8 {\n    if is_separator(x) { 1 } else { 2 }\n}\n\nconst L: u8 = pick(47);\n\nfn main() -> u8 {\n    L\n}\n";
    let (code, _, err) = run("pick.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let errors: Vec<&str> = err.lines().filter(|l| l.contains(": error[")).collect();
    assert_eq!(
        errors,
        [
            "pick.weir:4:8: error[R-Comptime]: `is_separator` of package `std` runs at compile time here, but its interface does not mark it `const fn`: another package's function runs at compile time only when declared `pub const fn`"
        ],
        "{err}"
    );
    // `char::is_ascii_hexdigit` is std's `const fn`, whose body calls the unmarked `pub`
    // `is_ascii_digit`: a module declaring a `const fn` is no header, so the value is right and
    // `N` the array's length.
    let hex = "const N: usize = if '7'.is_ascii_hexdigit() && 'b'.is_ascii_hexdigit() && !'g'.is_ascii_hexdigit() { 1 } else { 2 };\n\nfn main() -> usize {\n    let a: [usize; N] = [5];\n    a[0]\n}\n";
    // `ascii_lower`'s body names `is_ascii_uppercase`, which the program does not: std's lazy
    // reach reads that body for names.
    let lower = "use std::bytes::{ascii_lower};\n\nconst N: usize = if ascii_lower(65) == 97 { 1 } else { 2 };\n\nfn main() -> usize {\n    let a: [usize; N] = [5];\n    a[0]\n}\n";
    for (file, src) in [("hex.weir", hex), ("lower.weir", lower)] {
        let (code, _, err) = run(file, src, &["check"]);
        assert_eq!(code, 0, "{file}: {err}");
    }
}

/// R-Comptime clauses 8–9 at what a row copy, an `extern` and a trait's provided code are:
/// `q`'s row-generic `take` copied at the dependent's row is `q`'s code, refused unmarked and
/// run unentered when marked (its private helper is `q`'s to answer for); `q`'s `extern` is
/// refused in a `const fn` as the package's own is; a provided method is refused with what to
/// write instead; a trait's default `const` an impl takes is reported at the impl.
#[test]
fn const_crossings_of_row_copies_externs_and_provided_code() {
    let why = "runs at compile time here, but its interface does not mark it `const fn`: another package's function runs at compile time only when declared `pub const fn`";
    let src = "pub trait Src { row E; fn get(&mut self) -> usize with Self::E; }\n";
    let app = "use q::q::{Src, take};\nstruct P { n: usize }\nimpl Src for P { fn get(&mut self) -> usize { self.n } }\nconst N: usize = { let p = P { n: 1 }; take(&mut p) };\nfn main() -> usize { let a: [usize; N] = [0, 0, 0, 0]; a[0] }\n";
    let unmarked =
        format!("{src}pub fn take<S: Src>(s: &mut S) -> usize with S::E {{ s.get() +% 3 }}\n");
    let marked = format!(
        "fn helper() -> usize {{ 3 }}\n{src}pub const fn take<S: Src>(s: &mut S) -> usize with S::E {{ s.get() +% helper() }}\n"
    );
    // Name, `q`'s manifest and file, `app`'s `dep` line's tail and file, the short output.
    struct Case<'a>(&'a str, &'a str, &'a str, &'a str, &'a str, Vec<String>);
    let cases = [
        Case("row", "package q\n", &unmarked, "", app, vec![
            format!("main.weir:4:40: error[R-Comptime]: `take` of package `q` {why}"),
            "../q/q.weir:2:1: note: `q::q::take` is declared here".into(),
        ]),
        Case("marked-row", "package q\n", &marked, "", app, vec![]),
        Case("extern", "package q\nunsafe q\n", "pub extern \"C\" fn probe(n: i64) -> i64 with {} { n }\n", " unsafe\nunsafe main", "use q::q::{probe};\nconst fn f() -> i64 { probe(3) }\nfn main() -> i64 { f() }\n", vec![
            "main.weir:2:23: error[R-Comptime]: extern `probe` runs here, which a `const fn` may not: no `extern` runs at compile time".into(),
            "../q/q.weir:1:1: note: `q::q::probe` is declared here".into(),
        ]),
        Case("provided", "package q\n", "pub trait Tr { fn a(&self) -> usize; fn b(&self) -> usize { self.a() +% 1 } }\n", "", "use q::q::{Tr};\nstruct P { n: usize }\nimpl Tr for P { fn a(&self) -> usize { self.n } }\nconst N: usize = P { n: 1 }.b();\nfn main() -> usize { N }\n", vec![
            "main.weir:4:18: error[R-Comptime]: `Tr::b`, a provided method of a trait of package `q`, runs at compile time here, but no trait method is `const fn`: implement it in this package's impl, which a `const` may run".into(),
            "../q/q.weir:1:59: note: `q::q::Tr::b` is declared here".into(),
        ]),
        Case("default", "package q\n", "pub fn hidden() -> usize { 3 }\npub trait Shape { const SIDES: usize = hidden(); }\n", "", "use q::q::{Shape};\nstruct Sq {}\nimpl Shape for Sq {}\nconst N: usize = Sq::SIDES;\nfn main() -> usize { let a: [usize; N] = [0, 0, 0]; a[0] }\n", vec![
            format!("main.weir:3:1: error[R-Comptime]: `q::q::hidden` of package `q` {why}"),
            "../q/q.weir:1:1: note: `q::q::hidden` is declared here".into(),
            "main.weir:4:1: note: `const` `N` runs it at compile time".into(),
        ]),
    ];
    for Case(name, manifest, q, dep, app, want) in cases {
        let dir = Scratch::new(&format!("cli-crossing-{name}"));
        for (pkg, files) in [
            ("q", [("weir.pkg", manifest), ("q.weir", q)]),
            (
                "app",
                [
                    (
                        "weir.pkg",
                        &format!("package app\ndep q path ../q{dep}\n")[..],
                    ),
                    ("main.weir", app),
                ],
            ),
        ] {
            std::fs::create_dir_all(dir.join(pkg)).expect("mkdir");
            for (file, text) in files {
                std::fs::write(dir.join(pkg).join(file), text).expect("write");
            }
        }
        let (code, _, err) = weir_in(&dir.join("q"), &["interface", "--bless", "q.weir"]);
        assert_eq!(code, 0, "{name}: bless: {err}");
        let (code, _, err) = weir_in(
            &dir.join("app"),
            &["check", "--format", "short", "main.weir"],
        );
        let lines: Vec<&str> = err.lines().collect();
        assert_eq!(
            (code, &lines[..]),
            (
                i32::from(!want.is_empty()),
                &want.iter().map(String::as_str).collect::<Vec<_>>()[..]
            ),
            "{name}: {err}"
        );
    }
}

/// The text output of an R-Bound at a call into a private file writer (`diagnostics-fs.weir`):
/// one leading with the linear `Receipt` left unguarded at `?`, the guards as `help:` lines at
/// those sites; one naming `fs::Fs`'s default `migrates` as what moves the held `Throw`, with
/// `catch`, `shared` and `Fs local` as `help:` lines, cheapest first. Exactly
/// `diagnostics-fs.check`.
#[test]
fn bound_diagnostics_lead_with_the_cause() {
    let path = "tests/cli/diagnostics-fs.weir";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want =
        std::fs::read_to_string(format!("{ROOT}/tests/cli/diagnostics-fs.check")).expect("fixture");
    assert_eq!(err, want);
}

/// An R-Store that only an abort path makes is blamed at the store, not at the parameter: the
/// path an abort takes out of the unit keeps where it stored what (`unwind_on`'s exit `Flow`;
/// kills its "delete field stores from struct Flow" mutant, under which the note named
/// `out`'s declaration at 2:19).
#[test]
fn an_abort_path_store_is_blamed_at_the_store() {
    let src = "handler Catch for Throw { raise throw(m: Str) { () } }\n\
               fn body[t: Throw](out: &mut &Int, c: Bool) -> Unit {\n    \
               let y1 = 1;\n    \
               if c {\n        \
               *out = &y1;\n        \
               t.throw(\"x\")\n    \
               } else { () }\n\
               }\n\
               fn main() -> Int {\n    \
               let z = 0;\n    \
               let p = &z;\n    \
               with c = Catch { body[c](&mut p, true) };\n    \
               *p\n\
               }\n";
    let (code, _, err) = run("abort-store.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("abort-store.w:5:9: note: `t.throw: terminal` required here"),
        "{err}"
    );
}

/// A glue read of a peer through a borrow is refused by saying what is stored or what ends
/// the value, as written, which glue can see the borrow, and the forms that check (decisions
/// 12630, 12631, 12634): `alloc_ref` making a tracked value, a store through its handle or
/// under `with_lock`, and a self-loaned value ended by a surface scope's `}` or a `return`.
#[test]
fn peer_borrow_messages_name_the_store_the_glue_and_the_exit() {
    let tail = "hold a `Ref` to the value instead and read through it in code, not in glue, or borrow a value that lives outside `t`";
    for (path, want) in [
        (
            "tests/corpus/reject/R-tracked-peer-borrow-at-alloc.w",
            "`alloc_ref` stores into tracked region `t` a value of type `Node` holding a borrow of `t`'s own storage, which the drop glue of `Node` can see",
        ),
        ("tests/corpus/reject/R-tracked-peer-borrow-at-alloc.w", tail),
        (
            "tests/corpus/reject/R-tracked-peer-borrow-store.w",
            "`n.peer = &*b` stores into a value in tracked region `t` a borrow of `t`'s own storage, which the drop glue of `Node` can see",
        ),
        (
            "tests/corpus/reject/R-tracked-peer-lock-store.w",
            "a borrow of `t`'s own storage, which the drop glue of `Node` can see",
        ),
        // A store longer than a quote can hold is named, never quoted as "`this expression`".
        (
            "tests/corpus/reject/R-tracked-peer-lock-store-field.w",
            ": this expression stores into a value in tracked region `t`",
        ),
        (
            "tests/surface/reject/R-escape-self-loan-scope-end-glue.weir",
            "`}` ends `s` and runs the drop glue of `Node` on its value, moved out of `s`",
        ),
        (
            "tests/surface/reject/R-escape-self-loan-early-return-glue.weir",
            "`return` ends `s`",
        ),
        (
            "tests/corpus/reject/R-escape-self-loan-lock.w",
            "`*p` holds a borrow of `*p`, which ends with the lock",
        ),
    ] {
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
        assert_eq!(code, 1, "{path}: {err}");
        assert!(err.contains(want), "{path}: {err}");
    }
}

/// R-Loan names the holder of a borrow a suspension or entry lends out: a live local (`p`) and
/// a `with` instance whose fields borrow (`c`), never "an argument", which names a value handed
/// to the use (`Borrower::holder`, `borrowers`; kills its two "delete field holder" mutants,
/// whose wording also merged R-trait-pull-loop-unbounded's two diagnostics into one).
#[test]
fn loan_messages_name_the_holder() {
    for (case, want) in [
        (
            "R-shared-recv-mut-op-result",
            "`p` borrows the state of `h`, which this use may enter a clause of",
        ),
        (
            "R-loan-with-field-borrow-entered",
            "`c` borrows the state of `hh`, which this use may enter a clause of",
        ),
    ] {
        let path = format!("tests/corpus/reject/{case}.w");
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", &path]);
        assert_eq!(code, 1, "{case}: {err}");
        assert!(err.contains(want), "{case}: {err}");
    }
}

/// R-EntryFact states the callee's requirement at the call, both sides substituted with the
/// arguments' places (`fact_at_call`; kills its "delete field rhs from struct Require" mutant,
/// under which the message read `4usize < a.len`, the callee's parameter).
#[test]
fn entry_fact_names_the_requirement_at_the_call() {
    let path = "tests/corpus/reject/R-array-core-box-field-past.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("`array_get(&b.xs, 4usize)` needs `4usize < b.xs.len`:"),
        "{err}"
    );
}

/// A `with` answer no clause releases enters no backing at the exit (`Carry::released` asked
/// only where a clause may release it, decision 10903): the one R-Migrate is the moving task's
/// hold of the arena, never a second report that the exit uses its non-portable backing
/// (kills `check_with`'s `released && …` → `||` mutant).
#[test]
fn kept_answer_enters_no_backing_at_the_exit() {
    let path = "tests/corpus/reject/R-migrate-answer-kept-arena.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", path]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
}

/// R-Migrate's and R-Bound's migration fixes and wording (decisions 6136, 6137, 6190, 13942):
/// `weir check` on each fixture `tests/cli/fixes-*` prints exactly its `.check`. A written
/// `migrates` is dropped from the atom (`fixes-migrates-written`); a `pub fn` whose bare atom
/// took `migrates` from its effect's default is offered that atom with `any` first
/// (`fixes-pub-migrate`); an installed `strict` handler and a parameter's `migrates` are both
/// named (`fixes-mixed-strict`); a token that is no `Throw` gets the `shared` fix
/// alone (`fixes-handler-only`); narrowing a parameter's `migrates` is not offered where the
/// call supplies a handler that migrates (`fixes-net-migrates`); a `pub fn`'s declaration keeps its written opt-ins
/// (`fixes-pub-declare-optin`, decision 6192).
#[test]
fn migrate_fixes_are_the_fixtures() {
    for file in [
        "fixes-migrates-written.weir",
        "fixes-pub-migrate.weir",
        "fixes-mixed-strict.w",
        "fixes-handler-only.weir",
        "fixes-net-migrates.weir",
        "fixes-pub-declare-optin.w",
    ] {
        let path = format!("tests/cli/{file}");
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
        assert_eq!(code, 1, "{err}");
        let check = Path::new(ROOT).join(&path).with_extension("check");
        let want = std::fs::read_to_string(check).expect("fixture");
        assert_eq!(err, want, "{file}");
    }
}

/// R-Migrate names what an abort carries across code on its path that moves the task (decisions
/// 12810-12812): held at a guard's migration point, held across a crossed `finally`, handed from
/// a callee's guard to the call that supplies the capability the abort goes through or the
/// closure it is taken in.
#[test]
fn migrate_names_the_value_an_abort_carries() {
    for (case, want) in [
        (
            "R-migrate-guard-abort-value",
            "the suspension state holds non-portable `<the value the abort carries>: Rc[heap] Int`",
        ),
        (
            "R-migrate-finally-abort-value",
            "holds non-portable `<the value the abort carries across the with of H>: Rc[heap] Int`",
        ),
        (
            "R-migrate-guard-abort-value-callee",
            "`go` may move the task to another thread on the path of an abort through the capability supplied for `e`, and that abort carries non-portable `Rc[heap] Int` to its `with`",
        ),
        (
            "R-migrate-callback-abort-value",
            "`run` may move the task to another thread on the path of an abort out of the closure passed for `f`, and that abort carries non-portable `Rc[heap] Int` to its `with`",
        ),
    ] {
        let path = format!("tests/corpus/reject/{case}.w");
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
        assert_eq!(code, 1, "{case}: {err}");
        assert!(err.contains(want), "{case}: {err}");
    }
}

/// Non-portable-token diagnostics under R-ShareCap clause 1 (decisions 6180-6182): `weir check`
/// on each fixture `tests/cli/share-*` prints exactly its `.check`. A cause in a token the
/// handler is given is named with that token and its handler, never `shared` for a handler with
/// no fields (`share-given-unportable`, `share-given-migrate`); a borrow through a given token
/// names it (`share-given-borrow`); a supplied handler already `shared` is not told to be
/// (`share-borrowed-field`); a handler whose clauses write its state plainly is told why, not
/// `shared` (`share-plain-write`), nor is the compiler's `Forward` capability (`share-forward`).
/// The fix names the component missed (`share-param-row`) and the token given, not another in
/// scope (`share-given-scope`, `share-given-borrow-scope`); a cause the place gives is the only one
/// (`share-placed-inst`); a `shared` handler given an exclusive token says so (`share-inst-unshared`;
/// decision 6193).
#[test]
fn share_diagnostics_are_the_fixtures() {
    for file in [
        "share-given-unportable.w",
        "share-given-migrate.weir",
        "share-borrowed-field.w",
        "share-given-borrow.w",
        "share-forward.weir",
        "share-plain-write.weir",
        "share-param-row.w",
        "share-given-scope.w",
        "share-placed-inst.w",
        "share-given-borrow-scope.w",
        "share-inst-unshared.w",
    ] {
        let path = format!("tests/cli/{file}");
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
        assert_eq!(code, 1, "{err}");
        let check = Path::new(ROOT).join(&path).with_extension("check");
        let want = std::fs::read_to_string(check).expect("fixture");
        assert_eq!(err, want, "{file}");
    }
}

/// R-FrameAlloc clause 13's message names which frame a refusing `alloc` would serve (decision
/// 6230): a non-tail `resume`'s nested clause frame, a suspending `dyn` call's. `weir check` on
/// `tests/cli/framealloc-frames.w` prints exactly its
/// `.check`.
#[test]
fn frame_alloc_diagnostics_name_the_frame() {
    let path = "tests/cli/framealloc-frames.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want = std::fs::read_to_string(format!("{ROOT}/tests/cli/framealloc-frames.check"))
        .expect("fixture");
    assert_eq!(err, want);
}

/// An op performed on a capability of an effect that declares it is charged as the capability's
/// instance, its type arguments with it (`op_eff`; decision 6235): R-Residual's message names
/// `Cell<Int>`, not `Cell`. `weir check` on `tests/cli/op-charge-instance.w` prints exactly its
/// `.check`.
#[test]
fn op_charge_names_the_instance() {
    let path = "tests/cli/op-charge-instance.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want = std::fs::read_to_string(format!("{ROOT}/tests/cli/op-charge-instance.check"))
        .expect("fixture");
    assert_eq!(err, want);
}

/// R-SharedState clause 8 (design decision 87; decisions 8061, 8065): a clause of a `shared`
/// handler borrows no `mut` field, and the message names the field whose storage the borrowed
/// place is in (`self.s` for `&self.s.a`, `self.v` for `array_ref`'s operand), once per borrow;
/// the field declared without `mut` and the borrow in `finally` are not reported. `weir check` on
/// `tests/cli/shared-state-cell.w` prints exactly its `.check`.
#[test]
fn shared_state_cell_borrow_names_the_field_once() {
    let path = "tests/cli/shared-state-cell.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want = std::fs::read_to_string(format!("{ROOT}/tests/cli/shared-state-cell.check"))
        .expect("fixture");
    assert_eq!(err, want);
}

/// S-Cap's hint in a bounded function reads its bound through the `bound` items it names
/// (`Env::resolve_bound`, decision 6394): `outer = inner` excludes `Ping` as `inner` does, so the
/// message says adding it would be R-Residual and offers no row fix. `weir check` on
/// `tests/cli/s-cap-bound-names-bound.weir` prints exactly its `.check`.
#[test]
fn s_cap_hint_reads_a_bound_through_the_bound_it_names() {
    let path = "tests/cli/s-cap-bound-names-bound.weir";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want = std::fs::read_to_string(format!("{ROOT}/tests/cli/s-cap-bound-names-bound.check"))
        .expect("fixture");
    assert_eq!(err, want);
}

/// R-Canon clause 1's note names the first earlier declaration a `canon` overlaps, in program
/// order whether a named `Self` head or a parameter one comes first (`first_overlaps`' `merged`,
/// decision 6395), which the corpus's (rule, line) judge does not read. `weir check` on
/// `tests/cli/canon-overlap-first.w` prints exactly its `.check`.
#[test]
fn canon_overlap_names_the_first_earlier_declaration() {
    let path = "tests/cli/canon-overlap-first.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want = std::fs::read_to_string(format!("{ROOT}/tests/cli/canon-overlap-first.check"))
        .expect("fixture");
    assert_eq!(err, want);
}

/// A callback passed where a bound, not an envelope, holds it is checked for the backings it
/// carries once, as the closure's own extent (`closure_extent`, decisions 6320, 6990):
/// R-BoundSupply is reported once, not again as a backing an argument carries, which the
/// corpus's set judge would not see.
/// `weir check` on `tests/cli/bound-supply-backing-once.w` prints exactly its `.check`.
#[test]
fn bound_supply_reports_a_carried_backing_once() {
    let path = "tests/cli/bound-supply-backing-once.w";
    let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", path]);
    assert_eq!(code, 1, "{err}");
    let want = std::fs::read_to_string(format!("{ROOT}/tests/cli/bound-supply-backing-once.check"))
        .expect("fixture");
    assert_eq!(err, want);
}

/// W-Hole's notes, the checker's state at each hole, which no corpus annotation reads: `weir
/// check` on each fixture `tests/cli/<name>` prints exactly its `.check`. A surface file's
/// spell every type and capability as it writes them (`hole_types`: `Box<Int> in r`, a
/// region-parameterised struct, a boxed closure; `hole_caps`: row atoms, a trait's bound), a
/// Core W file's as Core W does (`hole_core`).
#[test]
fn hole_notes_are_the_fixture() {
    for file in [
        "hole.weir",
        "hole_types.weir",
        "hole_caps.weir",
        "hole_core.w",
    ] {
        let path = format!("tests/cli/{file}");
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
        assert_eq!(code, 1, "{err}");
        let check = Path::new(ROOT).join(&path).with_extension("check");
        let want = std::fs::read_to_string(check).expect("fixture");
        assert_eq!(err, want, "{file}");
    }
}

/// A handler's facts (`with_facts`): an abort to a Δ_inst capability and to `self`, each by its
/// own cause; a suspend; a fact the resume envelope holds by; and a clause's loan of a Δ_inst
/// capability's state across a call of its clause parameter, judged in the clause (R-Envelope
/// clause 11), which bounds that capability `shared`.
#[test]
fn interface_prints_handler_facts() {
    let src = r#"effect Db { tail op log(m: Str) -> Unit; fallible op query(n: Int) -> Int; linear op wait() -> Unit; tail op peek() -> &Int; }
effect Tr { fallible op get() -> Int; linear op pause() -> Unit; }
effect Lk { tail op look(g: fn() -> Unit) -> Unit; once op keep() -> Unit; }
handler Conn(n: Int) for Db shared { tail log(m: Str) { event(m) } fallible query(n: Int) { n } linear wait() cont k { resume k(()) } tail peek() { &self.n } }
handler T[db: Db] for Tr shared {
    fallible get() { if db.query(1) > 0 { abort(1) } else { db.query(2) } }
    linear pause() cont k { db.wait(); resume k(()) }
}
handler L[db: Db, al: Alloc](p: &Int) for Lk {
    tail look(g: fn() -> Unit) { let p = db.peek(); g(); let q = *p; () }
    once keep() cont k { let q = self.p; let r = resume k(()); let y = *q; r }
}
fn main[al: Alloc]() -> Int {
    let n = 1;
    with db = Conn(1) { with t = T[db] { with l = L[db, al](&n) { l.look(|| -> Unit { () }); l.keep(); t.pause(); t.get() } } }
}
"#;
    let (code, out) = weir("iface-facts.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    for line in [
        "  clause get: abort to db: db.query wider than tail; abort to self: always; may diverge: db not terminates; scheduling point: db not quiet; holds the loan of db at a scheduling point: db not quiet; row {Db of db}; uses db; enters db\n",
        // `db`'s bound no longer narrows to `any` for an inline-migrating op (decision 13640), so
        // the clause's S edge on it resumes elsewhere.
        "  clause pause: suspend to db: always; db resumes elsewhere: db resumes elsewhere; may diverge: db not terminates; scheduling point: always; holds the loan of db at a scheduling point: db not quiet; row {Db of db}; uses db; enters db\n",
        // A clause's loans across its callback op arguments are met where it runs (decision
        // 2965), not recorded for a `with` that cannot name them; an exclusive one is an inferred
        // `shared` bound (decision 3045). The borrow of `db`'s state it holds across `g()` pins
        // its callback argument where `db`'s token may not move (decision 3100); no caller's
        // pending child starts inside it any more (the `Spawn` stack's deletion).
        "  clause look: may diverge: db not terminates; scheduling point: db not quiet; holds the loan of db at a scheduling point: db not quiet; row {Db of db}; uses db; enters db; calls g\n",
        "  op look pins its callback argument: db not portable\n",
        "  bound db: Db shared\n",
        "  holds what its fields borrow across a migration: resume not pinned\n",
    ] {
        assert!(out.contains(line), "{line}in\n{out}");
    }
}

#[test]
fn interface_and_build_for_generics() {
    let src = "effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }\n\
               struct P: forget { x: Int }\n\
               pub fn min_val<T: copy>[o: Ord<T>](a: T, b: T) -> T { if o.cmp(&a, &b) <= 0 { a } else { b } }\n\
               pub fn first(a: &Int, b: &Int) -> &{a} Int { a }\n\
               pub fn box_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P { new[a] P { x: v } }\n\
               fn main() -> Int { 0 }\n";
    let (code, out) = weir("iface-generic.w", src, &["interface"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("pub fn min_val<T: copy>[o: Ord<T>](a: T, b: T) -> T\n"),
        "{out}"
    );
    assert!(
        out.contains("pub fn first(a: &Int, b: &Int) -> &{a} Int\n"),
        "{out}"
    );
    assert!(
        out.contains("pub fn box_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P\n"),
        "{out}"
    );
    let (code, _, err) = run("build-generic.w", src, &["build", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
}

/// `weir build --emit-llvm` marks the functions lowering inlines at every call (here a closure's)
/// `alwaysinline` only with `-O`: at `-O0` the inliner's copies cost clang more than the calls
/// (decision 10619).
#[test]
fn build_inlines_only_when_optimising() {
    let src = "fn main() -> Int {\n    let f = |x: Int| -> Int { x +% 1 };\n    f(1)\n}\n";
    for (args, inline) in [
        (&["build", "--emit-llvm"][..], false),
        (&["build", "-O", "--emit-llvm"][..], true),
    ] {
        let (code, out, err) = run("inline.w", src, args);
        assert_eq!(code, 0, "{args:?}: {err}");
        assert_eq!(out.contains(" alwaysinline "), inline, "{args:?}:\n{out}");
    }
}

/// `weir build --emit-llvm` gives instances whose IR is the same one definition, the first,
/// even with no backing in the program (decision 15003): `same_bits` at `Int` and at `i64`.
#[test]
fn build_gives_equal_instances_one_definition() {
    let src = "fn same_bits<T: copy>(x: T) -> T { x }\n\
               fn main() -> Int { same_bits<Int>(1) +% from<i64, Int>(same_bits<i64>(2i64)) }\n";
    let (code, out, err) = run("share.w", src, &["build", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
    let defs: Vec<&str> = (out.lines())
        .filter(|l| l.starts_with("define ") && l.contains(" @w.fn_same_bits_"))
        .collect();
    assert_eq!(defs.len(), 1, "{out}");
    assert!(defs[0].contains(" @w.fn_same_bits_Int_."), "{out}");
}

/// `weir build --emit-llvm` leaves out an owner's backing that no code names, and the clauses
/// only it reaches, with no instance shared: `FixedBuffer`'s, `mix` allocating only.
#[test]
fn build_leaves_out_a_backing_no_code_names() {
    let src = "use std::alloc::FixedBuffer;\n\
               struct Voice: forget { id: Int, }\n\
               fn mix(n: Int) -> Int with Alloc { let v = new Voice { id: n }; let id = v.id; forget v; id }\n\
               fn main() -> Int with Process {\n    \
                   let buf = [0u8; 64];\n    \
                   with pool = FixedBuffer(&mut buf, 0) { mix[pool](3) }\n\
               }\n";
    let (code, out, err) = run("backing.weir", src, &["build", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("define internal i64 @w.fn_mix."), "{out}");
    assert!(!out.contains("@w.backing."), "{out}");
    assert!(!out.contains("_free."), "{out}");
}

/// A program with a hint on each place one can stand: a plain function of each form, a `tail`
/// clause marked `never` (lowering's own mark is `always`) and a `fallible` one marked `always`
/// (its own is none), a generic marked `never` at two instances, a provided method's `Tr__m`
/// (as the surface elaborates a trait's provided method, surface.md §10), and a `Widest`
/// installer marked `always` (lowering's own mark is `never`), beside an unhinted twin of each
/// clause and of the installer.
const HINTED: &str = "\
effect Ask { tail op get(x: Int) -> Int; fallible op half(x: Int) -> Int; }
handler H for Ask {
    #[inline(never)]
    tail get(x: Int) { x +% 1 }
    #[inline(always)]
    fallible half(x: Int) { x +% x }
}
handler Plain for Ask {
    tail get(x: Int) { x +% 2 }
    fallible half(x: Int) { x +% 3 }
}
effect Tr<Self_> { tail op k(__self: &Self_) -> Int row {}; }
#[inline(never)]
fn Tr__m<Self_>[Tr: Tr<Self_> row {diverge}](__self: &Self_) -> Int { Tr.k(__self) +% 1 }
struct S: destruct { v: Int, }
handler Tr__S for Tr<S> shared { tail k(__self: &S) { __self.v } }
canon Tr<S> = Tr__S;
#[inline]
fn hinted(x: Int) -> Int { x +% 2 }
#[inline(always)]
fn always(x: Int) -> Int { x +% 3 }
#[inline(never)]
fn never(x: Int) -> Int { x +% 4 }
#[inline(never)]
fn id<T>(x: T) -> T { x }
fn below[i: Isa](v: Simd[4] i64, k: i64) -> Int {
    let m = simd_lt(v, simd_splat<Simd[4] i64>(k));
    from<i64, Int>(simd_reduce_add(simd_select(m, v, simd_splat<Simd[4] i64>(0i64))))
}
#[inline(always)]
fn count(k: i64) -> Int { with i = Widest() { below[i](simd_splat<Simd[4] i64>(1i64), k) } }
fn count_plain(k: i64) -> Int { with i = Widest() { below[i](simd_splat<Simd[4] i64>(2i64), k) } }
fn main() -> Int {
    let s = S { v: 3 };
    let m = with t = canon Tr<S> { Tr__m<S>[t](&s) };
    let g = with a = H { a.half(a.get(1)) };
    let p = with a = Plain { a.half(a.get(1)) };
    let b = if id<Bool>(true) { 1 } else { 0 };
    hinted(1) +% always(2) +% never(3) +% id<Int>(m) +% g +% p +% b +% count(4i64) +% count_plain(4i64)
}
";

/// `weir build -O --emit-llvm` writes each hint on the `define` line of every instance of its
/// function or clause (`inlinehint`, `alwaysinline`, `noinline`), the user's hint replacing
/// lowering's own mark both ways; at `-O0` no unit of the program carries any of the three, the
/// hints dropped with lowering's own marks (decision 10619). Only the IR shows a hint: the
/// outputs are equal by design, so each pin is what catches a hint lost or swapped.
#[test]
fn build_honours_inline_hints() {
    let marks = [" inlinehint {", " alwaysinline {", " noinline {"];
    let (code, out, err) = run("hinted.w", HINTED, &["build", "-O", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        !err.contains("note:"),
        "no `always` here is past the budget: {err}"
    );
    let defines = |unit: &str| -> Vec<&str> {
        let found: Vec<&str> = (out.lines())
            .filter(|l| l.starts_with("define") && l.contains(&format!("@w.{unit}")))
            .collect();
        assert!(!found.is_empty(), "no `@w.{unit}` in:\n{out}");
        found
    };
    for (unit, mark, count) in [
        ("fn_hinted.", marks[0], 1),
        ("fn_always.", marks[1], 1),
        ("fn_never.", marks[2], 1),
        ("cl_H_get.", marks[2], 1),
        ("cl_H_half.", marks[1], 1),
        ("cl_Plain_get.", marks[1], 1),
        ("fn_id_", marks[2], 2),
        ("fn_Tr__m_", marks[2], 1),
        ("fn_count.", marks[1], 1),
        ("fn_count_plain.", marks[2], 1),
    ] {
        let found = defines(unit);
        assert_eq!(found.len(), count, "{unit}: {found:?}");
        for l in found {
            assert!(l.ends_with(mark), "{unit} wants `{mark}`: {l}");
        }
    }
    for l in defines("cl_Plain_half.") {
        assert!(!marks.iter().any(|m| l.ends_with(m)), "{l}");
    }
    let (code, out, err) = run("hinted.w", HINTED, &["build", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
    for l in out
        .lines()
        .filter(|l| l.starts_with("define") && l.contains("@w."))
    {
        assert!(!marks.iter().any(|m| l.ends_with(m)), "-O0: {l}");
    }
}

/// `weir build -O --remarks` lists a call LLVM kept of an `#[inline(always)]` function by its
/// Weir name, and no other remark of LLVM's inliners: a mutual recursion of unhinted functions
/// draws `inline-cost` remarks naming IR functions (`w.fn_b.2 has uninlinable pattern
/// (recursive)`), which the missed-remark pattern took while it was unanchored (round r14255).
#[test]
fn remarks_list_only_kept_always_calls() {
    let src = "\
#[inline(always)]
fn s(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    s(x *% 3u64, n -% 1)
}
fn a(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let y = b(x +% 1u64, n -% 1);
    b(y, n -% 2)
}
fn b(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let y = a(x *% 3u64, n -% 1);
    a(y, n -% 2)
}
fn main() -> Int {
    wrap<u64, Int>(rem_proved(s(5u64, 12) +% a(5u64, 12), 1000u64))
}
";
    let (code, _, err) = run("rec.w", src, &["build", "-O", "--remarks", "-o", "rec"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        err.lines().any(|l| l
            == "rec.w:4:5: remark: `s` is #[inline(always)] and is not inlined (recursive call)"),
        "{err}"
    );
    assert!(
        !err.contains("inline-cost") && !err.contains("w.fn_"),
        "{err}"
    );
}

/// `rings` recursions of two `#[inline(always)]` functions, `a<i>` and `b<i>` calling each other,
/// each demoted by the `always` budget's first rule, with `main` marked `main_hint` when given.
fn always_rings(rings: usize, main_hint: &str) -> String {
    let mut s = String::new();
    for i in 0..rings {
        for (f, g) in [("a", "b"), ("b", "a")] {
            s += &format!(
                "#[inline(always)]\nfn {f}{i}(x: u64, n: Int) -> u64 {{\n    if n <= 0 {{ return x }} else {{ () }};\n    {g}{i}(x +% 1u64, n -% 1)\n}}\n"
            );
        }
    }
    let calls: Vec<String> = (0..rings).map(|i| format!("a{i}(5u64, 9)")).collect();
    format!(
        "{s}{main_hint}fn main() -> Int {{\n    wrap<u64, Int>(rem_proved({}, 1000u64))\n}}\n",
        calls.join(" +% ")
    )
}

/// The `always` budget's notes (`native::budget`, docs/commands.md "Inline hints"), from
/// `weir build -O --emit-llvm`, which runs no clang: ten notes, then how many more, and none
/// such line at exactly ten; a program whose every function is `always`, `main` included, is
/// still held to it; a recursion through a `with` body, which lowering inlines itself, is one;
/// and a generic demoted at two instances is one note, naming the larger addition whichever
/// instance was demoted first (`g<Bool>` in `a_small`, taken first, adds less than `g<Int>` in
/// `b_big`), and the first where the two add alike.
#[test]
fn the_always_budget_notes_what_it_demotes() {
    let notes = |src: &str| -> Vec<String> {
        let (code, _, err) = run("budget.w", src, &["build", "-O", "--emit-llvm"]);
        assert_eq!(code, 0, "{err}");
        (err.lines())
            .filter(|l| l.starts_with("note: "))
            .map(str::to_string)
            .collect()
    };
    let ten = notes(&always_rings(5, ""));
    assert_eq!(ten.len(), 10, "{ten:?}");
    assert!(!ten.iter().any(|n| n.contains("more functions")), "{ten:?}");
    let twelve = notes(&always_rings(6, ""));
    assert_eq!(twelve.len(), 11, "{twelve:?}");
    assert_eq!(
        twelve[10],
        "note: and 2 more functions are inlined as #[inline], not #[inline(always)]"
    );
    let whole = notes(&always_rings(1, "#[inline(always)]\n"));
    assert_eq!(whole.len(), 2, "{whole:?}");

    let through_with = "effect Ask { tail op get(x: u64, n: Int) -> u64; }
handler H for Ask {
    tail get(x: u64, n: Int) { f(x *% 3u64, n -% 1) }
}
#[inline(always)]
fn f(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let y = with a = H { a.get(x +% 1u64, n) };
    with a = H { a.get(y, n -% 1) }
}
fn main() -> Int {
    wrap<u64, Int>(rem_proved(f(5u64, 10), 1000u64))
}
";
    assert_eq!(
        notes(through_with),
        [
            "note: `f` at budget.w:6 is inlined as #[inline], not #[inline(always)]: it calls a `with` body, which reaches it again, and LLVM inlines a recursion of `always` functions around without end"
        ]
    );

    let mut generic =
        String::from("#[inline(always)]\nfn g<T: copy>(x: u64, t: T) -> u64 {\n    let a = x;\n");
    for t in 0..60u64 {
        generic += &format!(
            "    a = bit_xor(a, shr_proved(a, {}u32)) *% {}u64;\n",
            t % 31 + 1,
            11400714819323198485u64 - t
        );
    }
    generic += "    a\n}\nfn a_small(x: u64) -> u64 {\n    let a = x;\n";
    for i in 0..11 {
        generic += &format!("    a = g<Bool>(a +% {i}u64, true);\n");
    }
    for (big, into) in [(20, "b_big"), (11, "a_small")] {
        let mut src = generic.clone() + "    a\n}\nfn b_big(x: u64) -> u64 {\n    let a = x;\n";
        for i in 0..big {
            src += &format!("    a = g<Int>(a +% {i}u64, 1);\n");
        }
        src += "    a\n}\nfn main() -> Int {\n    wrap<u64, Int>(rem_proved(a_small(1u64) +% b_big(2u64), 1000u64))\n}\n";
        let one = notes(&src);
        assert_eq!(one.len(), 1, "{one:?}");
        assert!(
            one[0].starts_with("note: `g` at budget.w:2 is inlined as #[inline], not #[inline(always)]: inlined at every call it would add ")
                && one[0].contains(&format!(" lowered statements to `{into}` ")),
            "{one:?}"
        );
    }
}

/// `weir build -O --remarks` names a kept call of a function still `always`, also where every
/// function is `always` (`main` too), and none of a function the budget demoted: a recursion's
/// `a` and `b`, which LLVM keeps as calls, are `#[inline]` by then (round r14255's merge).
#[test]
fn remarks_name_only_kept_always_marks() {
    let selfrec = "#[inline(always)]
fn s(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    s(x *% 3u64, n -% 1)
}
#[inline(always)]
fn main() -> Int {
    wrap<u64, Int>(rem_proved(s(5u64, 12), 1000u64))
}
";
    let (code, _, err) = run(
        "selfrec.w",
        selfrec,
        &["build", "-O", "--remarks", "-o", "s"],
    );
    assert_eq!(code, 0, "{err}");
    let kept =
        "selfrec.w:4:5: remark: `s` is #[inline(always)] and is not inlined (recursive call)";
    assert!(err.lines().any(|l| l == kept), "{err}");
    let (code, _, err) = run(
        "rings.w",
        &always_rings(1, ""),
        &["build", "-O", "--remarks", "-o", "r"],
    );
    assert_eq!(code, 0, "{err}");
    assert_eq!(err.matches("note: `").count(), 2, "{err}");
    assert!(
        !err.contains("is #[inline(always)] and is not inlined"),
        "{err}"
    );
}

/// Each place S-Inline refuses a hint says why (surface.md §3), one reject case each: the
/// reason is the user's, so each is pinned beside the rule and line the case pins.
#[test]
fn s_inline_says_why_at_each_place() {
    let cases = [
        (
            "S-inline-assoc-type",
            "on an associated type, which is no call",
        ),
        (
            "S-inline-builtin",
            "on a `#[builtin]` declaration: the compiler implements it",
        ),
        ("S-inline-const", "on a `const`, which is no call"),
        ("S-inline-effect", "on an effect, which is no call"),
        ("S-inline-effect", "on an effect's op, which is no call"),
        ("S-inline-enum", "on an enum, which is no call"),
        (
            "S-inline-extern",
            "on an `extern` function: its body stands for foreign code: where the program links it the body is not compiled at all",
        ),
        ("S-inline-form", "`#[inline(sometimes)]` is no inline hint"),
        ("S-inline-handler", "on a handler, which is no call"),
        ("S-inline-handler", "on a `finally` block, which is no call"),
        (
            "S-inline-impl-block",
            "on an `impl` block, which is no call",
        ),
        ("S-inline-limit", "on a limit, which is no call"),
        (
            "S-inline-required-method",
            "on a trait method with no body: there is nothing to inline",
        ),
        ("S-inline-struct", "on a struct, which is no call"),
        ("S-inline-trait", "on a trait, which is no call"),
        (
            "S-inline-twice",
            "`#[inline(never)]` after `#[inline]`: a function, method or clause takes one inline hint",
        ),
        ("S-inline-use", "on a `use`, which is no call"),
    ];
    for (case, why) in cases {
        let path = format!("tests/surface/reject/{case}.weir");
        let (code, _, err) = weir_in(Path::new(ROOT), &["check", "--format", "short", &path]);
        assert_eq!(code, 1, "{case}: {err}");
        assert!(
            err.lines()
                .any(|l| l.contains(": error[S-Inline]: ") && l.contains(why)),
            "{case}: {err}"
        );
    }
}

/// An attribute the parser cannot take says what stands there: an unknown name before an item
/// and before a method, an empty one, `#[test]` before a method, and a kind written twice.
#[test]
fn attribute_parse_errors_say_what_stands_there() {
    let item = "an item takes `#[test]`, `#[inline]`, `#[inline(always)]`, `#[inline(never)]`, `#[cold]`, `#[on_abort = f]` or `#[thread_local]`";
    let member = "a method or a clause takes `#[inline]`, `#[inline(always)]`, `#[inline(never)]` or `#[cold]`";
    let main = "\nfn main() -> Int {\n    0\n}\n";
    let method = |attr: &str| {
        format!(
            "struct S {{\n    v: Int,\n}}\n\nimpl S {{\n    {attr}\n    fn g(&self) -> Int {{\n        2\n    }}\n}}\n{main}"
        )
    };
    let cases = [
        (
            format!("#[foo]\nfn f() {{}}\n{main}"),
            format!("a.weir:1:3: error[S-Parse]: unknown attribute `foo`: {item}"),
        ),
        (
            format!("#[]\nfn f() {{}}\n{main}"),
            "a.weir:1:3: error[S-Parse]: expected an attribute name, found `]`".to_string(),
        ),
        (
            format!("#[test]\n#[test]\nfn f() {{}}\n{main}"),
            "a.weir:2:1: error[S-Parse]: `#[test]` is written twice: an item takes each attribute once"
                .to_string(),
        ),
        (
            method("#[test]"),
            format!("a.weir:6:7: error[S-Parse]: `#[test]` is not written here: {member}"),
        ),
        (
            method("#[foo]"),
            format!("a.weir:6:7: error[S-Parse]: unknown attribute `foo`: {member}"),
        ),
    ];
    for (src, want) in cases {
        let (code, _, err) = run("a.weir", &src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{src}");
        assert_eq!(err.lines().next(), Some(want.as_str()), "{src}");
    }
}

/// A `use` is read as one after any attributes (each hint on it S-Inline, any other attribute
/// refused), and only then: two hints before a `use` are two S-Inline errors and the `use` is
/// read, and text that is no attribute before an index is no `use`.
#[test]
fn a_use_is_read_after_its_attributes() {
    let main = "\nfn main() -> Int {\n    0\n}\n";
    let check = |head: &str| -> Vec<String> {
        let src = format!("{head}use std::buf::{{Buf}};\n{main}");
        let (code, _, err) = run("u.weir", &src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{src}");
        err.lines().map(str::to_string).collect()
    };
    let use_hint = "error[S-Inline]: `#[inline]` on a `use`, which is no call";
    let two = check("#[inline]\n#[inline]\n");
    assert_eq!(two.len(), 2, "{two:?}");
    assert!(
        two[0].starts_with(&format!("u.weir:1:1: {use_hint}"))
            && two[1].starts_with(&format!("u.weir:2:1: {use_hint}")),
        "{two:?}"
    );
    assert_eq!(
        check("#[inline]\n#[test]\n"),
        ["u.weir:1:1: error[S-Parse]: a `use` takes no attribute"]
    );
    let index = check("a[0]\n");
    assert!(
        index[0].starts_with("u.weir:1:1: error[S-Parse]: expected an item (")
            && index[0].ends_with("found `a`"),
        "{index:?}"
    );
}

/// `weir fmt` leaves a comment inside an attribute's brackets where it is: only one before an
/// attribute, or after the run, is the member's doc comment it moves first. A comment after the
/// run's last attribute keeps the run as written; one after the member's first token does not.
#[test]
fn fmt_keeps_a_doc_line_inside_an_attribute() {
    let main = "\nfn main() -> Int {\n    0\n}\n";
    for (src, want) in [
        (
            "#[inline(always)\n/// Inside.\n]\nfn f() -> Int {\n    1\n}\n",
            None,
        ),
        ("#[inline]\n#[test] // keep\nfn t() {}\n", None),
        (
            "#[inline]\n#[test]\nfn // c\nt() {}\n",
            Some("#[test]\n#[inline]\nfn // c\nt() {}\n"),
        ),
    ] {
        let src = format!("{src}{main}");
        let want = want.map_or(src.clone(), |w| format!("{w}{main}"));
        let (code, out, err) = run("inside.weir", &src, &["fmt"]);
        assert_eq!((code, out), (0, want), "{err}");
    }
}

/// `weir build` lowers a `let` of a borrowed owner (`let m = &mut a`) at the region its checked
/// type's brand names, which the check records per memo entry (`Literals::let_ty`, decision
/// 3934); without that record `*m` names no region and the program is outside the native slice
/// (mutation survivor, decision 3940). A-home-borrowed-owner-let-region's program.
#[test]
fn build_lowers_a_borrowed_owner_let_at_its_brand() {
    let src = "fn main[al: Alloc]() -> Int {\n    let a = arena[al]();\n    let m = &mut a;\n    let r: Ref[m] Int = alloc_ref(*m, 5);\n    *r\n}\n";
    let (code, _, err) = run("owner-let.w", src, &["build", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
}

/// A handler whose clause holds its continuation in a queue, so a callback performing `yld`
/// suspends (a clause that only resumes in tail position runs in place, decision 11020).
const QUEUED_SUM: &str = "use std::sched::{drop_empty, pop, push, queue};\neffect Ys { linear fn yld(x: Int); }\nhandler Sum(mut acc: Int, mut q: Queue<Unit, linear>) for Ys { fn yld(x: Int) cont k { self.acc +%= x; push(self.q, k); let j = pop(self.q); resume j(()) } finally { drop_empty(self.q) } }\n";

/// `weir build` names an item specialised past `INSTANCE_NOTE` and suggests `dyn` (advrev2
/// CostModel finding 5: wrapping a callback that may suspend doubles the instances per level);
/// `--instances` prints every item's count.
#[test]
fn build_reports_instance_blowup() {
    let mut src = String::from(QUEUED_SUM);
    for i in 0..7 {
        let j = i + 1;
        src += &format!(
            "fn a{i}(f: fn(Int), n: Int) {{ a{j}(f, n); a{j}(|x: Int| f(x +% {i}), n +% 1) }}\n"
        );
    }
    src += "fn a7(f: fn(Int), n: Int) { f(n); f(n +% 1) }\nfn main() -> Int { with g = Sum(0, queue()) { a0(|x: Int| g.yld(x), 0); 0 } }\n";
    let ll = ["build", "--emit-llvm", "-o", "out.ll"];
    let (code, _, err) = run("blowup.weir", &src, &ll);
    assert_eq!(code, 0, "{err}");
    assert!(
        err.contains("note: `a7` has 128 native instances") && err.contains("Box<dyn Fn"),
        "{err}"
    );
    let (code, _, err) = run("blowup.weir", &src, &[&ll[..], &["--instances"]].concat());
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("instances: `a0` 1\n"), "{err}");
}

/// The note is for an item past `INSTANCE_NOTE` (64): one at exactly 64 gets none.
#[test]
fn build_instance_note_starts_past_64() {
    let src = include_str!("cli/instances-at-note-line.weir");
    let ll = ["build", "--emit-llvm", "-o", "out.ll"];
    let (code, _, err) = run("at64.weir", src, &[&ll[..], &["--instances"]].concat());
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("instances: `a6` 64\n"), "{err}");
    let (code, _, err) = run("at64.weir", src, &ll);
    assert_eq!((code, err.as_str()), (0, ""));
}

/// An arena moved through a by-value call keeps its region: `rda`, borrowing it before and
/// after the move, is one native instance.
#[test]
fn build_instances_arena_moved_through_call_is_one_region() {
    let src = include_str!("cli/instances-arena-moved-through-call.w");
    let args = ["build", "--emit-llvm", "-o", "out.ll", "--instances"];
    let (code, _, err) = run("moved.w", src, &args);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("instances: `rda` 1\n"), "{err}");
}

/// An arena passed by value takes the region its caller passed: `rda`, borrowing it in the
/// caller and in the callee, is one native instance.
#[test]
fn build_instances_arena_param_borrowed_in_callee_is_one_region() {
    let src = include_str!("cli/instances-arena-param-borrowed.w");
    let args = ["build", "--emit-llvm", "-o", "out.ll", "--instances"];
    let (code, _, err) = run("param.w", src, &args);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("instances: `rda` 1\n"), "{err}");
}

/// A generic recursing with literals that capture its callback is specialised a fixed number of
/// levels before its unspecialised instance takes over (`LowerCtx::specialises`): five
/// instances each of tests/native/callback_effects_distinct.weir's `grow`, `guard` and `boxed`.
#[test]
fn build_instances_recursion_with_capturing_literals_is_bounded() {
    let src = include_str!("native/callback_effects_distinct.weir");
    let args = ["build", "--emit-llvm", "-o", "out.ll", "--instances"];
    let (code, _, err) = run("distinct.weir", src, &args);
    assert_eq!(code, 0, "{err}");
    for item in ["boxed", "grow", "guard"] {
        assert!(
            err.contains(&format!("instances: `{item}` 5\n")),
            "{item}: {err}"
        );
    }
}

/// The note counts what a `dyn` parameter folds: a generic instantiated at 125 choices of type
/// arguments, each under one handler tuple, gets none, and `--instances` prints all 125; the
/// same generic taking a callback gets the note once one of its type choices passes the line.
#[test]
fn build_instance_note_leaves_type_arguments_out() {
    let mut src = String::from("trait T { fn v(&self) -> Int; }\n");
    for i in 0..5 {
        src += &format!("struct S{i} {{}}\nimpl T for S{i} {{ fn v(&self) -> Int {{ {i} }} }}\n");
    }
    src += "fn g<A: T, B: T, C: T>(a: &A, b: &B, c: &C) -> Int { a.v() +% b.v() +% c.v() }\n";
    src += "fn main() -> Int {\n    let n = 0;\n";
    for (a, b, c) in (0..125).map(|i| (i / 25, i / 5 % 5, i % 5)) {
        src += &format!("    n = n +% g(&S{a} {{}}, &S{b} {{}}, &S{c} {{}});\n");
    }
    src += "    n\n}\n";
    let ll = ["build", "--emit-llvm", "-o", "out.ll"];
    let (code, _, err) = run("types.weir", &src, &ll);
    assert_eq!(code, 0, "{err}");
    assert!(!err.contains("native instances"), "{err}");
    let (code, _, err) = run("types.weir", &src, &[&ll[..], &["--instances"]].concat());
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("instances: `g` 125\n"), "{err}");

    let mut src = String::from(QUEUED_SUM);
    for i in 0..7 {
        let j = i + 1;
        src += &format!(
            "fn a{i}<X: copy>(f: fn(Int), n: Int, x: X) {{ a{j}(f, n, x); a{j}(|y: Int| f(y +% {i}), n +% 1, x) }}\n"
        );
    }
    src += "fn a7<X: copy>(f: fn(Int), n: Int, _x: X) { f(n); f(n +% 1) }\nfn main() -> Int { with g = Sum(0, queue()) { a0(|x: Int| g.yld(x), 0, 1); a0(|x: Int| g.yld(x), 0, true); 0 } }\n";
    let (code, _, err) = run("both.weir", &src, &ll);
    assert_eq!(code, 0, "{err}");
    assert!(
        err.contains(
            "note: `a7` has 128 native instances under one choice of its type arguments (256 over all)"
        ),
        "{err}"
    );
}

/// `weir build` refuses compiler options it would not run (decisions 3857, 3858): `--remarks`
/// without `-O`, where no vectorizer runs; `--remarks`, `--target-cpu` or `--target-feature`
/// with `--emit-llvm`, which runs no clang; and a feature that is not `+name` or `-name`.
#[test]
fn build_refuses_options_it_would_not_run() {
    let src = "fn main() -> Int { 0 }\n";
    for args in [
        &["build", "--remarks"][..],
        &["build", "-O", "--remarks", "--emit-llvm"],
        &["build", "--target-cpu", "x86-64-v3", "--emit-llvm"],
        &["build", "--target-feature", "+avx2", "--emit-llvm"],
        &["build", "--target-feature", "avx2"],
    ] {
        let (code, _, err) = run("opts.w", src, args);
        assert_eq!(code, 2, "{args:?}: {err}");
    }
}

/// `weir build --emit-llvm` honours `--tsan` and `-g` as a build does: the IR marks every
/// function `sanitize_thread` and carries `!dbg` locations only when asked (`cli.rs` `emit`;
/// kills its "delete field sanitizer/locations from struct EmitOpts" mutants).
#[test]
fn emit_llvm_carries_the_sanitizer_and_debug_locations() {
    let src = "fn main() -> Int { 0 }\n";
    let ir = |args: &[&str]| {
        let (code, out, err) = run(
            "emit-opts.w",
            src,
            &[&["build", "--emit-llvm"], args].concat(),
        );
        assert_eq!(code, 0, "{args:?}: {err}");
        out
    };
    let plain = ir(&[]);
    assert!(
        !plain.contains("sanitize_thread") && !plain.contains("!dbg"),
        "{plain}"
    );
    let tsan = ir(&["--tsan"]);
    assert!(tsan.contains("sanitize_thread"), "{tsan}");
    let dbg = ir(&["-g"]);
    assert!(dbg.contains("!dbg"), "{dbg}");
}

/// Off Linux on x86_64 and aarch64 the runtime installs no confinement, so `weir build --confine`
/// is refused before anything compiles rather than linking a binary that runs unconfined.
#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
#[test]
fn build_confine_is_refused_where_nothing_confines() {
    let (code, _, err) = run(
        "confine.w",
        "fn main() -> Int { 0 }\n",
        &["build", "--confine"],
    );
    assert_ne!(code, 0, "{err}");
    assert!(err.contains(weir::native::confine::UNSUPPORTED), "{err}");
}

/// clang is handed `-gline-tables-only` for `weir build -g` alone: its binary carries a
/// `.debug_line` section, a plain or `-O` build's none.
#[test]
fn build_g_alone_links_line_tables() {
    let dir = Scratch::new("cli-line-tables");
    std::fs::write(dir.join("m.w"), "fn main() -> Int { 0 }\n").expect("write m.w");
    for (flag, lines) in [(None, false), (Some("-g"), true), (Some("-O"), false)] {
        let mut args = vec!["build", "m.w", "-o", "m"];
        args.extend(flag);
        let (code, _, err) = weir_in(dir.path(), &args);
        assert_eq!(code, 0, "{flag:?}: {err}");
        let bin = std::fs::read(dir.join("m")).expect("read m");
        let has = bin.windows(11).any(|w| w == b".debug_line");
        assert_eq!(has, lines, "{flag:?}");
    }
}

/// `weir build --confine` (systems.md §26): the help names it; it is refused beside `--tsan` and
/// by every command but `build`; `--emit-llvm` shows C `main` calling `weir_rt_confine` with the
/// authority's bits after `weir_rt_init`, which an unconfined build never calls, and the build's
/// note names what the program holds and what the kernel refuses it.
#[test]
fn build_confine_help_refusals_and_authority() {
    let (code, help, _) = weir_root(&["build", "--help"]);
    assert_eq!(code, 0);
    assert!(
        help.contains("--confine") && help.contains("seccomp, Landlock"),
        "{help}"
    );
    let src = "fn main() -> Int { 0 }\n";
    let (code, _, err) = run("confine.w", src, &["build", "--confine", "--tsan"]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`--confine` and `--tsan` exclude each other"),
        "{err}"
    );
    for cmd in ["run", "check", "test"] {
        let (code, _, err) = run("confine.w", src, &[cmd, "--confine"]);
        assert_eq!(code, 2, "{cmd}: {err}");
        assert!(err.contains("has no option `--confine`"), "{cmd}: {err}");
    }
    let (code, plain, err) = run("confine.w", src, &["build", "--emit-llvm"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        !plain.contains("weir_rt_confine") && err.is_empty(),
        "{err}"
    );
    let (code, ir, err) = run("confine.w", src, &["build", "--emit-llvm", "--confine"]);
    assert_eq!(code, 0, "{err}");
    let init = ir
        .find("call void @weir_rt_init(")
        .expect("C main starts the runtime");
    let confine = (ir.find("call void @weir_rt_confine(i64 0)")).expect("and confines it");
    assert!(init < confine, "{ir}");
    assert_eq!(
        err,
        "note: --confine: the program holds nothing; refused: network, files, process creation, io_uring, metadata writes\n"
    );
    // A program reading a file through std's `Fs` holds files (bit 2), not the network.
    let fs = "use std::fs::{Blocking, cwd};\n\
              fn main() -> Int with Sys {\n    let n = 0;\n    with Blocking {\n        n = match cwd() { Ok(_) => 1, Err(_) => 2 };\n    };\n    n\n}\n";
    let (code, ir, err) = run("confine.weir", fs, &["build", "--emit-llvm", "--confine"]);
    assert_eq!(code, 0, "{err}");
    assert!(ir.contains("call void @weir_rt_confine(i64 2)"), "{err}");
    assert!(
        err.contains("the program holds files; refused: network,"),
        "{err}"
    );
}

/// The sections of a `weir build --manifest` after its trusted code: what is checked and by what,
/// and what the build does not compute (systems.md §26.7).
const MANIFEST_TAIL: &str = "checked
  verdict `weir check` accepted the program: its elaborated Core W satisfies every rule of docs/core.md §3
  backend the native code's only evidence is the differential of the interpreter against native binaries (tests/native.rs); no proof covers lowering, LLVM or clang
  guarantees what each guarantee rests on, proved, model-diffed, monitored or rules only: docs/guarantees.md
not computed here
  certified whether the program is inside the Lean model's certified fragment: `just certify <file>`
  paths the directories a held `files` class reaches are the working directory, the `--dir` preopens and the directories of the paths its arguments name, known only then
";

/// `weir build <args> <file> --manifest`, run from the repository root on `file` (a path from
/// it), the binary and the manifest written in a scratch directory: the manifest, with the
/// compiler's version and each source digest normalised.
fn manifest_of(file: &str, args: &[&str]) -> String {
    let dir = Scratch::new("cli-manifest");
    let (bin, at) = (dir.join("a.out"), dir.join("manifest.txt"));
    let (bin, at) = (bin.to_string_lossy(), at.to_string_lossy());
    let mut all = vec!["build", "-o", &bin, "--manifest", &at];
    all.extend(args);
    all.push(file);
    let (code, _, err) = weir_in(Path::new(ROOT), &all);
    assert_eq!(code, 0, "{err}");
    let text = std::fs::read_to_string(&*at).expect("the manifest is written");
    (text.lines())
        .map(|l| match l.split_once(" sha256 ") {
            _ if l.starts_with("  compiler weir ") => "  compiler weir <version>".to_string(),
            Some((file, digest)) if digest.len() == 64 => format!("{file} sha256 <digest>"),
            _ => l.to_string(),
        })
        .map(|l| l + "\n")
        .collect()
}

/// `weir build` takes clang's levels under clang's names, `-O` being `-O2`: each builds
/// examples/hello.weir to a binary printing the same line, whose manifest names the level, the
/// last level given winning. The IR's functions carry `optsize` at `-Os` and `minsize` at `-Oz`
/// alone, without which clang compiles `.ll` at either as `-O2` does. Another `-O…` is refused.
#[test]
fn build_takes_clangs_levels_by_name() {
    let dir = Scratch::new("cli-opt-levels");
    let (bin, at) = (dir.join("hello"), dir.join("manifest.txt"));
    let built = |flags: &[&str]| {
        let (bin_arg, at_arg) = (bin.to_string_lossy(), at.to_string_lossy());
        let mut args = vec!["build", "-o", &bin_arg, "--manifest", &at_arg];
        args.extend(flags);
        args.push("examples/hello.weir");
        let (code, _, err) = weir_in(Path::new(ROOT), &args);
        assert_eq!(code, 0, "{flags:?}: {err}");
        let manifest = std::fs::read_to_string(&at).expect("the manifest is written");
        let profile = (manifest.lines())
            .find_map(|l| l.strip_prefix("  profile "))
            .expect("a profile line")
            .to_string();
        let run = Command::new(&bin).output().expect("runs the binary");
        assert!(run.status.success(), "{flags:?}: {:?}", run.status);
        (profile, String::from_utf8_lossy(&run.stdout).into_owned())
    };
    let (profile, hello) = built(&[]);
    assert_eq!(profile, "-O0");
    assert!(!hello.is_empty());
    assert_eq!(built(&["-O"]), ("-O2".to_string(), hello.clone()));
    for level in ["-O0", "-O1", "-O2", "-O3", "-Os", "-Oz"] {
        assert_eq!(built(&[level]), (level.to_string(), hello.clone()));
        let (code, ir, err) = weir_root(&["build", level, "--emit-llvm", "examples/hello.weir"]);
        assert_eq!(code, 0, "{level}: {err}");
        let sized = |attr: &str| {
            (ir.lines().filter(|l| l.starts_with("define ")))
                .filter(|l| l.split(' ').any(|w| w == attr))
                .count()
        };
        let want = match level {
            "-Os" => (true, false),
            "-Oz" => (true, true),
            _ => (false, false),
        };
        assert_eq!(
            (sized("optsize") > 0, sized("minsize") > 0),
            want,
            "{level}"
        );
        // `main` and what it calls, beyond the emitter's own always-inlined helpers.
        assert!(!want.0 || sized("optsize") > 1, "{level}: {ir}");
    }
    assert_eq!(built(&["-O3", "-O", "-Os"]).0, "-Os");
    assert_eq!(built(&["-Os", "-O0"]).0, "-O0");
    for bad in ["-O4", "-Ofast", "-Og", "-O22"] {
        let (code, _, err) = weir_root(&["build", bad, "examples/hello.weir"]);
        assert_eq!(code, 2, "{bad}: {err}");
        assert!(
            err.contains(&format!("has no optimisation level `{bad}`")) && err.contains("`-Oz`"),
            "{bad}: {err}"
        );
    }
}

/// `weir build --manifest` of a program with no trusted surface: every trusted section `none`,
/// no device class, nothing enforced; `--manifest` describes a binary, so `--emit-llvm` refuses it.
#[test]
fn build_manifest_of_a_program_trusting_nothing() {
    let got = manifest_of("examples/hello.weir", &[]);
    let want = "weir build manifest
program
  entry examples/hello.weir
  package none
  compiler weir <version>
  source examples/hello.weir sha256 <digest>
  profile -O0
  debug-info none
  sanitizer none
  claims stated
  cpu clang's default
  target-features none
  cpu-features-assumed none
  link-libs none
root authority
  main-takes Stdout
  device-classes none
  enforced no: listed only (--confine has the kernel enforce it)
trusted code reached from main
  unsafe-program none
  unsafe-dependency none
  unsafe-std none
  linked-extern none
  foreign-effect none
  extern-row none
";
    assert_eq!(got, format!("{want}{MANIFEST_TAIL}"));
    let (code, _, err) = run(
        "m.w",
        "fn main() -> Int { 0 }\n",
        &["build", "--emit-llvm", "--manifest", "m.txt"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`--manifest` describes a binary, which `--emit-llvm` does not build"),
        "{err}"
    );
}

/// The manifest names the claims mode a build was given (stated unless asked, above), and the
/// two flags choosing another exclude each other.
#[test]
fn build_manifest_names_the_claims_mode() {
    for (flag, line) in [
        ("--assume-claims", "  claims assumed (--assume-claims)\n"),
        ("--check-claims", "  claims checked (--check-claims)\n"),
    ] {
        let got = manifest_of("examples/hello.weir", &[flag, flag]);
        assert!(got.contains(line), "{flag}: {got}");
    }
    let (code, _, err) = run(
        "m.w",
        "fn main() -> Int { 0 }\n",
        &["build", "--check-claims", "--assume-claims"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`--assume-claims` and `--check-claims` exclude each other"),
        "{err}"
    );
}

/// A packaged program's manifest names its package and hashes its dependency's file too; std's
/// `unsafe` blocks are listed apart from the program's. `--manifest` is given once.
#[test]
fn build_manifest_names_the_package_and_its_dependency() {
    let got = manifest_of("examples/pkg/shop/main.weir", &[]);
    let head = "weir build manifest
program
  entry examples/pkg/shop/main.weir
  package shop
  compiler weir <version>
  source examples/pkg/shop/main.weir sha256 <digest>
  source examples/pkg/shop/../geometry/area.weir sha256 <digest>
";
    assert!(got.starts_with(head), "{got}");
    assert!(
        got.contains(
            "\n  unsafe-program none\n  unsafe-dependency none\n  unsafe-std <std>/buf.weir "
        ),
        "{got}"
    );
    let (code, _, err) = run(
        "m.w",
        "fn main() -> Int { 0 }\n",
        &["build", "--manifest", "a.txt", "--manifest", "b.txt"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("`--manifest` given twice"), "{err}");
}

/// The manifest of examples/ffi/sqlite: each linked extern `main` reaches with its symbol, row
/// and line, the foreign effect `main` takes with its `link` handler, the program's one `unsafe`
/// block, and the build's options (`-O`, `--link-lib sqlite3`).
#[test]
fn build_manifest_lists_linked_externs_and_foreign_effects() {
    let got = manifest_of(
        "examples/ffi/sqlite/sqlite.weir",
        &["-O", "--link-lib", "sqlite3"],
    );
    let at = "examples/ffi/sqlite/sqlite3.weir";
    let linked: String = [
        ("sqlite3_open", 53),
        ("sqlite3_close", 58),
        ("sqlite3_prepare_v2", 60),
        ("sqlite3_bind_int64", 68),
        ("sqlite3_bind_text", 75),
        ("sqlite3_step", 83),
        ("sqlite3_column_int64", 85),
        ("sqlite3_column_text", 90),
        ("sqlite3_column_bytes", 95),
        ("sqlite3_finalize", 100),
    ]
    .iter()
    .map(|(s, line)| {
        format!("  linked-extern sqlite3::{s} link \"{s}\" with {{block}} at {at}:{line}\n")
    })
    .collect();
    let want = format!(
        "weir build manifest
program
  entry examples/ffi/sqlite/sqlite.weir
  package none
  compiler weir <version>
  source examples/ffi/sqlite/sqlite.weir sha256 <digest>
  source {at} sha256 <digest>
  profile -O2
  debug-info none
  sanitizer none
  claims stated
  cpu clang's default
  target-features none
  cpu-features-assumed none
  link-libs sqlite3
root authority
  main-takes sqlite3::Sqlite, Stdout
  device-classes none
  enforced no: listed only (--confine has the kernel enforce it)
trusted code reached from main
  unsafe-program {at} 1
  unsafe-dependency none
  unsafe-std none
{linked}  foreign-effect sqlite3::Sqlite link handler sqlite3::SqliteLib at {at}:115
  extern-row none
{MANIFEST_TAIL}"
    );
    assert_eq!(got, want);
}

/// The manifest of a confined program holding files (tests/native/confine_files.weir): the
/// device class its lowered ops add up to, enforced, and the linked C `open` it trusts.
#[test]
fn build_manifest_of_a_confined_program_holding_files() {
    let got = manifest_of("tests/native/confine_files.weir", &["--confine"]);
    let want = "weir build manifest
program
  entry tests/native/confine_files.weir
  package none
  compiler weir <version>
  source tests/native/confine_files.weir sha256 <digest>
  profile -O0
  debug-info none
  sanitizer none
  claims stated
  cpu clang's default
  target-features none
  cpu-features-assumed none
  link-libs none
root authority
  main-takes Sys, Panic
  device-classes files
  enforced yes (--confine: seccomp, Landlock)
trusted code reached from main
  unsafe-program none
  unsafe-dependency none
  unsafe-std none
  linked-extern c_open link \"open\" with {} at tests/native/confine_files.weir:7
  foreign-effect none
  extern-row none
";
    assert_eq!(got, format!("{want}{MANIFEST_TAIL}"));
}

#[test]
fn elaborate_core_w_exits_zero_and_prints_program() {
    let src = "fn main() -> Int { 42 }\n";
    let (code, out) = weir("elab.w", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out, "fn main() -> Int { 42 }\n");
}

#[test]
fn elaborate_and_check_surface_parse_error() {
    let src = "fn main(\n";
    let (code, _, err) = run("bad.weir", src, &["elaborate", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains(": error[S-Parse]: "), "{err}");

    let (code, _, err) = run("bad.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("bad.weir:") && err.contains(": error[S-Parse]: "),
        "{err}"
    );
}

/// `main` and a `#[test]` take an inline hint as any function does (Weir code may call both), the
/// hint written before or after `#[test]`: the program is accepted, elaborates with the hint on
/// each, and runs under `weir run` and `weir test`.
#[test]
fn a_hinted_main_and_hinted_tests_run() {
    let src = "#[inline(never)]\nfn main() -> Int {\n    helper()\n}\n\nfn helper() -> Int {\n    7\n}\n\n\
               #[test]\n#[inline]\nfn first() {}\n\n#[inline(always)]\n#[test]\nfn second() {\n    let _x = main();\n}\n";
    let (code, out, err) = run("hinted.weir", src, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let (code, out, err) = run("hinted.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{err}");
    for want in [
        "#[inline(never)]\nfn main",
        "#[test]\n#[inline]\nfn first",
        "#[test]\n#[inline(always)]\nfn second",
    ] {
        assert!(out.contains(want), "{want} in {out}");
    }
    let (code, out, err) = run("hinted.weir", src, &["run"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 7\ntrace: \n"),
        "{err}"
    );
    let (code, out, err) = run("hinted.weir", src, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "test first: ok\ntest second: ok\n2 tests: 2 passed, 0 failed\n"
        ),
        "{err}"
    );
}

/// One surface program with each inline hint on a clause, a trait impl's method, a provided
/// method, an inherent method, a generic, a function, `main` and a test, through every layer
/// (design decision 95): it checks, runs, tests and is `weir fmt`'s own text; `weir elaborate`
/// keeps every hint; `weir build -O --emit-llvm` writes each on its units' `define`s; the `-O`
/// binary prints `weir run`'s outcome; and `weir doc` and the blessed `.iface` are byte-equal
/// to those of the program with every hint removed.
const EVERY_LAYER: &str = "//! Every inline hint through every layer.

use std::test::{assert};

effect Ask {
    fn get() -> Int;
    fallible fn maybe() -> Int;
}

handler Fixed for Ask {
    #[inline(always)]
    fn get() {
        5
    }
    #[inline(never)]
    fallible fn maybe() {
        6
    }
}

pub trait Gauge {
    fn level(&self) -> Int;
    /// Twice the level.
    #[inline]
    fn doubled(&self) -> Int {
        self.level() *% 2
    }
}

pub struct Tank {
    v: Int,
}

impl Gauge for Tank {
    #[inline(never)]
    fn level(&self) -> Int {
        self.v
    }
}

impl Tank {
    /// Half the volume.
    #[inline(always)]
    pub fn half(&self) -> Int {
        self.v / 2
    }
}

/// The first of two.
#[inline(never)]
pub fn first<T: copy>(a: T, _b: T) -> T {
    a
}

/// Doubles `x`.
#[inline]
pub fn double(x: Int) -> Int {
    x *% 2
}

#[inline(always)]
fn ask() -> Int with Ask {
    get() +% maybe()
}

#[inline(never)]
fn main() -> Int {
    let t = Tank { v: 10 };
    let one = if first(true, false) { 1 } else { 0 };
    double(first(3, 4)) +% one +% t.doubled() +% t.half() +% with Fixed { ask() }
}

#[test]
#[inline(always)]
fn sums() with Panic {
    assert(main() == 43, \"sum\");
}
";

#[test]
fn an_inline_hinted_program_through_every_layer() {
    let dir = Scratch::new("cli-inline-layers");
    let (hinted, plain) = (dir.join("hinted"), dir.join("plain"));
    let stripped: String = (EVERY_LAYER.lines())
        .filter(|l| !l.trim_start().starts_with("#[inline"))
        .map(|l| format!("{l}\n"))
        .collect();
    for (at, src) in [(&hinted, EVERY_LAYER), (&plain, stripped.as_str())] {
        std::fs::create_dir_all(at).expect("mkdir");
        std::fs::write(at.join("weir.pkg"), "package layers\n").expect("write weir.pkg");
        std::fs::write(at.join("layers.weir"), src).expect("write program");
    }
    let file = "layers.weir";
    // A package's module is checked against its `.iface`, so each is blessed first.
    for at in [&hinted, &plain] {
        let (code, _, err) = weir_in(at, &["interface", "--bless", file]);
        assert_eq!(code, 0, "{err}");
    }
    let iface = |at: &Path| std::fs::read_to_string(at.join("layers.iface")).expect("blessed");
    assert_eq!(iface(&hinted), iface(&plain));
    let ok = |args: &[&str], want: &str| {
        let (code, out, err) = weir_in(&hinted, &[args, &[file]].concat());
        assert_eq!((code, out.as_str()), (0, want), "{args:?}: {err}");
    };
    ok(&["check"], "ok\n");
    let outcome = "outcome: value 43\ntrace: \n";
    ok(&["run"], outcome);
    ok(&["test"], "test sums: ok\n1 tests: 1 passed, 0 failed\n");
    ok(&["fmt", "--check"], "");

    let (code, out, err) = weir_in(&hinted, &["elaborate", file]);
    assert_eq!(code, 0, "{err}");
    let count = |hint: &str| out.lines().filter(|l| l.trim() == hint).count();
    let forms = (
        count("#[inline]"),
        count("#[inline(always)]"),
        count("#[inline(never)]"),
    );
    assert_eq!(forms, (2, 4, 4), "{out}");

    let (code, ir, err) = weir_in(&hinted, &["build", "-O", "--emit-llvm", file]);
    assert_eq!(code, 0, "{err}");
    for (unit, mark, n) in [
        ("cl_Fixed__layers__layers_get.", " alwaysinline {", 1),
        ("cl_Fixed__layers__layers_maybe.", " noinline {", 1),
        ("fn_Gauge__layers__layers__doubled_", " inlinehint {", 1),
        ("cl_Gauge__layers__layers__Tank__", " noinline {", 1),
        ("fn_Tank__layers__layers__half.", " alwaysinline {", 1),
        ("fn_first__layers__layers_", " noinline {", 2),
        ("fn_double__layers__layers.", " inlinehint {", 1),
        ("fn_ask__layers__layers.", " alwaysinline {", 1),
        ("fn_main.", " noinline {", 1),
    ] {
        let defines: Vec<&str> = (ir.lines())
            .filter(|l| l.starts_with("define") && l.contains(&format!("@w.{unit}")))
            .collect();
        assert_eq!(defines.len(), n, "{unit}: {defines:?}");
        assert!(
            defines.iter().all(|l| l.ends_with(mark)),
            "{unit}: {defines:?}"
        );
    }

    let (code, _, err) = weir_in(&hinted, &["build", "-O", "-o", "layers", file]);
    assert_eq!(code, 0, "{err}");
    let ran = Command::new(hinted.join("layers"))
        .env("WEIR_RT", "--report")
        .output_within(common::RUN_LIMIT)
        .expect("run the binary");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), outcome);

    let (doc, plain_doc) = (
        weir_in(&hinted, &["doc", file]),
        weir_in(&plain, &["doc", file]),
    );
    assert_eq!(doc.0, 0, "{}", doc.2);
    assert!(!doc.1.contains("#[inline"), "{}", doc.1);
    assert_eq!(doc, plain_doc);
}

/// Each inline hint of `tests/surface/accept/A-inline-hints.weir` reaches the Core W `fn` or
/// clause its declaration lowers to (surface.md §3): a function's and a generic's one `fn`, an
/// inherent method's `T__m`, a provided method's `Tr__m`, a trait impl's method's clause of the
/// impl's handler and every kind of handler clause, each form; nothing else is hinted.
/// `weir elaborate` prints exactly `tests/cli/inline-hints.elab`, but for the number in a closure's
/// name (`Clo__N_1`), which counts std's items.
#[test]
fn elaborate_carries_each_inline_hint_to_its_unit() {
    let path = "tests/surface/accept/A-inline-hints.weir";
    let (code, out, err) = weir_in(Path::new(ROOT), &["elaborate", path]);
    assert_eq!(code, 0, "{err}");
    let want =
        std::fs::read_to_string(format!("{ROOT}/tests/cli/inline-hints.elab")).expect("fixture");
    let unnumbered = |text: &str| {
        let mut parts = text.split("Clo__");
        let first = parts.next().unwrap_or_default().to_owned();
        parts.fold(first, |out, part| {
            out + "Clo__N" + part.trim_start_matches(|c: char| c.is_ascii_digit())
        })
    };
    assert_eq!(unnumbered(&out), unnumbered(&want));
}

/// A borrow of a struct passed where `&[u8]` is declared is no array or `Buf` the surface
/// unsizes to a view: the call's W-Type names the declared view and the struct.
#[test]
fn a_borrowed_struct_where_a_view_is_declared_is_not_unsized() {
    let src = "struct Pair {\n    x: u8,\n}\n\nfn size(s: &[u8]) -> usize {\n    s.len()\n}\n\nfn main() -> Int {\n    let p = Pair { x: 1 };\n    if size(&p) == 0 { 1 } else { 0 }\n}\n";
    let (code, _, err) = run("pair.weir", src, &["check", "--format", "short"]);
    assert_eq!(
        (code, errors_only(&err).as_str()),
        (
            1,
            "pair.weir:11:13: error[W-Type]: expected `&[u8]`, found `&Pair`\n"
        )
    );
}

/// `weir elaborate` of a std module prints its own items, and the modules every surface program
/// loads (`Program::implicit_files`: those it `use`s itself and those they load among them) only
/// when the rest names one of their items: `std::process` names none, so its text is its
/// `from` and two consts; `std::result` `use`s `std::string`, one of them, so its text holds `std::char`'s too.
#[test]
fn elaborating_a_std_module_prints_the_implicit_modules_only_when_named() {
    let (code, out, err) = weir_in(Path::new(ROOT), &["elaborate", "std/process.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "pub const fn ExitCode__from(code: u8) -> ExitCode { ExitCode { code: code } }\n\n\
             pub const ExitCode__SUCCESS: ExitCode = ExitCode { code: 0u8 };\n\n\
             pub const ExitCode__FAILURE: ExitCode = ExitCode { code: 1u8 };\n"
        ),
        "{err}"
    );
    let (code, out, err) = weir_in(Path::new(ROOT), &["elaborate", "std/result.weir"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.contains("\npub fn char__from_digit("),
        "{} lines",
        out.lines().count()
    );
}

/// A closure literal's row takes `Free` only for a value its body destroys that may free
/// (decision 8433): not for `Int`s, a `String` it borrows from a capture, a `copy` type
/// parameter beside one bounded `drops {Alloc}`, or one bounded `drops {}`; and one `Free`,
/// where the function's row holds `Free` alone.
#[test]
fn elaborate_closure_row_takes_free_only_when_destroying() {
    let src = "use std::string::String;
fn apply<A, F: Fn(A) -> Int>(f: F, x: A) -> Int with F::E { f.call(x) }
fn ge<T: drops {}>(t: T) -> Int with Alloc { let b = Box::new(1); apply(|x: T| 5, t) +% *b }
fn gu<T: drops {Alloc}, U: copy>(t: T, u: U) -> Int with Alloc { apply(|x: U| 5, u) }
fn main() -> Int with Alloc {
    let s = String::from_str(\"ab\");
    apply(|x: Int| x +% 1, 3) +% apply(|x: Int| x +% s.byte_len().wrap::<Int>(), 3) +% ge(4) +% gu(String::from_str(\"c\"), 6)
}
";
    let (code, out) = weir("nofree.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out.matches("\nhandler Fn1__std__fun__Clo__").count(),
        4,
        "{out}"
    );
    assert!(
        !out.contains("__cr_Free") && !out.contains("Fn1__std__fun__row_Free"),
        "{out}"
    );

    let src = "use std::string::String;
fn apply<A, F: Fn(A) -> Int>(f: F, x: A) -> Int with F::E { f.call(x) }
fn len(s: String) -> Int with Free { apply(|t: String| t.byte_len().wrap::<Int>(), s) }
fn main() -> Int with Alloc { len(String::from_str(\"abc\")) }
";
    let (code, out) = weir("free.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    // The literal is the first of `len`, whatever item number `len` has (`Clo__I_N`).
    assert!(
        (out.lines()).any(|l| l.starts_with("handler Fn1__std__fun__Clo__")
            && l.contains("_1[__cr_Free: Free] for ")),
        "{out}"
    );
}

/// Up to 32 cases an integer test is a chain in the order of the first arm taking each; past
/// that, a search over the sorted values. A 32-case `match` written in descending order tests
/// `31` first.
#[test]
fn elaborate_int_chain_keeps_arm_order() {
    let mut src = String::from("fn f(n: u8) -> Int {\n    match n {\n");
    for i in (0..32).rev() {
        src += &format!("        {i} => {i},\n");
    }
    src += "        _ => 99,\n    }\n}\n\nfn main() -> Int {\n    f(0u8)\n}\n";
    let (code, out) = weir("chain.weir", &src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    let at = |v: &str| out.find(&format!("__p1 == {v}u8")).expect(v);
    assert!(at("31") < at("0"), "{out}");
}

/// Variants no arm names share one Core W arm (decision 566); a `_` over a `copy` payload needs
/// no slot of its own to drop, so it does not split them (`needs_wild_slots`).
#[test]
fn elaborate_copy_wilds_share_one_arm() {
    let src = "enum E: copy {\n    A(Int),\n    B(Int),\n    C(Int),\n}\n\n\
               fn f(e: E) -> Int {\n    match e {\n        A(x) => x,\n        _ => 0,\n    }\n}\n\n\
               fn main() -> Int {\n    f(B(1))\n}\n";
    let (code, out) = weir("wilds.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("B(_) | C(_) => 0,"), "{out}");
}

/// A local named like a built-in takes `__` in Core W, so it shadows none of the calls
/// elaboration writes (`unbox` for `Box::into_inner`); one named like a user function keeps its
/// name (`Env::local_name`).
#[test]
fn elaborate_local_named_like_a_builtin_takes_underscores() {
    let src = "fn helper() -> Int {\n    1\n}\n\n\
               fn main() -> Int with Alloc {\n    let unbox = 1;\n    let helper = 2;\n    \
               let b = Box::new(5);\n    Box::into_inner(b) +% unbox +% helper\n}\n";
    let (code, out) = weir("names.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("let unbox__ = 1;") && out.contains("let helper = 2;"),
        "{out}"
    );
}

/// `with_lock`'s callback over a payload holding its home's owner (a pool) binds the mutex's
/// own region, `for<r: region>` (R-Home clause 15), as the payload's home.
#[test]
fn elaborate_with_lock_over_an_owner_holding_payload_binds_its_region() {
    let src = "struct Node: forget copy {\n    key: Int,\n}\n\n\
               struct Cache {\n    nodes: Pool<Node>,\n    head: Option<Gen<Node>>,\n}\n\n\
               fn main() -> Int with Alloc, Panic, Lock {\n    \
               let m = mutex(Cache { nodes: pool(), head: None });\n    \
               let n = m.with_lock(|c| {\n        let g = c.nodes.gen_new(Node { key: 7 });\n        \
               c.head = Some(g);\n        g.key\n    });\n    destroy m;\n    n\n}\n";
    let (code, out) = weir("lock.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("Lock.with_lock(&m, for<r: region> |c: &mut Cache[r]| -> Int {"),
        "{out}"
    );
}

/// By value, a struct no arm moves a field out of is read in place, not taken apart (decision
/// 4487): an arm binding only a `copy` field, behind a guard or not, copies it out of the
/// struct, which is dropped whole; a variant of a field read in place that a later binder of
/// the whole struct would rebuild if it were taken apart holds its payload in no local
/// (decision 5411), only the slot the payload's glue needs.
#[test]
fn elaborate_struct_read_in_place_when_nothing_moves() {
    let src = r#"struct D {
    v: Int,
} drop {
    event("drop");
}

struct P {
    d: D,
    n: Int,
}

fn plain(p: P) -> Int {
    match p {
        P { n: 0, .. } => 0,
        P { n, .. } => n,
    }
}

fn guarded(p: P) -> Int {
    match p {
        P { n, .. } if n > 0 => n,
        _ => 0,
    }
}

enum U {
    H(D, Int),
    N,
}

struct G {
    u: U,
    n: Int,
} drop {
    event("g");
}

fn glued(g: G) -> Int {
    match g {
        G { u: N, .. } => 0,
        whole => whole.n,
    }
}

fn main() -> Int {
    plain(P { d: D { v: 1 }, n: 3 }) +% guarded(P { d: D { v: 1 }, n: 4 }) +% glued(G { u: N, n: 6 })
}
"#;
    let (code, out) = weir("inplace.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("P(__p"), "{out}");
    assert!(out.contains("H(__w2, _) =>"), "{out}");
    assert_eq!(out.matches("destroy __p1;").count(), 3, "{out}");
}

/// An element field assignment binds its value to a temporary before it takes the place's
/// `&mut` (`bind_value_temp`), here after the value's own temporary for `vs.get_ref_checked(0)`:
/// each is named once. A repeated name would still mean the same program, as each `let`
/// shadows the one before and every temporary is used only in its own statement after it is
/// bound, so only the elaboration shows it (decision 7343).
#[test]
fn elaborate_names_each_bound_temporary_once() {
    let src = "use std::buf::{Buf};\n\
               struct V: copy forget { pos: usize }\n\
               fn main() -> usize with Alloc, Panic {\n    \
                   let vs: Buf<V> = Buf::new();\n    \
                   vs.push(V { pos: 1 });\n    \
                   vs[0].pos = vs.get_ref_checked(0).pos + 1;\n    \
                   let n = vs[0].pos;\n    \
                   destroy vs;\n    \
                   n\n\
               }\n";
    let (code, out) = weir("temps.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains(
            "    let __b1 = Buf__std__buf__get_ref_checked<V>[Panic](&vs, 0usize);\n    \
             let __b2 = add[Panic](__b1.pos, 1usize);\n    \
             let __b3 = Buf__std__buf__get_mut_checked<V>[Panic](&mut vs, 0usize);\n    \
             (*__b3).pos = __b2;\n"
        ),
        "{out}"
    );
}

/// A callback passed to a bounded callee that diverges only through a capability it uses blames
/// that capability (R-Residual clause 2): inference narrows its bound, and the R-Bound where a
/// diverging handler is supplied names the residual failure first, the capability's clause row
/// beside it (decision 6259).
#[test]
fn bound_names_a_callback_diverging_through_a_capability() {
    let src = "effect E { tail op get() -> Int; }\n\
               handler H for E shared { tail get() { loop {} } }\n\
               fn run(f: fn() -> Int) -> Int within realtime { f() }\n\
               fn go[c: E]() -> Int { run(|| -> Int { c.get() }) }\n\
               fn main() -> Int { with h = H { go[h]() } }\n";
    let (code, _, err) = run("div.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "div.w:5:36: error[R-Bound]: the `E` capability supplied for `c` does not satisfy `go`'s \
         bound: `c: row {names any ground {halt}}` required: R-Residual: `run` runs within \
         `realtime`, so the callback passed for `f` does too, but its residual row contains \
         `diverge`, which `realtime` excludes\n\
         div.w:4:40: note: `c: row {names any ground {halt}}` required here\n\
         div.w:4:28: note: `c: row {names any ground {halt}}` also required: R-BoundSupply: \
         `run` runs within `realtime`, so the callback passed for `f` does too, but the `E` \
         capability `c` it uses has clause row {names any}, not within `realtime`\n"
    );
}

/// An R-Bound that comes down, through a callee's inferred bound, to an R-Migrate names that
/// failure alone, with the fix (`Lock portable`), and each call between as a note, not one
/// line of nested `required:` (decision 4279).
#[test]
fn nested_bound_chain_names_innermost_failure() {
    let src = include_str!("surface/reject/R-migrate-nested-bound-chain.weir");
    let (code, _, err) = run("chain.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "chain.weir:28:18: error[R-Bound]: the `Tasks` capability supplied for `Tasks` does not \
         satisfy `produce`'s bound: `Tasks: any` required: R-Migrate: `Tasks.sleep` may suspend \
         under a migrating handler, which `Tasks` admits (its bound does not exclude one), and \
         the suspension state holds \
         capability `Lock`, a `Lock` token whose bound does not say `portable`: declare it \
         portable in the row: `Lock portable`, which a handler meets that has no fields or is \
         `shared`, and is given only portable tokens\n\
         chain.weir:22:5: note: `Bounded::send` needs `Tasks: any` here\n\
         chain.weir:16:13: note: `Tasks: any` required here\n"
    );
    // A type parameter's value is as portable as its bound says: the fix is the bound.
    let src = "use std::task::{Tasks, Pool};\n\
               fn hold<T: copy>(x: T) -> T with Tasks {\n    sleep(0);\n    x\n}\n\
               fn main() -> Int with Alloc, Reactor, Sys, Threads {\n    \
               with Pool(slots(), 2, atomic(false)) { spawn(|| { let _ = hold(1); }) };\n    \
               0\n}\n";
    let (code, _, err) = run("hold.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "hold.weir:3:5: error[R-Migrate]: `Tasks.sleep` may suspend under a migrating handler, \
         which `Tasks` admits (`Tasks`'s default is `migrates`), and the suspension state holds \
         non-portable `x: T`: declare `T: portable`\n\
         hold.weir:2:34: help: write `Tasks local` in the row of `hold`: without `migrates` its \
         bound need not admit a migrating handler\n"
    );
}

/// A `pub fn` whose bare `Clock` took `migrates` from `std::time::Clock`'s default and holds an
/// `Rc` across `sleep`: R-Migrate in its body, and an R-Bound asking for `Free portable`, which
/// alone leaves the R-Migrate. Both lead with the rewrite that removes them, `Clock any`, which
/// checks (decision 13942).
#[test]
fn pub_clock_default_refusal_offers_clock_any_first() {
    let src = "use std::sim::{SimClock};\n\
               use std::time::{Clock, Duration, sleep};\n\n\
               pub fn nap(ms: Int) -> Int with Clock, Alloc, Free {\n    \
               let r: Rc<Int> = rc(ms);\n    sleep(Duration::from_millis(ms));\n    *r\n}\n\n\
               fn main() -> Int with Alloc, Free {\n    with SimClock(0) { nap(1) }\n}\n";
    let (code, _, err) = run("nap.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let help = "nap.weir:4:33: help: declare `Clock any` in the row of `nap`, which only a \
                handler that never moves the task meets\n";
    assert_eq!(
        err,
        format!(
            "nap.weir:6:5: error[R-Migrate]: `sleep` may suspend under a migrating handler, \
             which `Clock` admits (`Clock`'s default is `migrates`), and the suspension state \
             holds non-portable `r: Rc<Int>`\n\
             {help}\
             nap.weir:4:47: error[R-Bound]: `nap` is `pub`, and its body needs `Free: \
             portable`: declare `with Free portable`\n\
             nap.weir:6:5: note: `Free: portable` required: R-Migrate: `sleep` may suspend \
             under a migrating handler, which `Clock` admits (`Clock`'s default is `migrates`), \
             and the suspension state holds the `Free` capability that reclaiming `r` uses, a \
             `Free` token whose bound does not say `portable`: declare it portable in the row: \
             `Free portable`, which a handler meets that has no fields or is `shared`, and is \
             given only portable tokens\n\
             {help}\
             nap.weir:4:47: help: declare `Free portable` for `Free`\n"
        )
    );
    let fixed = src.replace("with Clock, Alloc", "with Clock any, Alloc");
    let (code, out, err) = run("nap.weir", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A `pub fn` whose `Fork` took `cross` from `std::task::Fork`'s default and forks a closure
/// capturing an `&Rc`: R-Spawn, with the rewrite that removes it, `Fork local`, which keeps the
/// rest of the atom and checks (decision 13942).
#[test]
fn pub_fork_default_refusal_offers_fork_local() {
    let src = "use std::task::{Fork};\n\n\
               pub fn read_in(r: &Rc<Int>, out: &Atomic<Int>) with Fork inside(r, out) {\n    \
               fork(|| out.store(**r, SeqCst))\n}\n\n\
               fn main() -> Int {\n    0\n}\n";
    let (code, _, err) = run("fork.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "fork.weir:4:5: error[R-Spawn]: the child may start on another thread, and it captures \
         non-portable `r: &Rc<Int>`\n\
         fork.weir:3:53: help: declare `Fork local inside(r, out)` in the row of `read_in`, \
         which only a handler that starts each task on the thread that hands it over meets\n"
    );
    let fixed = src.replace("with Fork inside", "with Fork local inside");
    let (code, out, err) = run("fork.weir", &fixed, &["check"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A capability whose clause pins its callback argument, supplied for a bound inference
/// narrowed to `any` (R-bound-unpinned-pinning-clause: `helper`'s body moves the task while
/// `h.run` runs), misses `any`, which the R-Bound names with the R-Migrate that requires it;
/// `unpinned` is the miss only of a bound that is not already `any` (decision 6902).
#[test]
fn pinning_clause_against_an_any_bound_names_any() {
    let src = include_str!("corpus/reject/R-bound-unpinned-pinning-clause.w");
    let (code, _, err) = run("pin.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with(
            "pin.w:9:100: error[R-Bound]: the `Run` capability supplied for `h` does not \
             satisfy `helper`'s bound: `h: any` required: R-Migrate: the clause of `h.run` may \
             move the task to another thread while it holds argument 1"
        ),
        "{err}"
    );
    assert!(
        err.ends_with("pin.w:8:56: note: `h: any` required here\n"),
        "{err}"
    );
}

/// Two columns of one struct are apart, one read while the other is written; one column twice is
/// R-Loan, naming what the header writes and no name the desugaring made.
#[test]
fn lockstep_loan_names_the_written_binding() {
    let src = |written: &str| {
        format!(
            "use std::buf::{{Buf}};
struct Pair {{ keys: Buf<u64>, vals: Buf<u64> }}
fn main() with Alloc, Panic {{
    let r = Pair {{ keys: Buf::new(), vals: Buf::new() }};
    for key in &r.keys, value in &mut r.{written} {{ *value += *key }}
}}"
        )
    };
    let check = |src: &str| run("columns.weir", src, &["check", "--format", "short"]);
    let (code, _, err) = check(&src("vals"));
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = check(&src("keys"));
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("the temporary holding `&r.keys` holds the shared loan `&r.keys`")
            && !err.contains("__item"),
        "{err}"
    );
}

/// Each counted `for x in &mut e` gets borrow and counter names of its own (`__cN`, `__iN`):
/// shared by a nested pair, the inner loop's R-Loan would also be reported naming the outer
/// loop's line. The loan the push ends is reported once, at its first use (decision 7207).
#[test]
fn nested_counted_loops_name_their_own_iterator() {
    let src = include_str!("surface/reject/R-surface-for-indexable-nested-push.weir");
    let (code, _, err) = run("nested.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let loans: Vec<&str> = err.lines().filter(|l| l.contains("error[")).collect();
    assert_eq!(
        loans,
        [
            "nested.weir:11:9: error[R-Loan]: the iterator of the `for` loop at line 11 holds the \
          exclusive loan `&mut e`, ended by the call `e.push_back(*y)`, which writes through \
          the receiver `e`: while a borrow is live, nothing else borrows its place `&mut` or \
          writes it"
        ]
    );
}

/// R-Loan clause 14, both ways: a shared borrow of `n` ends the live `&mut n` it is not taken
/// through, and the report names both borrows, where each is taken, and the two ways out.
#[test]
fn shared_borrow_ending_a_mut_borrow_names_both() {
    let src = "fn main() -> Int {\n    let n = 0;\n    let m = &mut n;\n    let s = &n;\n    let x = *s;\n    *m = 1;\n    x\n}\n";
    let (code, _, err) = run("shared.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "shared.w:6:6: error[R-Loan]: `m` holds the `&mut n` borrow, which the shared borrow `&n` \
         ended: a shared borrow and a mutable one of the same place cannot both be used; take \
         `&n` after the last use of `m`, or read `n` through `m`\n\
         shared.w:3:13: note: the `&mut` borrow is taken here\n\
         shared.w:4:13: note: the shared borrow `&n` is taken here, which ends it\n"
    );
}

/// One mistake, one report, as rustc's E0502 is (decision 7207): the `&mut` ended by `&n` is
/// reported at its first use, `*m = 5`, and the write through it, which ends `w`'s loan, makes
/// `*w` that report's other borrow's later use, a note, not a second error.
#[test]
fn ended_mut_borrow_reported_once_with_the_shared_borrows_later_use() {
    let src = include_str!("surface/reject/R-surface-loan-shared-ends-mut.weir");
    let (code, _, err) = run("shared.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "shared.weir:7:6: error[R-Loan]: `m` holds the `&mut n` borrow, which the shared borrow \
         `&n` ended: a shared borrow and a mutable one of the same place cannot both be used; \
         take `&n` after the last use of `m`, or read `n` through `m`\n\
         shared.weir:5:13: note: the `&mut` borrow is taken here\n\
         shared.weir:6:13: note: the shared borrow `&n` is taken here, which ends it\n\
         shared.weir:8:6: note: the shared borrow `&n` is used later here\n"
    );
}

/// A method of `impl<T: drops {Alloc}>` whose row has no `Alloc` takes `T` unbounded (decision
/// 10066); its call that destroys a `String` names the method and the edit to make there, once
/// (decision 10067).
#[test]
fn undeclared_drops_bound_at_a_call_names_the_callee_and_its_edit() {
    let src = include_str!("surface/reject/R-surface-drops-impl-destroying-method.weir");
    let (code, _, err) = run("stack.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "stack.weir:21:5: error[R-TypeBound]: destroying `String in heap` runs the drop glue of \
         `Buf`, which needs `Free in heap`, which `T`'s `drops` bound on `Stack::drop_top` does \
         not supply: `Stack::drop_top` destroys values of `T` and has no `drops` bound on `T`; \
         give it `Alloc` in its row (`with Alloc`) and `T` the bound `drops {Alloc}`, on it or on \
         its `impl`, or the capability this names if it is another\n"
    );
}

/// A method's own `drops` bound naming no capability of its row is its declaration's W-Name,
/// which names the edit; the call in `main` adds no line (decision 10067).
#[test]
fn refused_drops_bound_reported_at_the_declaration_only() {
    let src = include_str!("surface/reject/R-surface-drops-impl-method-own-bound.weir");
    let (code, _, err) = run("own.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with(
            "own.weir:11:23: error[W-Name]: `drops {Alloc}` on `U` names no capability parameter \
             of `Stack::take`, whose row has no `Alloc`: add `Alloc` to its row (`with Alloc`)\n"
        ),
        "{err}"
    );
    assert_eq!(err.lines().count(), 2, "{err}");
}

/// A loan a method call takes of its receiver, which the text borrows with no `&`, is named and
/// pointed at by that call as written, a plain receiver or an indexed one, and so is a method
/// call's `&mut` borrow of an indexed receiver that ends it; the report stays at the later use.
#[test]
fn receiver_loan_named_by_its_call() {
    let map = include_str!("surface/reject/R-surface-loan-receiver-map-insert.weir");
    let (code, _, err) = run("map.weir", map, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "map.weir:11:11: error[R-Loan]: `v` holds the shared loan of `table` that \
         `table.get(&key)` takes, ended by the call `table.insert(\"b\", 2)`, which writes \
         through the receiver `table`: while a borrow is live, nothing else borrows its place \
         `&mut` or writes it\n\
         map.weir:9:13: note: `table.get(&key)` borrows its receiver `table` here\n\
         map.weir:10:5: note: and ended here\n"
    );
    let indexed = include_str!("surface/reject/R-surface-loan-receiver-indexed.weir");
    let (code, _, err) = run("indexed.weir", indexed, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "indexed.weir:15:6: error[R-Loan]: `r` holds the shared loan of `s[i]` that `s[i].get()` \
         takes, ended by the `&mut` borrow of `s[i]` that `s[i].set(3)` takes: while a borrow is \
         live, nothing else borrows its place `&mut` or writes it\n\
         indexed.weir:13:13: note: `s[i].get()` borrows its receiver `s[i]` here\n\
         indexed.weir:14:5: note: `s[i].set(3)` borrows its receiver `s[i]` `&mut` here, ending \
         it\n"
    );
}

/// A method's receiver is named as the receiver, not as argument 1, and its later uses add no
/// second report (decision 7207).
#[test]
fn ended_receiver_borrow_names_the_receiver_once() {
    let src = include_str!("surface/reject/R-surface-loan-mut-receiver-shared-arg.weir");
    let (code, _, err) = run("receiver.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "receiver.weir:13:5: error[R-Loan]: the receiver `r` holds the exclusive borrow `&mut c`, \
         which the shared borrow of `c` that `c.get()` takes ended: a shared borrow and a mutable \
         one of the same place cannot both be used; call `c.get()` after the last use of the \
         receiver `r`, or read `c` through the receiver `r`\n\
         receiver.weir:12:13: note: the `&mut` borrow is taken here\n\
         receiver.weir:13:11: note: `c.get()` borrows its receiver `c` here, ending it\n"
    );
}

/// A write's cause is one relative clause: "ended by the call of `set`, which writes through
/// argument 1" (decision 7207).
#[test]
fn loan_ended_by_a_call_names_the_call_once() {
    let src = include_str!("surface/reject/R-surface-loan-reborrow-moved-into-call.weir");
    let (code, _, err) = run("call.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "call.weir:10:6: error[R-Loan]: `w` holds the shared loan `&*m`, ended by the call of \
         `set`, which writes through argument 1: while a borrow is live, nothing else borrows \
         its place `&mut` or writes it\n\
         call.weir:8:13: note: the loan is taken here\n\
         call.weir:9:5: note: and ended here\n"
    );
}

/// W-Type clause 15's copy-out past a handle names the other copies as what freezes the storage
/// (`copy_out`, decision 7737): a callee hands `op_getrandom` the `&mut` an `Rc`'s payload holds.
/// Until decision 7770 the op's write also ended `h`'s entry loan, and this test pinned that
/// R-Loan report naming the op's buffer argument (`device_args`, decision 7341); no corpus
/// program reaches that report at the tip.
#[test]
fn copy_out_past_a_handle_names_the_other_copies() {
    let src = include_str!("corpus/reject/R-loan-handle-rc-callee-getrandom.w");
    let (code, _, err) = run("dev.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "dev.w:7:46: error[W-Type]: this copies `&mut Array[4] u8` out of shared-reached storage \
         (past a handle, or a `shared` receiver's state), which other copies reach: the copy \
         could write what its `&mut` reaches beside them; reborrow it as `&*`, or keep the \
         value in the payload and write it in place\n"
    );
}

/// W-Type clause 15's copy-out names what freezes the storage it copies from: behind an `&` or
/// in an `Arc`'s payload, the shared borrow; past a handle, the other copies (the test above;
/// `copy_out`, decision 7737).
#[test]
fn copy_out_behind_a_shared_borrow_or_arc_names_the_borrow() {
    let want = |at: &str, t: &str| {
        format!(
            "{at}: error[W-Type]: this copies `{t}` out of storage behind a shared borrow, which \
             freezes it: the copy could write what the `&` reaches; reborrow it as `&*`"
        )
    };
    let src = include_str!("corpus/reject/R-type-frozen-mut-copy.w");
    let (code, _, err) = run("amp.w", src, &["check", "--format", "short"]);
    let first = err.lines().next().unwrap_or_default();
    assert_eq!((code, first), (1, want("amp.w:6:67", "&mut Int").as_str()));
    let src = include_str!("corpus/reject/R-handle-mut-copy-out-arc-holding-mut.w");
    let (code, _, err) = run("arc.w", src, &["check", "--format", "short"]);
    let first = err.lines().next().unwrap_or_default();
    assert_eq!((code, first), (1, want("arc.w:6:102", "C").as_str()));
}

/// `--explain` names each stand-in of what a parameter received by its depth, one `*` per
/// borrow followed (`receive_under`, decision 7342): what `p: &&mut S2` reaches is `*p`, the
/// `&mut S2` it points to; `**p`, the `S2`; `***p`, the `Int` its field points to.
#[test]
fn explain_names_received_stand_ins_by_depth() {
    let src = "struct S2: forget { r: &mut Int }\n\
               fn rd(p: &&mut S2) -> Int {\n    \
                   *(**p).r\n\
               }\n\
               fn main() -> Int {\n    \
                   let n = 4;\n    \
                   let s = S2 { r: &mut n };\n    \
                   let m = &mut s;\n    \
                   rd(&m)\n\
               }\n";
    let (code, out) = weir("depth.w", src, &["check", "--explain", "3"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("p: &&mut S2 owned level 0 origins {*p} reaches {*p, **p, ***p}\n"),
        "{out}"
    );
}

/// T3's advice where the use of `m` that ended the reborrow built its holder: nothing can use
/// `s` before that use, so the report says to reborrow through `s`, or read through it
/// (decision 7207).
#[test]
fn reborrow_ended_by_building_its_holder_advises_reborrowing_through_it() {
    let src = "struct S { a: &Int, m: &mut Int }\nfn main() -> Int {\n    let n = 0;\n    let m = &mut n;\n    let s = S { a: &*m, m: m };\n    *s.a\n}\n";
    let (code, _, err) = run("t3.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "t3.weir:6:6: error[R-Loan]: `s` holds the reborrow `&*m`, which the use of `m` ended as \
         it moved `m` into `s`: a reborrow through an `&mut` is not used once that `&mut` is used \
         again; take the reborrow through `s` after `m` is moved into it, or read through `s`\n\
         t3.weir:5:20: note: the reborrow is taken here\n\
         t3.weir:5:28: note: `m` is moved into `s` here\n"
    );
}

/// R-Loan clause 14: using the `&mut` a reborrow was taken through ends the reborrow, and the
/// report names the reborrow and the use.
#[test]
fn use_of_a_mut_borrow_ending_its_reborrow_names_both() {
    let src = "fn main() -> Int {\n    let n = 0;\n    let m = &mut n;\n    let w = &*m;\n    let k = { m };\n    *k = 1;\n    *w\n}\n";
    let (code, _, err) = run("reborrow.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "reborrow.w:7:6: error[R-Loan]: `w` holds the reborrow `&*m`, which the use of `m` \
         ended: a reborrow through an `&mut` is not used once that `&mut` is used again; use \
         `w` before this use of `m`, or reborrow after it\n\
         reborrow.w:4:13: note: the reborrow is taken here\n\
         reborrow.w:5:15: note: `m` is used here\n"
    );
}

/// A call or op result's loan keeps the name of the one loan it refines as it is (`get(&mut m)`
/// is reported as the `&mut m` borrow), and is named by the result where it refines several,
/// the two `&mut` arguments of an op that hands out a borrow of what it was handed
/// (`h.get(&mut q, &mut z)`; `result_loan`, decision 7383). The result covers the storage
/// `q`'s `&mut`s point to, which the callee may reach, so a reborrow through `q.b` ends it.
#[test]
fn result_loan_named_by_its_one_source_or_by_the_result() {
    let one = "fn get(r: &mut &mut Int) -> &mut Int { &mut **r }\n\
               fn main() -> Int {\n    \
                   let x = 1;\n    \
                   let m = &mut x;\n    \
                   let p = get(&mut m);\n    \
                   let s = &*m;\n    \
                   *p = 5;\n    \
                   *s\n\
               }\n";
    let (code, _, err) = run("one.w", one, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "one.w:7:6: error[R-Loan]: `p` holds the `&mut m` borrow, which the shared borrow `&*m` \
         ended: a shared borrow and a mutable one of the same place cannot both be used; take \
         `&*m` after the last use of `p`, or read `*m` through `p`\n\
         one.w:5:17: note: the `&mut` borrow is taken here\n\
         one.w:6:13: note: the shared borrow `&*m` is taken here, which ends it\n\
         one.w:8:6: note: the shared borrow `&*m` is used later here\n"
    );
    let two = "struct P2: forget { a: &mut Int, b: &mut Int }\n\
               effect Rd { tail op get(p: &mut P2, r: &mut Int) -> &mut Int; }\n\
               handler S for Rd { tail get(p: &mut P2, r: &mut Int) { &mut *p.a } }\n\
               fn main() -> Int {\n    \
                   let x = 1;\n    \
                   let y = 2;\n    \
                   let z = 3;\n    \
                   let q = P2 { a: &mut x, b: &mut y };\n    \
                   with h = S {\n        \
                       let w = h.get(&mut q, &mut z);\n        \
                       let w2 = &mut *q.b;\n        \
                       *w2 = 1;\n        \
                       *w = 5;\n        \
                       0\n    \
                   }\n\
               }\n";
    let (code, _, err) = run("two.w", two, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "two.w:13:10: error[R-Loan]: `w` holds the exclusive loan `h.get(&mut q, &mut z)`, \
         ended by `&mut *q.b`: while a borrow is live, nothing else borrows its place `&mut` or \
         writes it\n\
         two.w:10:17: note: the loan is taken here\n\
         two.w:11:18: note: and ended here\n"
    );
}

/// A guard's loan report put back after its guarded expression's (`restore_diags`, decision
/// 7385) names the diagnostic's new index: the later use of the other borrow the write ended
/// is noted under the guard's report of `p`, not under the guarded expression's of `r`.
#[test]
fn guard_report_put_back_keeps_its_later_use_note() {
    let src = "fn main() -> Int {\n    \
                   let n = 1;\n    \
                   let m = 2;\n    \
                   let p = &n;\n    \
                   let r = &m;\n    \
                   n = 3;\n    \
                   m = 4;\n    \
                   let q = &n;\n    \
                   n = *r on_abort { let a = *p; () };\n    \
                   *q\n\
               }\n";
    let (code, _, err) = run("guard.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "guard.w:9:10: error[R-Loan]: `r` holds the shared loan `&m`, ended by the write to \
         `m`: while a borrow is live, nothing else borrows its place `&mut` or writes it\n\
         guard.w:5:13: note: the loan is taken here\n\
         guard.w:7:5: note: and ended here\n\
         guard.w:9:32: error[R-Loan]: `p` holds the shared loan `&n`, ended by the write to \
         `n`: while a borrow is live, nothing else borrows its place `&mut` or writes it\n\
         guard.w:4:13: note: the loan is taken here\n\
         guard.w:6:5: note: and ended here\n\
         guard.w:10:6: note: the shared borrow `&n` is used later here\n"
    );
}

/// The "moved into" advice is for a holder whose store holds the use of the `&mut` that ended
/// its reborrow, and only then (`ended_loan_report`, decision 7207): payload binder `a` is
/// bound after the scrutinee's use of `m`, outside it, so the report is the plain use one.
#[test]
fn reborrow_ended_before_its_binder_is_bound_names_the_use() {
    let src = "enum E { One(&Int, &mut Int), Two }\nfn main() -> Int {\n    let n = 0;\n    let m = &mut n;\n    match E::One(&*m, m) {\n        E::One(a, k) => *a,\n        E::Two => 0,\n    }\n}\n";
    let (code, _, err) = run("binder.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        errors_only(&err),
        "binder.weir:6:26: error[R-Loan]: `a` holds the reborrow `&*m`, which the use of `m` \
         ended: a reborrow through an `&mut` is not used once that `&mut` is used again; use \
         `a` before this use of `m`, or reborrow after it\n\
         binder.weir:5:18: note: the reborrow is taken here\n\
         binder.weir:5:23: note: `m` is used here\n"
    );
}

/// A loop's loan nodes, made before its passes (`loan_nodes`), are named by their sites as
/// written (`LoanSite::name`, decision 7320): a borrow `&mut p`, a call result `idm(&mut p)`, a
/// payload binder `o`, as R-Loan's handing list names what an argument may write.
#[test]
fn loop_loan_nodes_are_named_by_their_sites() {
    let head =
        "enum E: forget copy { V(Int), N }\nfn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }\n";
    let loop_of = |body: &str| {
        format!(
            "{head}struct P: forget {{ o: E, d: Int }}\nenum F: forget {{ W(E, Int), M }}\nfn idm(x: &mut P) -> &mut P {{ x }}\nfn main() -> Int {{\n    let t = 0;\n    let j = 0u32;\n    loop {{ if j < 1u32 {{ {body}; j = add_proved(j, 1u32) }} else {{ break }} }};\n    t\n}}\n"
        )
    };
    for (name, body, want) in [
        (
            "result.w",
            "let p = P { o: V(1), d: 2 }; let r = idm(&mut p); t = match &(*r).o { V(q) => clear(&mut (*r).o, q), N => 0 }",
            "hands on argument 1, which may write `idm(&mut p)`, `&mut p`, `p`, together",
        ),
        (
            "binder.w",
            "let f = W(V(1), 2); t = match &mut f { W(o, d) => match &*o { V(q) => clear(o, q), N => 0 }, M => 0 }",
            "hands on argument 1, which may write `&mut f`, `o`, `f`, together",
        ),
    ] {
        let (code, _, err) = run(name, &loop_of(body), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{name}: {err}");
        assert!(err.contains(want), "{name}: {err}");
    }
}

/// The loan `bytes_storage` makes for the instance's life is reported where it ends, named by
/// what ended it (`LoanEnd::cause`, decision 7207): a call that writes through its argument, a
/// write of the place, a use of the value holding the `&mut` (decision 7291). The corpus pins
/// only the rule and line.
#[test]
fn lent_loan_report_names_what_ended_it() {
    for (name, src, want) in [
        (
            "call.w",
            include_str!("corpus/reject/R-bytes-storage-lent-field-written.w"),
            "is ended by the call of `wipe`, which writes through argument 1: the handler's own \
             region",
        ),
        (
            "write.w",
            include_str!("corpus/reject/R-bytes-storage-referent-replaced.w"),
            "is ended by the write to `*self.buf`: the handler's own region",
        ),
        (
            "use.w",
            include_str!("corpus/reject/R-loan-lent-ended-by-value-use.w"),
            "is ended by the use of `self.buf`: the handler's own region",
        ),
    ] {
        let (code, _, err) = run(name, src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{name}: {err}");
        assert!(
            err.contains("which `bytes_storage` makes for the instance's life,"),
            "{name}: {err}"
        );
        assert!(err.contains(want), "{name}: {err}");
    }
}

/// R-Canon clause 7: a canonical clause outside the trait row names, per atom the bound lacks,
/// where the clause runs it, and nothing the bound admits (decisions 7294, 7347).
#[test]
fn canon_outside_the_trait_row_notes_each_atom_the_bound_lacks() {
    let src = include_str!("corpus/reject/R-canon-extern-row-helper.w");
    let (code, _, err) = run("canon.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "canon.w:24:1: error[R-Canon]: canonical handler `Less__K` is not within the trait bound \
         of `Less`: its capability would need `Less__K: row {}`\n\
         canon.w:19:40: note: `less` runs `block` here\n\
         canon.w:19:40: note: `less` runs `Alloc` here\n"
    );
}

/// R-Canon clauses 5 and 13: a requirement needed again while it is being resolved does not
/// resolve, through the bound that needs it (decision 520), and never reaches the limit a chain
/// that does not repeat spends (decision 10830).
#[test]
fn canon_requirement_needed_again_is_no_spent_resolution() {
    let src = include_str!("corpus/reject/R-canon-resolve-cycle.w");
    let (code, _, err) = run("cycle.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "cycle.w:12:5: error[R-Canon]: no canonical handler of `Eq<Int>` is declared for every \
         instance: `canon Eq<T>` matches it at `T = Int`, and no canonical handler of `Eq<Int>` \
         serves `T: canon(Eq)` of `canon Eq<T>`\n"
    );
}

/// R-Canon clause 5: resolution opens a canonical handler's trait capabilities and its parameters'
/// `canon` bounds, and a refusal through one names it, as what installs the handler at the type
/// that does not resolve or as the handler's own requirement a spent budget followed; the fix
/// "bound the parameter" is offered only where the capability is at one (decisions 11641, 11643).
#[test]
fn canon_handler_requirement_refusal_names_what_installs_it() {
    const NO_PAIR: &str = "struct Z: forget {}\nstruct S<N>: forget {}\nstruct P<A, B>: forget {}\neffect Run<Self_> { tail op go(__self: &Self_) -> Int; }\nhandler HZ for Run<Z> { tail go(__self: &Z) { 0 } }\ncanon Run<Z> = HZ;\nhandler H<X, Y: canon(Run)> for Run<S<X>> { tail go(__self: &S<X>) { 1 } }\ncanon<N: canon(Run)> Run<S<N>> = H<N, P<N, N>>;\nfn main() -> Int {\n    let x = S<Z> {};\n    with h = canon Run<S<Z>> { h.go(&x) }\n}\n";
    let cases = [
        (
            include_str!("corpus/reject/R-canon-resolve-handler-self.w"),
            "`canon Run<W<T>>` installs its handler `H`'s trait capability `e` at `Run<W<Z>>`, \
             which does not resolve",
        ),
        (
            include_str!("corpus/reject/R-canon-resolve-handler-grows.w"),
            "`canon Run<S<N>>` installs its handler `H`'s trait capability `e` at `Run<S<S<Z>>>`",
        ),
        (
            NO_PAIR,
            "`canon Run<S<N>>` installs handler `H` at `Y = P<Z, Z>`, and no canonical handler of \
             `Run<P<Z, Z>>` serves `Y: canon(Run)` of handler `H`",
        ),
        (
            include_str!("corpus/reject/R-canon-resolve-handler-cap-unbounded.w"),
            "it followed capability `e: Run<Y>` of handler `H` first and capability `e: Run<Y>` of \
             handler `H` last",
        ),
        (
            include_str!("corpus/reject/R-canon-resolve-handler-bound-unbounded.w"),
            "it followed `Y: canon(Run)` of handler `H` first and `Y: canon(Run)` of handler `H` last",
        ),
    ];
    for (src, said) in cases {
        let (code, json, _) = run("handler.w", src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{json}");
        assert!(json.contains(said), "{said}\n{json}");
    }
    let (_, json, _) = run(
        "self.w",
        include_str!("corpus/reject/R-canon-resolve-handler-self.w"),
        &["check", "--format", "json"],
    );
    assert!(!json.contains("bound the parameter"), "{json}");
    // A repeat closed through capabilities alone says so; one through a declaration's bound
    // keeps the bound's text.
    let cycle = "installed, each capability nested in the last";
    assert!(json.contains(cycle), "{json}");
    const MIXED: &str = "struct A<T>: forget {}\nstruct B: forget {}\neffect Run<Self_> { tail op go(__self: &Self_) -> Int; }\nhandler HA<T> for Run<A<T>> { tail go(__self: &A<T>) { 0 } }\ncanon<T: canon(Run)> Run<A<T>> = HA<T>;\nhandler HB<Y>[e: Run<Y>] for Run<B> { tail go(__self: &B) { 1 } }\ncanon Run<B> = HB<A<B>>;\nfn main() -> Int {\n    let x = A<B> {};\n    with h = canon Run<A<B>> { h.go(&x) }\n}\n";
    let (code, json, _) = run("mixed.w", MIXED, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{json}");
    assert_eq!(json.matches("\"rule\":\"R-Canon\"").count(), 2, "{json}");
    assert!(!json.contains(cycle), "{json}");
    // A capability at a parameter no bound determines is refused at the declaration alone.
    const OPEN: &str = "struct Z: forget {}\nstruct S<N>: forget {}\neffect Run<Self_> { tail op go(__self: &Self_) -> Int; }\nhandler HZ for Run<Z> { tail go(__self: &Z) { 0 } }\ncanon Run<Z> = HZ;\nhandler H<X, Y>[e: Run<Y>] for Run<S<X>> { tail go(__self: &S<X>) { 1 } }\ncanon<N, M: canon(Run)> Run<S<N>> = H<N, M>;\nfn main() -> Int {\n    let x = S<Z> {};\n    with h = canon Run<S<Z>> { h.go(&x) }\n}\n";
    let (code, json, _) = run("open.w", OPEN, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{json}");
    assert_eq!(json.matches("\"severity\":\"error\"").count(), 1, "{json}");
    assert!(json.contains("\"line\":7"), "{json}");
    const AT_PARAM: &str = "struct S<N>: forget {}\neffect Run<Self_> { tail op go(__self: &Self_) -> Int; }\nhandler H<X, Y>[e: Run<Y>] for Run<S<X>> { tail go(__self: &S<X>) { 1 } }\ncanon<N> Run<S<N>> = H<N, N>;\nfn main() -> Int { 0 }\n";
    let (code, json, _) = run("param.w", AT_PARAM, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{json}");
    assert!(json.contains("bound the parameter `canon(Run)`"), "{json}");
}

const QUERY_PATH: &str = "tests/cli/query.weir";

/// The fixture analysed as `weir query` from the crate root analyses it.
fn query_fixture() -> Analysis {
    query_load(QUERY_PATH, QUERY_FIXTURE)
}

/// The program `src` at `path` loaded as `weir query` loads it (`Command::load_options`): with
/// the whole of std.
fn query_load(path: &str, src: &str) -> Analysis {
    let cmd = weir::cli::Command::Query(Query::parse("type", "1:1").expect("a query"));
    Analysis::load(path, src, &FsLoader, cmd.load_options(false))
}

/// `weir query` answers about a std item as the whole-std load does, though `weir check` of the
/// program elaborates only the std items it reaches (surface.md §11): every caller of a std
/// function, std's own included, and "is not a function" for one a header leaves out.
#[test]
fn query_answers_std_items_from_the_whole_std_load() {
    let push = "use std::buf::{Buf};\nfn main() -> Int with Alloc {\n    let b: Buf<Int> = Buf::new();\n    b.push(1);\n    3\n}\n";
    let (code, out, err) = run(
        "q1.weir",
        push,
        &["query", "callers", "std::buf::Buf::push"],
    );
    assert_eq!(code, 0, "{err}");
    // Where in std each call stands moves with std's text: only which modules call is held here.
    let modules = |out: &str| {
        let mut files: Vec<String> = (out.lines())
            .map(|l| l.split_once(':').map_or(l, |(file, _)| file).to_owned())
            .collect();
        files.dedup();
        files
    };
    assert!(out.starts_with("q1.weir:4:5\n"), "{out}");
    assert_eq!(
        modules(&out),
        [
            "q1.weir",
            "<std>/buf.weir",
            "<std>/bytes.weir",
            "<std>/iter.weir"
        ]
    );
    let find = "use std::bytes::{find};\nfn main() -> Int { 0 }\n";
    let (code, out, err) = run("q2.weir", find, &["query", "callers", "std::bytes::find"]);
    // std::bytes declares `const fn`s, so it is loaded whole (decision 92), not as a header.
    assert_eq!(
        (code, modules(&out), out.lines().count()),
        (0, vec!["<std>/bytes.weir".to_owned()], 4),
        "{err}"
    );
    let decode = "use std::hex::{decode_slice};\nfn main() -> Int { 0 }\n";
    for f in ["take_digits", "nibble"] {
        let path = format!("std::hex::{f}");
        let (code, _, err) = run("q2.weir", decode, &["query", "callers", &path]);
        assert_eq!(
            (code, err.as_str()),
            (2, format!("q2.weir: `{path}` is not a function\n").as_str())
        );
    }
}

/// The playground's hover (`query::hover`) of a std effect named only in a `use` line: the
/// demand-driven elaboration the playground checks with left the effect out, so the lookup
/// misses on it as left out, and the hover answers from the whole-std analysis of the same text,
/// as an analysis loaded with the whole of std does.
#[test]
fn hover_of_a_left_out_std_item_is_the_whole_std_loads() {
    let src = "use std::rand::{Random};\nfn main() {}\n";
    let demand = Analysis::new_surface("main.weir", src, &weir::surface::NoFiles);
    let opts = weir::surface::LoadOptions {
        std: weir::surface::StdLoad::Whole,
        ..Default::default()
    };
    let whole = Analysis::load("main.weir", src, &weir::surface::NoFiles, opts);
    let file = weir::syntax::FileId::ENTRY;
    let at = u32::try_from(src.find("Random").expect("named")).expect("small");
    let left = weir::query::decl_at(&demand, file, at).expect_err("left out on demand");
    assert_eq!(left.name(), "Random__std__rand");
    let shown = weir::query::hover(&whole, &weir::surface::NoFiles, file, at);
    assert_eq!(
        shown.as_deref(),
        Some("effect std::rand::Random {\n    tail op next() -> Int;\n}")
    );
    assert_eq!(
        weir::query::hover(&demand, &weir::surface::NoFiles, file, at),
        shown
    );
}

/// `weir query <kind> <target>` on `an`, answered in process (`weir::cli`): the answer, or the
/// exit code the CLI refuses with.
fn query(an: &Analysis, kind: &str, target: &str) -> Result<String, i32> {
    let q = Query::parse(kind, target).map_err(|_| 2)?;
    let cmd = weir::cli::Command::Query(q);
    match weir::cli::printed(
        an,
        &Default::default(),
        &cmd,
        weir::diagnostics::Layout::Human,
    ) {
        p if p.exit == weir::exit::Exit::Ok => Ok(p.text),
        p => Err(i32::from(p.exit.code())),
    }
}

/// `--format short` output without its warnings (design decision 91) and their `help:` lines:
/// the errors a test about an error's text pins, the surface corpus pinning the warnings.
fn errors_only(short: &str) -> String {
    let mut warned = false;
    let mut out = String::new();
    for line in short.lines() {
        if line.contains(": warning[") {
            warned = true;
        } else if line.contains(": error[") {
            warned = false;
        }
        if !warned {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

const QUERY_FIXTURE: &str = include_str!("cli/query.weir");

/// Each query kind on the fixture, by the names and positions of the surface program.
#[test]
fn query_answers_the_fixture() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "row",
            "Counter::bump",
            "bound Panic: Panic\nbound Log: Log\n",
        ),
        ("row", "each", "bound Panic: Panic\n"),
        (
            "envelope",
            "each",
            "callback g: envelope edges {A, S}; pinned: Panic not portable; holds g\n",
        ),
        (
            "envelope",
            "each_logged",
            "callback g: envelope edges {A, S}\n",
        ),
        (
            "summary",
            "each_logged",
            "scheduling point: Log not quiet\ncallback g: envelope edges {A, S}\n",
        ),
        ("summary", "Zero", "answer: Int\nresume: {A, S} migrates\n"),
        (
            "summary",
            "Counter::bump",
            "aborts: Panic.panic\nscheduling point: Log not quiet | Panic not quiet\nwrites through self: {n}\n",
        ),
        (
            "interface",
            "clamped_sub",
            "fn clamped_sub[Panic: Panic, Log: Log](a: Int, b: Int) -> Int\n  bound Panic: Panic\n  bound Log: Log\n  aborts: Panic.panic\n  scheduling point: Log not quiet | Panic not quiet\n",
        ),
        // `Zero` discharges the `Throw`: what is left is the `Log` and `Panic` capabilities' row.
        ("residual", "clamped_sub", "{diverge, Log, Panic}\n"),
        ("residual", "main", "{Panic}\n"),
        (
            "callers",
            "Counter::bump",
            "tests/cli/query.weir:29:9\ntests/cli/query.weir:30:9\n",
        ),
        ("type", "23:30", "!\n"),
        ("type", "29:11", "Unit\n"),
        ("type", "31:17", "fn(Int) -> Unit portable\n"),
        ("type", "32:21", "Int\n"),
    ];
    let an = query_fixture();
    for (kind, target, want) in cases {
        assert_eq!(
            query(&an, kind, target).as_deref(),
            Ok(*want),
            "{kind} {target}"
        );
    }
    for (kind, target) in [
        ("row", "nope"),
        ("row", "Quiet"),
        ("type", "28:13"),
        ("type", "each"),
    ] {
        assert_eq!(query(&an, kind, target), Err(2), "{kind} {target}");
    }
    // The CLI prints the answer and exits 0, or exits 2 on an unknown target.
    let (code, out, _) = weir_in(Path::new(ROOT), &["query", "row", "each", QUERY_PATH]);
    assert_eq!((code, out.as_str()), (0, "bound Panic: Panic\n"));
    let (code, _, _) = weir_in(Path::new(ROOT), &["query", "row", "nope", QUERY_PATH]);
    assert_eq!(code, 2);
}

/// `weir query type` answers at the positions of an `if let`, a `while let` and a `let … else`
/// (decision 4825) as it does in the `match` each is: the scrutinee, the form, a name its
/// pattern binds, and its `else`.
#[test]
fn query_types_positions_inside_let_forms() {
    let src = "fn pick(o: Option<Int>, s: &Option<Bool>) -> Int {\n\
        \x20   let Some(n) = o else { return -1 };\n\
        \x20   let flag = if let Some(b) = s { *b } else { false };\n\
        \x20   let left = Some(n);\n\
        \x20   while let Some(k) = left {\n\
        \x20       left = if flag { None } else { Some(k -% 1) };\n\
        \x20       if k < 1 { break }\n\
        \x20   }\n\
        \x20   n\n\
        }\n\
        fn main() -> Int {\n\
        \x20   pick(Some(2), &None)\n\
        }\n";
    let an = query_load("forms.weir", src);
    for (target, want) in [
        ("2:19", "Option<Int>\n"),
        ("2:28", "!\n"),
        ("3:16", "Bool\n"),
        ("3:33", "&Option<Bool>\n"),
        ("3:49", "Bool\n"),
        ("5:25", "Option<Int>\n"),
        ("7:12", "Int\n"),
        ("9:5", "Int\n"),
    ] {
        assert_eq!(query(&an, "type", target).as_deref(), Ok(want), "{target}");
    }
}

/// `weir query interface` prints each item's block of `weir interface`, both with item names as
/// the author writes them, as diagnostics name them (decisions 1530, 2500): `Counter::bump`
/// where a committed `.iface` (`render_interface`) keeps the Core W `Counter__bump`.
#[test]
fn query_interface_is_the_interface_block() {
    let an = query_fixture();
    let printed = weir::query::interfaces(&an).expect("parses");
    let blocks: Vec<String> = (printed.split("\n\n"))
        .map(|b| format!("{}\n", b.trim_end_matches('\n')))
        .collect();
    for item in [
        "Counter::bump",
        "each",
        "clamped_sub",
        "main",
        "each_logged",
        "Quiet",
        "Zero",
    ] {
        let one = query(&an, "interface", item).unwrap_or_else(|c| panic!("{item}: exit {c}"));
        assert!(blocks.contains(&one), "{item}:\n{one}");
    }
    let bump = query(&an, "interface", "Counter::bump").expect("an interface");
    assert!(bump.starts_with("fn Counter::bump["), "{bump}");
    let iface = weir::check::render_interface(an.interfaces().expect("parses"));
    assert!(iface.contains("\nfn Counter__bump[") || iface.starts_with("fn Counter__bump["));
}

/// Decision 2500: a Core W file that imports std items by an alias list reads them under its
/// bindings in `weir interface`, every `weir query` and diagnostics (`Buf`, `buf_push`), and a
/// std item it does not import under its path (`std::buf::Buf`), never as `Buf__std__buf`.
#[test]
fn core_w_imports_name_std_items_as_bound() {
    const SRC: &str = "use std::buf::{Buf, Buf::push as buf_push, Buf::with_capacity as buf_new};\n\
        \n\
        pub fn fill[al: Alloc](b: &mut Buf<Int>, n: Int) -> Unit {\n\
        \x20   buf_push<Int>[al](b, n)\n\
        }\n\
        \n\
        fn main[al: Alloc]() -> Int {\n\
        \x20   let b = buf_new<Int>[al](4usize);\n\
        \x20   fill[al](&mut b, 1);\n\
        \x20   destroy[al] b;\n\
        \x20   0\n\
        }\n";
    let fill = "pub fn fill[al: Alloc](b: &mut Buf<Int>[_], n: Int) -> Unit\n  \
        bound al: Alloc any\n  aborts: al.alloc\n  writes through b: {cap, data, len, [..]} and its shape\n";
    let (code, out) = weir("imports.w", SRC, &["interface", "--format", "short"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.ends_with(&format!("\n{fill}")), "{out}");
    let an = Analysis::load("imports.w", SRC, &FsLoader, Default::default());
    for (kind, target, want) in [
        ("interface", "fill", fill),
        ("row", "fill", "bound al: Alloc any\n"),
        (
            "summary",
            "fill",
            "aborts: al.alloc\nwrites through b: {cap, data, len, [..]} and its shape\n",
        ),
        ("envelope", "fill", ""),
        ("residual", "fill", "{diverge, Alloc}\n"),
        ("callers", "fill", "imports.w:9:5\n"),
        ("type", "8:13", "Buf<Int>[heap]\n"),
    ] {
        assert_eq!(
            query(&an, kind, target).as_deref(),
            Ok(want),
            "{kind} {target}"
        );
    }
    // An item the file does not import is named by its path; an alias by the alias.
    let src = "use std::buf::{Buf::with_capacity as buf_new, Buf::push as buf_push};\n\
        fn main[al: Alloc]() -> Int {\n\
        \x20   let b = buf_new<Int>[al](4usize);\n\
        \x20   buf_push[al](&mut b, 1);\n\
        \x20   0\n\
        }\n";
    let (code, _, err) = run("unbound.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1);
    assert_eq!(
        err,
        "unbound.w:4:5: error[W-TypeArity]: `buf_push` takes 1 type arguments, 0 given\n\
         unbound.w:3:5: error[W-ExplicitDrop]: `b: std::buf::Buf<Int>[heap]` reaches scope end without an explicit `destroy`\n\
         unbound.w:6:1: note: the scope of `b` ends here\n"
    );
    let an = Analysis::load("unbound.w", src, &FsLoader, Default::default());
    assert_eq!(
        query(&an, "type", "3:13").as_deref(),
        Ok("std::buf::Buf<Int>[heap]\n")
    );
}

/// The W-Move hint for moving a field out of a local (`take_apart_hint`): a tuple's names the
/// tuple pattern with `v` at the field, a tuple struct's its `N(v, _)` pattern, a struct's the
/// struct pattern, with `, ..` only where it has other fields; a struct with drop glue, and a
/// local a closure captured, get none. The round
/// gate's mutants-diff (2026-11-08) found nothing pinning the hint: 18 mutants of it survived.
#[test]
fn take_apart_hint_names_the_pattern_that_takes_the_local_apart() {
    let src = "struct Tok: forget { n: Int }\n\
        struct One: forget { a: Tok }\n\
        struct Two: forget { a: Tok, b: Int }\n\
        struct Pair(Tok, Int): forget;\n\
        struct Glued: destruct { a: Tok } drop { () }\n\
        fn eat(t: Tok) -> Int { t.n }\n\
        fn tuple(t: (Tok, Tok)) -> Int { eat(t.1) }\n\
        fn one(o: One) -> Int { eat(o.a) }\n\
        fn two(w: Two) -> Int { eat(w.a) }\n\
        fn pair(p: Pair) -> Int { eat(p.0) }\n\
        fn glued(g: Glued) -> Int { eat(g.a) }\n\
        fn captured(c: Two) -> Int {\n\
        \x20   let f = || eat(c.a);\n\
        \x20   f()\n\
        }\n\
        fn main() -> Int { 0 }\n\
        struct TupleKey(Tok): forget;\n\
        fn tuple_key(u: TupleKey) -> Int { eat(u.0) }\n";
    let (code, _, err) = run("apart.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1);
    let msg = |f: &str| format!("error[W-Move]: cannot move `Tok` out of field `{f}`; borrow it");
    for line in [
        format!(
            "apart.weir:7:38: {}, or take the tuple apart: `let (_, v) = t;`\n",
            msg("1")
        ),
        format!(
            "apart.weir:8:29: {}, or take the struct apart: `let One {{ a }} = o;`\n",
            msg("a")
        ),
        format!(
            "apart.weir:9:29: {}, or take the struct apart: `let Two {{ a, .. }} = w;`\n",
            msg("a")
        ),
        format!(
            "apart.weir:10:31: {}, or take the struct apart: `let Pair(v, _) = p;`\n",
            msg("0")
        ),
        format!("apart.weir:11:33: {}\n", msg("a")),
        format!("apart.weir:13:20: {}\n", msg("a")),
        // A tuple struct by its fields, whatever its name: `TupleKey` is no tuple.
        format!(
            "apart.weir:18:40: {}, or take the struct apart: `let TupleKey(v) = u;`\n",
            msg("0")
        ),
    ] {
        assert!(err.contains(&line), "missing {line:?} in:\n{err}");
    }
}

/// A tuple struct is built by calling its name (decision 15586), so `N::new(…)` on one that
/// declares no `new` says so: `std::cmp::Reverse` lost its `new` to `Reverse(x)`.
#[test]
fn tuple_struct_new_points_to_its_constructor() {
    let src = "use std::cmp::{Reverse};\n\
        struct Pair(Int, Int): copy;\n\
        fn main() -> Int { let r = Reverse::new(3); let p = Pair::new(1, 2); r.0 +% p.1 }\n";
    let (code, _, err) = run("new.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1);
    for line in [
        "new.weir:3:37: error[S-Name]: type `Reverse` has no method or const `new`: a tuple \
         struct is built by calling its name, `Reverse(…)`\n",
        "new.weir:3:59: error[S-Name]: type `Pair` has no method or const `new`: a tuple struct \
         is built by calling its name, `Pair(…, …)`\n",
    ] {
        assert!(err.contains(line), "missing {line:?} in:\n{err}");
    }
}

/// What the surface says where a tuple struct, a `&p` pattern or a loop over an array is
/// misused: each message names the form written, and a field the text does not name is an
/// empty span at its operand (round r15526's mutation pass found each unpinned).
#[test]
fn tuple_struct_ref_pattern_and_array_loop_messages() {
    let case = |dir: &str, name: &str| {
        let path = format!("{ROOT}/tests/surface/{dir}/{name}.weir");
        let src = std::fs::read_to_string(path).expect("case");
        let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{name}: {out}{err}");
        err
    };
    let short = |src: &str| {
        let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{out}{err}");
        err
    };
    let checks: [(String, &[&str]); 6] = [
        (
            case("reject", "R-tuple-struct-misuse"),
            &[
                "main.weir:10:13: error[S-Type]: struct `B` names its fields, so its value is \
               written with them: `B { a: … }`\n",
            ],
        ),
        (
            case("reject", "S-type-array-for-elem-open"),
            &[
                "main.weir:6:5: error[S-Type]: the element type of this array is not known at the \
               loop, so whether `for x in a` gives each element's value (`copy` elements) or must \
               borrow the array is not decided: write the array's type, `let a: [T; N] = …`\n",
            ],
        ),
        (
            case("reject", "R-ref-pattern-refused"),
            &[
                "main.weir:15:15: error[S-Match]: `&` takes a name, `_`, a number, a `char`, a \
                 range, a variant, a tuple or a struct (`&x`, `&_`, `&0`, `&Some(x)`, `&(a, b)`), \
                 not an array or slice:",
                "main.weir:18:15: error[S-Match]: `&` takes a name, `_`, a number, a `char`, a \
                 range, a variant, a tuple or a struct (`&x`, `&_`, `&0`, `&Some(x)`, `&(a, b)`), \
                 not a `Bool`:",
            ],
        ),
        (
            short("fn f<T: copy>(x: T) -> T { let &y = x; y }\nfn main() -> Int { f(3) }\n"),
            &[
                "main.weir:1:32: error[S-Type]: the pattern `&…` matches a borrow (`&T`, `&mut \
               T`), not `T`: drop the `&` (in `match &e` the patterns match `e`, which the \
               `match` borrows: a name binds a borrow of its part)\n",
            ],
        ),
        (
            short("fn main() -> Int { let v = None; match v { Some(&x) => x, None => 0 } }\n"),
            &[
                "main.weir:1:49: error[S-Type]: the pattern `&…` matches a borrow, and the type \
               matched here is not known: annotate it\n",
            ],
        ),
        // `&&p` is `& &p`: the inner `&p` starts after the first `&`.
        (
            short("fn main() -> Int { let x = 3; let r = &x; let &&y = r; y }\n"),
            &[
                "main.weir:1:48: error[S-Type]: the pattern `&…` matches a borrow, and the type \
               matched here is not known",
            ],
        ),
    ];
    for (err, lines) in checks {
        for line in lines {
            assert!(err.contains(line), "missing {line:?} in:\n{err}");
        }
    }
    let loops = short(
        "use std::buf::{Buf};\n\
        fn f(b: &mut Buf<u8>, n: usize, m: usize) -> usize with Panic, Alloc {\n\
        \x20   let s: usize = 0;\n\
        \x20   for c in b.chunks_exact(n) { s += c.len() }\n\
        \x20   for d in b.chunks_exact(m) { b.push(1u8); s += d.len() }\n\
        \x20   s\n\
        }\n\
        fn main() -> usize with Panic, Alloc { let b: Buf<u8> = Buf::new(); \
        b.push(1u8); f(&mut b, 1usize, 1usize) }\n",
    );
    // Two `chunks_exact` loops of one function have iterators of their own: the second's
    // report names its own line, and only it.
    assert!(
        loops.contains("main.weir:5:5: error[R-Escape]: the iterator of the `for` loop at line 5"),
        "{loops}"
    );
    assert!(!loops.contains("loop at line 4"), "{loops}");
    // A tuple struct's field private to its module: the literal's and the pattern's report
    // is an empty span at the operand, where `_0` would stand.
    let dir = Scratch::new("tuple-vis");
    std::fs::create_dir_all(dir.join("pm")).expect("module directory");
    std::fs::write(
        dir.join("pm/v.weir"),
        "pub struct V(Int, pub Int): copy;\npub fn mk() -> V { V(1, 2) }\n",
    )
    .expect("write module");
    std::fs::write(
        dir.join("main.weir"),
        "use pm::v::{V, mk};\nfn main() -> Int {\n    let a = V(10, 20);\n    \
         let V(xy, y) = mk();\n    0\n}\n",
    )
    .expect("write entry");
    let (code, out, err) = weir_in(dir.path(), &["check", "--format", "json", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    for (line, col) in [(3, 15), (4, 11)] {
        let span = format!("\"line\":{line},\"col\":{col},\"end_line\":{line},\"end_col\":{col}}}");
        assert!(out.contains(&span), "missing {span} in:\n{out}");
    }
}

/// A surface program's messages name a tuple struct's field as it writes it, `t.0` and `.9`,
/// never by its Core W name `_0`, which no surface program can write (decision 15587).
#[test]
fn messages_name_a_tuple_field_as_written() {
    let src = "struct Out(pub Int, pub Int): copy;\n\
        fn get(t: Out) -> Int requires t.0 < 4 { t.0 }\n\
        fn main() -> Int { let o = Out(9, 1); o.9 +% get(o) }\n";
    let (code, _, err) = run("field.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1);
    for part in [
        "error[W-Name]: `Out` has no field `.9`",
        "requires `t.0 < 4` at entry",
    ] {
        assert!(err.contains(part), "missing {part:?} in:\n{err}");
    }
    assert!(
        !err.contains("_0") && !err.contains("_9"),
        "a Core W field name in:\n{err}"
    );
}

/// R-HandOut clause 7 drops only the body's own nodes from a parametric clause's value: what
/// was there before the body ran, `*self`, which an iterator's items borrow, still judges it,
/// so `Bag`'s `clone` returning a buffer of `self.xs.iter().copied()`'s items is
/// R-ShapeStable. The surface harness is outside the mutants run; the round gate's mutants-diff
/// (2026-11-08) found `check_clause`'s `o < body_nodes` → `o == body_nodes` (which keeps none
/// of them) uncaught.
#[test]
fn parametric_clause_value_keeps_what_was_there_before_the_body() {
    let src = include_str!("surface/reject/R-clone-iter-items-hold-self.weir");
    let (code, _, err) = run("clone.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let line = "clone.weir:14:9: error[R-ShapeStable]: the value of clause `clone`, the op result, \
        borrows into an enum payload of `*self`";
    assert!(err.contains(line), "missing {line:?} in:\n{err}");
}

/// Decision 2500: a surface program names each std item as the file holding the text imports
/// it (`Clock` in `main.weir`, `Buf` in `util.weir`), and by its path where that file does not
/// (`std::buf::Buf` in `main.weir`), in `weir interface` and `weir query`; a module the file
/// imports by `use m;` by its binding. The committed `.iface` keeps the Core W names its entries
/// are matched by.
#[test]
fn surface_imports_name_std_items_as_written() {
    let dir = package(
        "package demo\n",
        &[
            (
                "util.weir",
                "use std::buf::{Buf};\n\
                 \n\
                 pub fn make() -> Buf<Int> with Alloc {\n\
                 \x20   Buf::new()\n\
                 }\n\
                 \n\
                 pub fn fill(b: &mut Buf<Int>, n: Int) with Alloc {\n\
                 \x20   b.push(n);\n\
                 }\n",
            ),
            (
                "main.weir",
                "use std::time::{Clock};\n\
                 use std::sim::{Draws, world};\n\
                 use util;\n\
                 \n\
                 fn stamp() -> Int with Clock {\n\
                 \x20   Clock.now()\n\
                 }\n\
                 \n\
                 fn main() -> Int with Alloc, Panic {\n\
                 \x20   world(0, Draws::Seed(1), || {\n\
                 \x20       let b = util::make();\n\
                 \x20       util::fill(&mut b, stamp());\n\
                 \x20       let n = b.len();\n\
                 \x20       destroy b;\n\
                 \x20       if n == 1usize { 1 } else { 0 }\n\
                 \x20   })\n\
                 }\n",
            ),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["interface", "--bless", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    let iface = std::fs::read_to_string(dir.join("util.iface")).expect("blessed");
    assert!(
        iface.contains("pub fn make__demo__util[Alloc: Alloc]() -> Buf__std__buf<Int>[_]\n"),
        "{iface}"
    );
    let (code, out, err) = weir_in(dir.path(), &["interface", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    for want in [
        "fn stamp[Clock: Clock]() -> Int\n  bound Clock: Clock\n",
        "pub fn demo::util::make[Alloc: Alloc]() -> Buf<Int>[_]\n",
        "pub fn demo::util::fill[Alloc: Alloc](b: &mut Buf<Int>[_], n: Int) -> Unit\n",
    ] {
        assert!(out.contains(want), "{want}\nin\n{out}");
    }
    assert!(!out.contains("__"), "{out}");
    let (code, _, err) = weir_in(dir.path(), &["check", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    let path = dir.join("main.weir");
    let src = std::fs::read_to_string(&path).expect("main");
    let an = query_load(path.to_str().expect("utf-8"), &src);
    for (kind, target, want) in [
        ("row", "stamp", "bound Clock: Clock\n"),
        (
            "interface",
            "demo::util::make",
            "pub fn demo::util::make[Alloc: Alloc]() -> Buf<Int>[_]\n  bound Alloc: Alloc any\n  aborts: Alloc.alloc\n",
        ),
        ("type", "11:17", "std::buf::Buf<Int>[heap]\n"),
    ] {
        assert_eq!(
            query(&an, kind, target).as_deref(),
            Ok(want),
            "{kind} {target}"
        );
    }
}

/// Decision 3796 (M2's item from decision 360): `weir query type`, the LSP's hover and the
/// playground's read one printer (`query::expr_type`), which names a user module's items inside a
/// type as the file writes them: `Sh` where imported, `shapes::Sh` by its binding where not,
/// inside a closure type too, never `Sh__demo__shapes`.
#[test]
fn query_type_names_module_items_as_written() {
    let dir = package(
        "package demo\n",
        &[
            (
                "shapes.weir",
                "pub struct Pt { pub x: Int }\n\
                 pub enum Sh { Dot(Pt), No }\n\
                 pub fn mk(n: Int) -> Sh { Sh::Dot(Pt { x: n }) }\n",
            ),
            (
                "main.weir",
                "use shapes::{Pt};\n\
                 use shapes;\n\
                 fn main() -> Int {\n\
                 \x20   let s = shapes::mk(1);\n\
                 \x20   let f = |p: &shapes::Pt| -> Int { p.x };\n\
                 \x20   let p = Pt { x: 2 };\n\
                 \x20   match s { shapes::Sh::Dot(q) => f(&q) +% f(&p), shapes::Sh::No => 0 }\n\
                 }\n",
            ),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["interface", "--bless", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    let path = dir.join("main.weir");
    let src = std::fs::read_to_string(&path).expect("main");
    let an = query_load(path.to_str().expect("utf-8"), &src);
    for (target, want) in [
        ("4:13", "shapes::Sh\n"),
        ("5:13", "fn(&Pt) -> Int portable\n"),
        ("6:13", "Pt\n"),
    ] {
        assert_eq!(query(&an, "type", target).as_deref(), Ok(want), "{target}");
    }
}

/// A program with diagnostics: `callers` and `type` still answer, the check's facts do not.
#[test]
fn query_exit_codes_on_diagnostics() {
    let src = QUERY_FIXTURE.replace("c.bump(3)", "c.bump(true)");
    let an = query_load(QUERY_PATH, &src);
    assert_eq!(query(&an, "row", "each").err(), Some(1));
    assert_eq!(query(&an, "residual", "main").err(), Some(1));
    assert!(query(&an, "callers", "each").is_ok());
    assert!(query(&an, "type", "29:11").is_ok());
    let (code, _) = weir("query-bad.weir", &src, &["query", "row", "each"]);
    assert_eq!(code, 1);
}

/// `weir check --format json` on the fixtures
/// `tests/cli/diagnostics-{cap,edge,dyn,fs,canonical,surface-fix,rewrite}.weir` prints exactly the
/// `.json` of the same name (exit 1); a clean program and `weir elaborate
/// --format json` of an elaborating one print an empty list (exit 0).
#[test]
fn json_diagnostics_are_the_fixtures() {
    let weir_at = |args: &[&str]| {
        let (code, out, _) = weir_in(Path::new(ROOT), args);
        (code, out)
    };
    for name in [
        "diagnostics-cap",
        "diagnostics-edge",
        "diagnostics-dyn",
        "diagnostics-fs",
        "diagnostics-canonical",
        "diagnostics-surface-fix",
        "diagnostics-rewrite",
    ] {
        let file = format!("tests/cli/{name}.weir");
        let (code, out) = weir_at(&["check", "--format", "json", &file]);
        assert_eq!(code, 1, "{out}");
        let want =
            std::fs::read_to_string(format!("{ROOT}/tests/cli/{name}.json")).expect("fixture");
        assert_eq!(out, want, "{name}");
    }
    let (code, out) = weir_at(&[
        "elaborate",
        "--format",
        "json",
        "tests/cli/diagnostics-edge.weir",
    ]);
    assert_eq!((code, out.as_str()), (0, "{\"diagnostics\":[]}\n"));
    let (code, out) = weir(
        "ok.w",
        "fn main() -> Int { 1 }\n",
        &["check", "--format", "json"],
    );
    assert_eq!((code, out.as_str()), (0, "{\"diagnostics\":[]}\n"));
}

/// One `weir check` run reports the errors of every phase (surface.md §1 "Errors of every
/// phase"): the S-Name in `next`'s body leaves `next` absent with its signature, and the W-Type of
/// `ready` and the R-OverflowFact of `total` (with its fix adding `Panic` to `total`'s row)
/// follow it, in the text, in `--format json` alike and in that order; `weir elaborate` and
/// `weir run` print the S-Name alone. Exit 1 throughout.
#[test]
fn check_reports_every_phase() {
    let src = "fn next(seq: Int) -> Int {\n    sequence + 1\n}\n\nfn ready(n: Int) -> Bool {\n    n\n}\n\nfn total(a: Int, b: Int) -> Int {\n    a + b\n}\n\nfn main() -> Int {\n    total(next(1), 2)\n}\n";
    let name_error = "phases.weir:2:5: error[S-Name]: `sequence` is not in scope\n";
    let (code, out, err) = run("phases.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str()), (1, ""));
    let want = format!(
        "{name_error}{}{}{}",
        "phases.weir:5:26: error[W-Type]: expected `Bool`, found `Int`\n",
        "phases.weir:10:5: error[R-OverflowFact]: `+` may overflow: no fact bounds `a + b` within `Int`; put `Panic` in the row to trap instead, use a wrapping or `checked_` form, or establish it with a dominating `if`\n",
        "phases.weir:9:33: help: add `Panic` to the row of `total`\n",
    );
    assert_eq!(err, want);
    let (code, out) = weir("phases.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1);
    let json = weir::json::Json::parse(&out).expect("json");
    let ds = json
        .get("diagnostics")
        .and_then(|d| d.as_arr())
        .expect("list");
    let at: Vec<(&str, i64)> = (ds.iter())
        .map(|d| {
            let code = d.get("code").and_then(|c| c.as_str()).expect("code");
            let line = (d.get("primary").and_then(|p| p.get("line")))
                .and_then(|l| l.as_i64())
                .expect("line");
            (code, line)
        })
        .collect();
    assert_eq!(at, [("S-Name", 2), ("W-Type", 5), ("R-OverflowFact", 10)]);
    for cmd in ["elaborate", "run"] {
        let (code, out, err) = run("phases.weir", src, &[cmd, "--format", "short"]);
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (1, "", name_error),
            "{cmd}"
        );
    }
}

/// A surface program's diagnostics name module items by path, in text and JSON alike
/// (surface.md §12), and never by their mangled Core W names.
#[test]
fn surface_messages_speak_surface() {
    let dir = Scratch::new("cli-surface-names");
    std::fs::create_dir_all(dir.join("dev")).expect("temp dir");
    std::fs::write(
        dir.join("dev/meter.weir"),
        "struct Lease: linear {}\n\
         fn give(l: Lease) { discard l }\n\
         pub effect Sensor { fallible fn read() -> Int; }\n\
         pub fn sample() -> Int with Sensor { let l = Lease {}; let v = read(); give(l); v }\n",
    )
    .expect("write module");
    std::fs::write(
        dir.join("main.weir"),
        "use dev::meter::{Sensor, sample};\n\
         handler Fixed for Sensor { tail fn read() { 7 } }\n\
         fn main() -> Int { with Fixed { sample() } }\n",
    )
    .expect("write program");
    let check = |json: bool| {
        let mut args = vec!["check"];
        if json {
            args.extend(["--format", "json"]);
        }
        args.push("main.weir");
        let (code, out, err) = weir_in(dir.path(), &args);
        assert_eq!(code, 1, "{out}{err}");
        out + &err
    };
    let (text, json) = (check(false), check(true));
    for name in ["`dev::meter::sample`", "`l: dev::meter::Lease`"] {
        assert!(text.contains(name), "{name}\nin\n{text}");
        assert!(json.contains(name), "{name}\nin\n{json}");
    }
    assert!(!text.contains("__") && !json.contains("__"), "{text}{json}");

    // Only renamed (module) items are rewritten: a root item and a local of the plain name stay.
    std::fs::write(
        dir.join("m.weir"),
        "pub struct Tx: linear {}\n\
         pub fn mk() -> Tx { Tx {} }\n\
         pub fn eat(t: Tx) { discard t }\n",
    )
    .expect("write module");
    std::fs::write(
        dir.join("main.weir"),
        "use m;\n\
         struct Tx: linear {}\n\
         effect E { fallible fn get() -> Int; }\n\
         handler H for E { fallible fn get() { 1 } }\n\
         fn main() -> Int {\n\
             with H { let mk = Tx {}; let t = m::mk(); let v = get(); discard mk; m::eat(t); v }\n\
         }\n",
    )
    .expect("write program");
    let text = check(false);
    for name in ["`mk: Tx`", "`t: m::Tx`"] {
        assert!(text.contains(name), "{name}\nin\n{text}");
    }
}

/// A Rust-shaped `fold` or `try_fold` step, answering the next accumulator, names the in-place
/// shape std's take, and a closure at a one-argument `&mut` bound or answering something else
/// keeps the checker's `W-Type` (decision 12637); a closure `?` whose closure's result nothing
/// has fixed says to write it, unless the rest of the body fixes it (decision 12636).
#[test]
fn closure_step_and_open_result_name_the_fix() {
    let check = |name: &str| {
        let case = format!("{ROOT}/tests/surface/reject/{name}");
        let src = std::fs::read_to_string(case).expect("case");
        let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{out}{err}");
        out + &err
    };
    let steps = check("R-closure-step-rust-shaped.weir");
    for want in [
        "main.weir:7:65: error[S-Type]: this step answers the next accumulator, and its bound `Fn2` wants `Result<Unit, Unit>`: it is passed its accumulator by `&mut` to write in place, as std's `fold`, `try_fold` and `reduce` take their step; write `|acc, x| { *acc = …; Ok(()) }`, or a `for` loop with `?`\n",
        "main.weir:12:41: error[S-Type]: this step answers the next accumulator, and its bound `Fn2` wants `Unit`: it is passed its accumulator by `&mut` to write in place, as std's `fold`, `try_fold` and `reduce` take their step; write `|acc, x| { *acc = … }`\n",
    ] {
        assert_eq!(steps.matches(want).count(), 1, "{want}\nin\n{steps}");
    }
    let not_folds = check("R-closure-step-not-a-fold.weir");
    for want in [
        "main.weir:18:14: error[W-Type]: expected `Unit`, found `Int`\n",
        "main.weir:21:14: error[W-Type]: expected `Unit`, found `Option<Int>`\n",
        "main.weir:22:27: error[W-Type]: expected `Unit`, found `Int`\n",
    ] {
        assert_eq!(
            not_folds.matches(want).count(),
            1,
            "{want}\nin\n{not_folds}"
        );
    }
    assert!(!not_folds.contains("accumulator"), "{not_folds}");
    let open = check("R-closure-question-open-result.weir");
    for want in [
        "`?` on an `Option` returns `None` from the closure, and nothing has fixed the closure's result type yet: write it, `|…| -> Option<…> { … }`",
        "`?` returns its `Err` from a closure whose result type is a `Result`, and nothing has fixed this closure's yet: write it, `|…| -> Result<…, Str> { … }`",
    ] {
        assert_eq!(open.matches(want).count(), 1, "{want}\nin\n{open}");
    }
    let tail_fixed = check("R-closure-question-option-fixed-result.weir");
    let open_msg = "`?` on an `Option` returns `None` from the closure, and nothing has fixed the closure's result type yet: write it, `|…| -> Option<…> { … }`";
    for want in [
        format!("main.weir:11:17: error[S-Type]: {open_msg}\n"),
        format!("main.weir:15:18: error[S-Type]: {open_msg}\n"),
        "main.weir:19:17: error[S-Type]: `?` on an `Option` returns `None` early, so it needs code returning an `Option`, and this returns `Result<Int, Str>`: write `.ok_or(err)?`, which returns `Err(err)` on `None`, or `match` on the `Option`\n".to_string(),
    ] {
        assert_eq!(
            tail_fixed.matches(&want).count(),
            1,
            "{want}\nin\n{tail_fixed}"
        );
    }
    // A closure whose result is written, and a clause whose answer is still a variable, have no
    // open closure result: neither message names a closure (decision 12636).
    let not_open = check("R-question-result-fixed-not-open.weir");
    assert!(!not_open.contains("closure"), "{not_open}");
    let want = "main.weir:24:31: error[S-Cap]: no `Throw<Str>` capability in scope\n";
    assert_eq!(not_open.matches(want).count(), 1, "{want}\nin\n{not_open}");
    // A closure whose result is fixed as a `Result` is no open one, and there `.ok_or(err)?`
    // returns the `Err`; in a function returning neither, it throws (decision 12638).
    let fixed = check("R-closure-exit-question-mismatch.weir");
    let want = "main.weir:18:12: error[S-Type]: `?` on an `Option` returns `None` early, so it needs code returning an `Option`, and this returns `Result<Int, Str>`: write `.ok_or(err)?`, which returns `Err(err)` on `None`, or `match` on the `Option`\n";
    assert_eq!(fixed.matches(want).count(), 1, "{want}\nin\n{fixed}");
    let src = "struct Wrap {\n    n: Int,\n}\n\nfn first(o: Option<Int>) -> Wrap {\n    Wrap { n: o? }\n}\n\nfn main() -> Int {\n    first(Some(1)).n\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let elsewhere = out + &err;
    assert_eq!(code, 1, "{elsewhere}");
    let want = "write `.ok_or(err)?`, which throws `err` on `None` through the row's `Throw`, or `match` on the `Option`";
    assert_eq!(
        elsewhere.matches(want).count(),
        1,
        "{want}\nin\n{elsewhere}"
    );
}

/// A `?` that two enums in scope could convert by names both and how to pick one, rather than
/// the missing `Throw` it would report with none (surface.md §5).
#[test]
fn ambiguous_conversion_names_each_variant() {
    let case = format!("{ROOT}/tests/surface/reject/R-try-from-ambiguous.weir");
    let src = std::fs::read_to_string(case).expect("case");
    let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "`?` could wrap this `SqlError` error by `WriteError::WriteSql` or `ReadError::ReadSql`, a `Throw` of each enum being in scope; pick one with `.map_err(|e| WriteError::WriteSql(e))?`";
    assert_eq!(out.matches(want).count(), 1, "{out}");
}

/// An `impl Tr for T` handler written from its Core W target names that target's items by
/// their paths (surface.md §12): `impl Iterator for std::iter::Filter<I, P>`, not
/// `Filter__std__iter`.
#[test]
fn impl_names_show_target_item_paths() {
    let case = format!("{ROOT}/tests/surface/reject/R-iter-filter-source-no-free.weir");
    let src = std::fs::read_to_string(case).expect("case");
    let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want =
        "canonical handler `impl Iterator for std::iter::Filter<I, P>`, serving its region `heap`";
    assert_eq!(out.matches(want).count(), 1, "{out}");
}

/// An `Iterator` method on a range is `S-Cap` naming the range's iterator, a range being a value
/// and not an iterator (surface.md §5, Rust's regret `Range: Iterator`): its machine-applicable
/// fix writes `iter().` before the method, and the program it makes runs (decision 12442).
#[test]
fn iterator_method_on_a_range_calls_its_iter() {
    use weir::json::Json;
    let case = format!("{ROOT}/tests/surface/reject/R-for-step-by-range.weir");
    let src = std::fs::read_to_string(case).expect("case");
    let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "main.weir:6:21: error[S-Cap]: no `Iterator` capability for `std::iter::Range<usize>`: `step_by` here is trait `Iterator`'s method, which it does not implement\nmain.weir:6:21: help: call `step_by` on its iterator: `.iter().step_by(…)`\n";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    // `map`'s error leaves nothing for `count` to report (`row_of_ity`).
    assert!(
        out.contains("main.weir:7:17: help: call `map` on its iterator: `.iter().map(…)`\n"),
        "{out}"
    );
    assert_eq!(out.matches("error[").count(), 2, "{out}");
    let (_, json, _) = run("main.weir", &src, &["check", "--format", "json"]);
    let doc = Json::parse(&json).expect("json");
    let mut lines: Vec<String> = src.lines().map(str::to_string).collect();
    let diags = doc
        .get("diagnostics")
        .and_then(Json::as_arr)
        .expect("diagnostics");
    let mut edits = Vec::new();
    for d in diags {
        let fixes = d.get("fixes").and_then(Json::as_arr).unwrap_or_default();
        let [f] = fixes else {
            panic!("one fix: {json}")
        };
        assert_eq!(
            f.get("class").and_then(Json::as_str),
            Some("machine-applicable")
        );
        for e in f.get("edits").and_then(Json::as_arr).unwrap_or_default() {
            let l = e.get("location").expect("location");
            let at = |k| l.get(k).and_then(Json::as_i64).expect("position") as usize;
            assert_eq!(
                (at("line"), at("col")),
                (at("end_line"), at("end_col")),
                "{json}"
            );
            let new = e.get("new_text").and_then(Json::as_str).expect("text");
            edits.push((at("line"), at("col"), new.to_string()));
        }
    }
    edits.sort();
    for (line, col, new) in edits.into_iter().rev() {
        lines[line - 1].insert_str(col - 1, &new);
    }
    let fixed = lines.join("\n");
    assert!(
        fixed.contains("for i in (0..n).iter().step_by(3) {"),
        "{fixed}"
    );
    let (code, out, err) = run("main.weir", &fixed, &["run"]);
    assert_eq!(code, 0, "{out}{err}\n{fixed}");
    assert!(out.contains("value 28"), "{out}");
}

/// The `iter().` fix of an `Iterator` method on a range is only a suggestion where the fixed
/// program would not check: `('a'..'e').step_by(2)`'s `iter` needs `Step<char>`, and
/// `(0..3).zip(0..3)`'s argument is a range too (decision 12442). On a literal range it applies,
/// and the literals take their type from the loop (decision 12443).
#[test]
fn range_iter_fix_applies_only_where_iter_resolves() {
    use weir::json::Json;
    let class = |src: &str| {
        let (code, json, _) = run("main.weir", src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{json}");
        let doc = Json::parse(&json).expect("json");
        let diags = doc
            .get("diagnostics")
            .and_then(Json::as_arr)
            .expect("diagnostics");
        let [d] = diags else {
            panic!("one diagnostic: {json}")
        };
        assert_eq!(
            d.get("code").and_then(Json::as_str),
            Some("S-Cap"),
            "{json}"
        );
        let fixes = d.get("fixes").and_then(Json::as_arr).unwrap_or_default();
        let [f] = fixes else {
            panic!("one fix: {json}")
        };
        f.get("class")
            .and_then(Json::as_str)
            .unwrap_or("")
            .to_string()
    };
    let chars = "fn main() -> usize {\n    let t: usize = 0;\n    for _c in ('a'..'e').step_by(2) { t +%= 1 };\n    t\n}\n";
    assert_eq!(class(chars), "suggestion");
    let zipped = "fn main() -> usize {\n    let t: usize = 0;\n    for (a, b) in (0..3).zip(0..3) { t +%= a *% b };\n    t\n}\n";
    assert_eq!(class(zipped), "suggestion");
    let ints = "fn main() -> usize {\n    let t: usize = 0;\n    for i in (0..10).step_by(3) { t +%= i };\n    t\n}\n";
    assert_eq!(class(ints), "machine-applicable");
    let fixed = ints.replace(".step_by(", ".iter().step_by(");
    let (code, out, err) = run("main.weir", &fixed, &["run"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("value 18"), "{out}");
}

/// R-EntryFact says why an argument stands for no term (core.md R-EntryFact clause 3, decision
/// 12440): one evaluated before an argument that writes may have been changed by it; one after
/// the last writer is judged as any argument, here a `pub` call's result no fact names.
#[test]
fn entry_fact_says_why_an_argument_names_no_term() {
    let src = "fn set(p: &mut u32) -> u32 { *p = 9u32; 1u32 }\npub fn pick() -> u32 { 2u32 }\nfn first(i: u32, pad: u32) -> u32 requires i < 3 { i }\nfn ne5(pad: u32, i: u32) -> u32 requires i != 5 { i }\nfn main() -> u32 {\n    let j = 2u32;\n    first(j, set(&mut j)) +% ne5(set(&mut j), pick())\n}\n";
    let (code, out, err) = run("main.w", src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let before = "main.w:7:5: error[R-EntryFact]: `first(j, set(&mut j))` needs `j < 3`: `first` requires `i < 3` at entry, and evaluating the arguments may change what it names;";
    assert_eq!(out.matches(before).count(), 1, "{out}");
    let after = "main.w:7:30: error[R-EntryFact]: `ne5(set(&mut j), pick())` calls `ne5`, which requires `i != 5` at entry, and an argument is the result of `pick`, whose `ensures` promises nothing of it, so nothing here gives `result != 5`: bind it with `let` and test that local before the call (`let at = …;`, then `if at != 5`)";
    assert_eq!(out.matches(after).count(), 1, "{out}");
}

/// R-EntryFact and R-OverflowFact at an operand that is no value facts name say what to write
/// (decision 12765): a wrapping difference the facts keep in range is written `n - 1` by a
/// machine-applicable fix, and named so where they do not; a sum an `if` tests as written is
/// bound by `let` before the `if`; an element read names its callee and the test the caller
/// writes; an integer behind a borrow is copied out. Two calls are never bound as one.
#[test]
fn unnamed_operand_says_what_to_write() {
    use weir::json::Json;
    // A surface reject case by its name, or a Core W one by its file name (`….w`).
    let check = |n: &str| {
        let (path, main) = match n.ends_with(".w") {
            true => (format!("{ROOT}/tests/corpus/reject/{n}"), "main.w"),
            false => (format!("{ROOT}/tests/surface/reject/{n}.weir"), "main.weir"),
        };
        let src = std::fs::read_to_string(path).expect("case");
        let (code, json, err) = run(main, &src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{json}{err}");
        let doc = Json::parse(&json).expect("json");
        let diags = doc
            .get("diagnostics")
            .and_then(Json::as_arr)
            .expect("diagnostics");
        (diags.iter())
            .filter(|d| {
                d.get("code")
                    .and_then(Json::as_str)
                    .is_some_and(|c| c.starts_with("R-"))
            })
            .map(|d| {
                let msg = d
                    .get("message")
                    .and_then(Json::as_str)
                    .unwrap_or("")
                    .to_string();
                let fixes: Vec<(String, String)> = (d.get("fixes").and_then(Json::as_arr))
                    .unwrap_or_default()
                    .iter()
                    .map(|f| {
                        let s = |k| f.get(k).and_then(Json::as_str).unwrap_or("").to_string();
                        (s("class"), s("title"))
                    })
                    .collect();
                (msg, fixes)
            })
            .collect::<Vec<_>>()
    };
    let machine = |t: &str| vec![("machine-applicable".to_string(), t.to_string())];
    let [(msg, fixes)] = &check("R-entry-wrapping-index-guarded")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.ends_with("an argument may wrap (`+%`, `-%`), and no fact follows a value that may; `n -% 1` may wrap, so no fact follows it, but the facts here keep `n - 1` in range, which they follow: write `n - 1`, which computes the same"), "{msg}");
    assert_eq!(fixes, &machine("write `n - 1`"));
    let [(msg, fixes)] = &check("R-entry-wrapping-index-unguarded")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.ends_with("`n -% 1` may wrap, so no fact follows it: the facts follow `n - 1` where they keep it in range, which they do not here; establish that with a dominating `if` and write `n - 1`"), "{msg}");
    assert!(fixes.is_empty(), "{fixes:?}");
    let sums = check("R-entry-tested-sum-index");
    assert_eq!(sums.len(), 2, "{sums:?}");
    for (msg, fixes) in &sums {
        assert!(msg.ends_with("an argument is no value facts name; the test of `i +% j` above names no fact either: bind it before the `if`, `let ix = i +% j;`, then test and use `ix`"), "{msg}");
        assert_eq!(fixes, &machine("bind `i +% j` as `ix` before the `if`"));
    }
    let calls = check("R-entry-retested-call-index");
    assert_eq!(calls.len(), 2, "{calls:?}");
    assert!(calls.iter().all(|(_, f)| f.is_empty()), "{calls:?}");
    assert!(calls[1].0.contains("an argument is the result of `three`, whose `ensures` promises nothing of it, so nothing here gives `result < v.len`"), "{calls:?}");
    let [(msg, fixes)] = &check("R-entry-element-index")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.contains("an argument is the result of `Buf::get`, whose `ensures` promises nothing of it, so nothing here gives `result < ch.len`: bind it with `let` and test that local before the call (`let at = …;`, then `if at < ch.len`)"), "{msg}");
    assert!(fixes.is_empty(), "{fixes:?}");
    let deref = check("R-overflow-deref-counter");
    let behind = "no fact names `*pos`, an integer read through a borrow (facts name a field read through one, as `p.len`, never the integer it points to): copy it into a local first (`let v = *pos;`), test that and use it, and store it back (`*pos = …`)";
    assert_eq!(deref.len(), 2, "{deref:?}");
    assert!(deref.iter().all(|(m, _)| m.contains(behind)), "{deref:?}");
    let [(msg, fixes)] = &check("R-overflow-wrapping-shift-amount")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.contains("an operand of `50u64 << (a -% 1)` may wrap (`+%`, `-%`), and no fact follows a value that may; `a -% 1` may wrap"), "{msg}");
    assert_eq!(fixes, &machine("write `a - 1`"));
    // Review of decision 12765 (decision 12768): Core W's proved form is the built-in's call;
    // inside `wrapping { … }` `-` wraps too, so no edit; a bind whose test entails nothing is
    // a suggestion; of two tests the outer one that bounds the index is bound; and the bind
    // outranks a trapping form the facts do not keep in range.
    let [(msg, fixes)] = &check("R-entry-core-wrapping-arg.w")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.ends_with("but the facts here keep `sub_proved(k, 1usize)` in range, which they follow: write `sub_proved(k, 1usize)`, which computes the same"), "{msg}");
    assert_eq!(fixes, &machine("write `sub_proved(k, 1usize)`"));
    let [(msg, fixes)] = &check("R-entry-wrapping-in-block")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.ends_with("`n -% 1` may wrap, so no fact follows it, and inside `wrapping { … }` `-` wraps as well: compute it before the block, bound by `let` (`n - 1` where the facts keep it in range), and use that local"), "{msg}");
    assert!(fixes.is_empty(), "{fixes:?}");
    for n in ["R-entry-tested-sum-no-bound", "R-entry-tested-sum-equal"] {
        let [(msg, fixes)] = &check(n)[..] else {
            panic!("one diagnostic")
        };
        assert!(msg.ends_with("the test of `k +% d` above names no fact either: bound before the `if` (`let i = k +% d;`, then test and use `i`) it would, though not one that proves what is asked here"), "{msg}");
        let suggestion = vec![(
            "suggestion".to_string(),
            "bind `k +% d` as `i` before the `if`".to_string(),
        )];
        assert_eq!(fixes, &suggestion);
    }
    let [(_, fixes)] = &check("R-entry-tested-sum-nested")[..] else {
        panic!("one diagnostic")
    };
    assert_eq!(fixes, &machine("bind `k +% d` as `i` before the `if`"));
    let [(msg, fixes)] = &check("R-entry-tested-wrapping-sum")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.ends_with("an argument is no value facts name; the test of `k +% 1` above names no fact either: bind it before the `if`, `let i = k +% 1;`, then test and use `i`"), "{msg}");
    assert_eq!(fixes, &machine("bind `k +% 1` as `i` before the `if`"));
    // Second reading (decision 12769): no Core W edit where the operation's text starts inside
    // its left operand's parentheses; an `&mut` handed to a call in the `if` writes what the
    // test compared against, so its bind is a suggestion.
    let [(msg, fixes)] = &check("R-entry-core-wrapping-paren.w")[..] else {
        panic!("one diagnostic")
    };
    assert!(msg.contains("`p.n -% 1usize` may wrap, so no fact follows it, but the facts here keep `sub_proved(p.n, 1usize)` in range"), "{msg}");
    assert!(fixes.is_empty(), "{fixes:?}");
    let [(_, fixes)] = &check("R-entry-tested-sum-popped")[..] else {
        panic!("one diagnostic")
    };
    let suggestion = vec![(
        "suggestion".to_string(),
        "bind `k +% d` as `j` before the `if`".to_string(),
    )];
    assert_eq!(fixes, &suggestion);
    // The mutation pass (decision 12770): each form of the trapping fix, the bind outranking a
    // trapping form that is in range but proves nothing, a test no `let` may bind, and the
    // bind over each form of test and requirement.
    let forms = check("R-entry-wrapping-forms");
    let [next, lit, prev, tested, bounded, loose, wide] = &forms[..] else {
        panic!("seven diagnostics: {forms:?}")
    };
    assert_eq!(next.1, machine("write `k + 1`"));
    assert_eq!(lit.1, machine("write `2 - 1`"));
    assert!(prev.0.ends_with("but the facts here keep `n - 1` in range, which they follow: write `n - 1`, then establish the rest with a dominating `if`"), "{prev:?}");
    assert!(prev.1.is_empty(), "{prev:?}");
    assert_eq!(tested.1, machine("bind `k -% 1` as `i` before the `if`"));
    assert_eq!(bounded.1, machine("write `k - 1`"));
    assert!(
        loose
            .0
            .ends_with("write `k - 1`, then establish the rest with a dominating `if`"),
        "{loose:?}"
    );
    assert!(loose.1.is_empty(), "{loose:?}");
    assert_eq!(wide.1, machine("write `width(n) - 1`"));
    let [(msg, fixes)] = &check("R-entry-wrapping-arg-panic")[..] else {
        panic!("one diagnostic")
    };
    assert!(
        msg.ends_with("write `k - 1`, which computes the same"),
        "{msg}"
    );
    assert!(fixes.is_empty(), "{fixes:?}");
    let unbound = check("R-entry-tested-sum-unbound");
    assert_eq!(unbound.len(), 5, "{unbound:?}");
    assert!(unbound.iter().all(|(_, f)| f.is_empty()), "{unbound:?}");
    assert!(unbound[3].0.ends_with("a test of `k +% d` itself names no fact: bind it with `let` before the test, then test and use that local"), "{unbound:?}");
    let binds = check("R-entry-tested-sum-forms");
    let [(_, or), rest @ ..] = &binds[..] else {
        panic!("{binds:?}")
    };
    let maybe = (
        "suggestion".to_string(),
        "bind `k +% d` as `i` before the `if`".to_string(),
    );
    assert_eq!(or, &vec![maybe.clone()]);
    let bind = |e: &str| machine(&format!("bind `{e}` as `i` before the `if`"));
    let mut want = ["k +% d", "k +% d", "k +% d", "(k + 1) +% d", "k +% d"]
        .map(bind)
        .to_vec();
    want.extend([vec![maybe.clone()], bind("k +% d")]);
    assert_eq!(
        rest.iter().map(|(_, f)| f.clone()).collect::<Vec<_>>(),
        want
    );
    let bounds = check("R-entry-tested-sum-bounds");
    let sums = bind("(k + 1) +% (d + 1)");
    let maybe = vec![maybe];
    let want = vec![
        maybe.clone(),
        bind("k +% d"),
        sums.clone(),
        sums,
        maybe.clone(),
        maybe,
    ];
    assert_eq!(
        bounds.iter().map(|(_, f)| f.clone()).collect::<Vec<_>>(),
        want
    );
    let [(_, fixes)] = &check("R-overflow-wrapping-addend")[..] else {
        panic!("one diagnostic")
    };
    assert_eq!(fixes, &machine("write `k - 1`"));
    let [(_, fixes)] = &check("R-entry-core-wrapping-paren-rhs.w")[..] else {
        panic!("one diagnostic")
    };
    assert_eq!(fixes, &machine("write `sub_proved(p.n, 1usize)`"));
}

/// The bind fix's edits (decision 12770): its `let` on a line of its own, indented as the `if`;
/// the name in place of every copy of the sum in the `if`, but none where a `for` there binds
/// another local of a name the sum reads (the surface's lowered to a `let`, Core W's its own).
#[test]
fn bind_fix_edits_replace_each_copy_it_may() {
    use weir::json::Json;
    // A surface reject case by its name, or a Core W one by its file name (`….w`).
    let edits = |n: &str| -> Vec<Vec<(i64, String)>> {
        let (path, main) = match n.ends_with(".w") {
            true => (format!("{ROOT}/tests/corpus/reject/{n}"), "main.w"),
            false => (format!("{ROOT}/tests/surface/reject/{n}.weir"), "main.weir"),
        };
        let src = std::fs::read_to_string(path).expect("case");
        let (code, json, err) = run(main, &src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{json}{err}");
        let doc = Json::parse(&json).expect("json");
        let diags = doc
            .get("diagnostics")
            .and_then(Json::as_arr)
            .expect("diagnostics");
        // Each edit of these lies on one line: the `let` is inserted, the rest replace a sum.
        let edit = |e: &Json| {
            let at = |k| (e.get("location").and_then(|l| l.get(k))).and_then(Json::as_i64);
            let text = e.get("new_text").and_then(Json::as_str).unwrap_or("");
            assert_eq!(at("line"), at("end_line"), "{text:?}");
            (at("line").expect("line"), text.to_string())
        };
        (diags.iter())
            .filter_map(|d| d.get("fixes").and_then(Json::as_arr)?.first())
            .map(|f| {
                f.get("edits")
                    .and_then(Json::as_arr)
                    .expect("edits")
                    .iter()
                    .map(edit)
                    .collect()
            })
            .collect()
    };
    let sums = edits("R-entry-tested-sum-index");
    let want: Vec<(i64, String)> = [
        (7, "let ix = i +% j;\n        "),
        (7, "ix"),
        (7, "ix"),
        (8, "ix"),
    ]
    .map(|(l, t)| (l, t.to_string()))
    .to_vec();
    assert_eq!(sums, vec![want.clone(), want], "{sums:?}");
    let forms = edits("R-entry-tested-sum-forms");
    let looped =
        [(53, "let i = k +% d;\n    "), (53, "i"), (60, "i")].map(|(l, t)| (l, t.to_string()));
    assert_eq!(
        forms.last().map(Vec::as_slice),
        Some(&looped[..]),
        "{forms:?}"
    );
    let core = edits("R-entry-core-tested-sum-for.w");
    let want = [(8, "let j = k +% d;\n    "), (8, "j"), (11, "j")].map(|(l, t)| (l, t.to_string()));
    assert_eq!(core, vec![want.to_vec()], "{core:?}");
}

/// The test a call's result must pass is the entry fact with the result as the local, however
/// its other arguments are spelled (decision 12768: `results` held `result`), and the local is
/// named as the bind fix names one, by a name the file never spells (decision 12769: `i`, the
/// other argument, would have been shadowed).
#[test]
fn call_result_test_is_the_fact_over_the_local() {
    let src = "fn take(results: &[Int], k: usize) -> Int requires results.len() > k { results[k] }\n\npub fn idx() -> usize { 1 }\n\nfn f(results: &[Int]) -> Int {\n    take(results, idx())\n}\n\nfn main() -> Int {\n    let a = [4, 5, 6];\n    f(&a)\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "so nothing here gives `results.len > result`: bind it with `let` and test that local before the call (`let i = …;`, then `if results.len > i`)";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    let src = "fn take(s: &[Int], k: usize) -> Int requires k < s.len() { s[k] }\n\npub fn idx() -> usize { 1 }\n\nfn f(i: &[Int]) -> Int {\n    take(i, idx())\n}\n\nfn main() -> Int {\n    let a = [4, 5, 6];\n    f(&a)\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "so nothing here gives `result < i.len`: bind it with `let` and test that local before the call (`let j = …;`, then `if j < i.len`)";
    assert_eq!(out.matches(want).count(), 1, "{out}");
}

/// A struct that holds a borrow only in boxed closures marked `+ &` (`Sheet.fs:
/// Buf<Box<dyn Fn… + &>>`) counts as holding one (core.md R-Dyn clauses 3, 9): the R-Store at
/// the `&mut` parameter's exit and the R-Loan of a call handed both name that field and what to
/// write instead; an unmarked box refuses the borrow at the capture (decisions 9850, 9955, the
/// agent benchmark's `dyn-reach` probes).
#[test]
fn dyn_field_reach_names_the_boxed_closures() {
    let read = |n: &str| {
        std::fs::read_to_string(format!("{ROOT}/tests/surface/reject/{n}.weir")).expect("case")
    };
    let (code, out, err) = run(
        "main.weir",
        &read("R-surface-dyn-reach-store"),
        &["check", "--format", "short"],
    );
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "main.weir:14:9: error[R-Store]: `add1` may store a borrow of `deps` through parameter `r`, into storage that outlives the call: what `r` points to holds a borrow only in `Sheet.fs`, whose boxed closures' type is marked `+ &` and so may capture `&` copies, so a borrow of `deps` may be left there; drop the `+ &` if they capture no borrow, declare `deps` where it outlives what `r` points to (a parameter, or a local of the caller), or hand on its contents by value";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    let (code, out, err) = run(
        "main.weir",
        &read("R-surface-dyn-reach-loan"),
        &["check", "--format", "short"],
    );
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "; `r` may hold a borrow of `line` only in `Sheet.fs`, whose boxed closures' type is marked `+ &` and so may capture `&` copies, so a call handed both may have left one there: drop the `+ &` if they capture no borrow, hand `r` and a borrow of `line` to separate calls, or keep the boxed closures in storage of their own";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    // An unmarked box refuses the borrow at the capture and names the marker (R-Dyn clause 3).
    let src = read("R-surface-dyn-owned-captures-borrow");
    let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "main.weir:13:26: error[R-Dyn]: the boxed closure captures `p: &Int`, which may hold a borrow, into a `dyn` box whose type holds none (Rust's `'static` default): mark the box's type as one that may hold borrows, `Box<dyn Fn(…) + &>`";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    // Not where another field may hold the borrow, nor a type parameter not declared `owned`.
    let store = read("R-surface-dyn-reach-store");
    let noted = |src: &str| {
        let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
        let out = out + &err;
        assert!(
            code == 1 && out.contains("error[R-Store]: `add1` may store"),
            "{out}"
        );
        out.contains("whose boxed closures' type is marked")
    };
    let mixed = (store.replace("Int + &>> }", "Int + &>>, k: &Int }"))
        .replace("Buf::new() }", "Buf::new(), k: &n0 }")
        .replace(
            "usize with Alloc {\n    let r",
            "usize with Alloc {\n    let n0 = 0;\n    let r",
        );
    assert!(!noted(&mixed), "{mixed}");
    let generic = |b: &str| {
        (store.replace("struct Sheet {", &format!("struct Sheet<{b}> {{")))
            .replace("Int + &>> }", "Int + &>>, t: T }")
            .replace("impl Sheet {", &format!("impl<{b}> Sheet<T> {{"))
            .replace(
                "fn add1(r: &mut Sheet,",
                &format!("fn add1<{b}>(r: &mut Sheet<T>,"),
            )
            .replace("Buf::new() }", "Buf::new(), t: 0 }")
    };
    assert!(!noted(&generic("T")), "{}", generic("T"));
    assert!(noted(&generic("T: owned")), "{}", generic("T: owned"));
}

/// A box marked `+ &` handed where an unmarked one is expected, and the reverse, are W-Type, and
/// the message says which way the types differ and what to write (R-Dyn clause 9, decision
/// 9955): the two box types do not convert. Types differing elsewhere get neither hint.
#[test]
fn dyn_marker_mismatch_says_what_to_write() {
    let prog = |param: &str, local: &str| {
        format!(
            "fn apply(f: &Box<dyn Fn(Int) -> Int{param}>, x: Int) -> Int {{ f(x) }}
fn main() -> Int with Alloc {{
    let k = 5;
    let f: Box<dyn Fn(Int) -> Int{local}> = |y: Int| y +% k;
    let v = apply(&f, 1);
    destroy f;
    v
}}
"
        )
    };
    let check = |src: &str| {
        let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
        let out = out + &err;
        assert_eq!(code, 1, "{out}");
        out
    };
    let out = check(&prog("", " + &"));
    let want = "main.weir:5:19: error[W-Type]: expected `&Box<dyn Fn(Int) -> Int> in heap`, found `&Box<dyn Fn(Int) -> Int + &> in heap`; a box marked `+ &` may hold borrows, where the type expected holds none (R-Dyn clause 9): if the closure captures no borrow, drop `+ &` from the box's type; if it does, write `+ &` on the type expected too";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    let out = check(&prog(" + &", ""));
    let want = "main.weir:5:19: error[W-Type]: expected `&Box<dyn Fn(Int) -> Int + &> in heap`, found `&Box<dyn Fn(Int) -> Int> in heap`; an unmarked box is not one marked `+ &`, and neither converts to the other (R-Dyn clause 9): write `+ &` where the box's type is first written (the function returning it, the `let` or the field), or drop it from the type expected";
    assert_eq!(out.matches(want).count(), 1, "{out}");
    let other = prog("", "").replace("apply(&f, 1)", "apply(&f, true)");
    let out = check(&other);
    assert!(
        out.contains("error[W-Type]") && !out.contains("R-Dyn clause 9"),
        "{out}"
    );
}

/// A function lacking `Alloc` at four uses reports one `S-Cap`, at the first, saying how many
/// other uses need it, each a note naming what needs it there (a call's callee), with the one
/// row fix (surface.md §12 "One `S-Cap` per unit and capability"), in both text layouts.
#[test]
fn a_capability_missing_at_several_uses_is_one_diagnostic() {
    let src = "fn mk(n: Int) -> Int with Alloc {\n    let b = Box::new(n);\n    *b\n}\n\n\
               fn build(n: Int) -> Int {\n    let a = mk(n);\n    let b = Box::new(a);\n    \
               mk(*b) +% mk(1)\n}\n\n\
               fn main() -> Int with Alloc {\n    build(3)\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    let want = "main.weir:7:13: error[S-Cap]: no `Alloc` capability in scope, which `mk` needs; 3 other uses in `build` need `Alloc` too\n\
                main.weir:8:13: note: `Alloc` is needed here too\n\
                main.weir:9:5: note: `mk` needs `Alloc` here too\n\
                main.weir:9:15: note: `mk` needs `Alloc` here too\n\
                main.weir:6:25: help: add `Alloc` to the row of `build`\n";
    assert_eq!(out + &err, want);
    let (_, out, err) = run("main.weir", src, &["check"]);
    let want = "error[S-Cap]: no `Alloc` capability in scope, which `mk` needs
 --> main.weir:7:13
  |
7 |     let a = mk(n);
  |             ^^^^^
  = 3 other uses in `build` need `Alloc` too
note: `Alloc` is needed here too
 --> main.weir:8:13
  |
8 |     let b = Box::new(a);
  |             ^^^^^^^^^^^
note: `mk` needs `Alloc` here too
 --> main.weir:9:5
  |
9 |     mk(*b) +% mk(1)
  |     ^^^^^^
note: `mk` needs `Alloc` here too
 --> main.weir:9:15
  |
9 |     mk(*b) +% mk(1)
  |               ^^^^^
help: add `Alloc` to the row of `build`
  |
6 | fn build(n: Int) -> Int with Alloc {
  |                         +++++++++++

";
    assert_eq!(out + &err, want);
}

/// A bare op of an effect with type parameters is reported at each use, as at the base: its
/// instance is what its arguments select, `Throw<Bad>` here, so no fold names the effect's
/// default `Throw<Str>` at a use that needs another (surface.md §12 "One `S-Cap` per unit and
/// capability").
#[test]
fn a_generic_effect_op_is_reported_at_each_use_and_names_no_default() {
    let src = "enum Bad { No, Worse }\n\n\
               fn f(n: Int) -> Int {\n    if n < 0 { throw(Bad::No) };\n    \
               if n > 9 { throw(Bad::Worse) };\n    n\n}\n\n\
               fn main() -> Int {\n    0\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    let want = "main.weir:4:16: error[S-Cap]: no capability in scope provides op `throw`\n\
                main.weir:3:21: help: add `Throw` to the row of `f`\n\
                main.weir:5:16: error[S-Cap]: no capability in scope provides op `throw`\n\
                main.weir:3:21: help: add `Throw` to the row of `f`\n";
    assert_eq!(out + &err, want);
}

/// A capability serving a named region is written with it, `Alloc in r`, in the count and the
/// notes of its one `S-Cap`, apart from the ambient `Alloc` whose fix is the row's.
#[test]
fn a_region_capability_is_counted_with_its_region() {
    let src = "fn mk<r>(n: Int) -> Box<Int> in r {\n    \
               let a: Box<Int> in r = Box::new(n);\n    let b = Box::new(n);\n    \
               let c: Box<Int> in r = Box::new(*b);\n    let d = Box::new(*a);\n    \
               destroy b;\n    destroy d;\n    destroy a;\n    c\n}\n\n\
               fn main() -> Int with Alloc in heap {\n    let x: Box<Int> in heap = mk(1);\n    \
               let v = *x;\n    destroy x;\n    v\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    let want = "main.weir:2:28: error[S-Cap]: no `Alloc` capability serving region `r` in scope; 1 other use in `mk` needs `Alloc in r` too\n\
                main.weir:4:28: note: `Alloc in r` is needed here too\n\
                main.weir:3:13: error[S-Cap]: no `Alloc` capability in scope; 1 other use in `mk` needs `Alloc` too\n\
                main.weir:5:13: note: `Alloc` is needed here too\n\
                main.weir:1:35: help: add `Alloc` to the row of `mk`\n";
    assert_eq!(out + &err, want);
}

/// A missing capability that the function's `names only` bound admits through an effect's
/// parent (`{Alloc}` holds `Free`'s op, `effect Alloc : Free`) gets the row fix, not the
/// R-Residual advice for an excluded effect (surface.md §12, `bound::Effects`).
#[test]
fn missing_cap_admitted_through_a_parent_offers_the_row() {
    let src = "limit tight = names only {Alloc};\n\n\
               struct P {\n    x: Int,\n}\n\n\
               fn release(b: Box<P>) with Free {\n    destroy b\n}\n\n\
               fn hand(b: Box<P>) within tight {\n    release(b)\n}\n\n\
               fn main() -> Int {\n    0\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "main.weir:12:5: error[S-Cap]: no `Free` capability in scope, which `release` needs\n\
                main.weir:11:33: help: add `Free` to the row of `hand`\n";
    assert_eq!(out, want);
}

/// A device built-in written without `[c]` where no capability of its root effect is in scope
/// says none is, and offers the root in the row (`resolve_root`), not the advice for several.
#[test]
fn device_builtin_with_no_root_in_scope_offers_the_row() {
    let src = "use std::device::{op_cwd, sys_run};\nfn main() -> Int {\n    let r = sys_run(op_cwd());\n    0\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    let want = "main.weir:3:13: error[S-Cap]: `sys_run` needs a `Sys` capability, and none is in scope\n\
                main.weir:2:18: help: add `Sys` to the row of `main`\n";
    assert_eq!(out, want);
}

/// An effect declared twice is one S-Name: completing the second replaces the first's ops
/// (`Env::insert_effect`) and leaves another effect's op of the same name filed, so a bare
/// `op()` under that effect's capability still resolves.
#[test]
fn duplicate_effect_keeps_another_effects_same_named_op() {
    let src = "effect F { fn op() -> Int; }\n\
               effect E { fn op() -> Int; }\n\
               effect E { fn op() -> Int; }\n\
               handler H for F { fn op() { 1 } }\n\
               fn main() -> Int { with f = H { op() } }\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    assert_eq!(
        out,
        "main.weir:3:8: error[S-Name]: `E` is declared more than once\n"
    );
}

/// The root supplies `main`, not a test, a foreign effect with a `link` handler (W-Root clause
/// 6): `main` missing `Desc` gets the row fix, the test the advice to install a handler.
#[test]
fn root_supplies_main_not_a_test_a_linked_effect() {
    let case = format!("{ROOT}/tests/surface/reject/R-foreign-cap-missing.weir");
    let src = std::fs::read_to_string(case).expect("case");
    let (code, out, err) = run("main.weir", &src, &["check", "--format", "short"]);
    let out = out + &err;
    assert_eq!(code, 1, "{out}");
    for want in [
        "main.weir:28:15: error[S-Cap]: no capability in scope provides op `close`\n\
         main.weir:27:18: help: add `Desc` to the row of `main`\n",
        "main.weir:33:13: error[S-Cap]: no capability in scope provides op `close`; the root \
         supplies `closes` no `Desc`; install a handler: `with <H> { … }` (in scope: `DescSim`)\n",
    ] {
        assert!(out.contains(want), "{out}");
    }
}

/// Committed `.iface` text holding `entries`: the header `weir interface --bless` writes, a blank
/// line, then them (core.md R-Interface, decision 4494).
fn iface(entries: &str) -> String {
    format!("{}\n{entries}", weir::check::INTERFACE_HEADER)
}

/// What elaboration generated is named in messages by the construct it stands for (surface.md
/// §12, decision 4414): a `for` loop's iterator, an interpolated value, a borrowed temporary.
#[test]
fn generated_names_speak_surface() {
    let check = |src: &str| {
        let (code, out, err) = run("main.weir", src, &["check"]);
        let out = out + &err;
        assert_eq!(code, 1, "{out}");
        assert!(!out.contains("__"), "{out}");
        out
    };
    let pull = check(
        "use std::buf::{Buf};\n\
         use std::iter::{Iterator};\n\
         fn main() -> Int with Alloc, Panic {\n\
             let v: Buf<Int> = Buf::new();\n\
             for x in v.iter() { v.push(*x) };\n\
             0\n\
         }\n",
    );
    let it = "error[R-Loan]: the iterator of the `for` loop at line 5 holds the shared loan of `v` \
              that `v.iter()`\n               takes, ended by the call `v.push(*x)`";
    assert_eq!(pull.matches(it).count(), 1, "{pull}");
    // Through a borrow: a use of the moved `s` itself is W-Move alone (its R-Escape is not shown).
    let hole = check(
        "use std::string::{String, println};\n\
         fn main() -> Int with Alloc, Stdout {\n\
             let s = String::from_str(\"a\");\n\
             let r = &s;\n\
             let t = s;\n\
             println(f\"{r}\");\n\
             0\n\
         }\n",
    );
    // The hole names itself and the sink names the argument that borrows it.
    assert!(hole.contains("`r` depends on `s`"), "{hole}");
    assert!(hole.contains("argument 1 depends on `s`"), "{hole}");
    let replaced = format!("{ROOT}/tests/surface/reject/R-owner-replace-field.weir");
    let temp = check(&std::fs::read_to_string(replaced).expect("case"));
    // The types are quoted in surface syntax (decision 4531).
    assert!(
        temp.contains("expected `Pool<Node>`, found `Pool`"),
        "{temp}"
    );
}

/// A bad escape whose character after the `\` is multi-byte spans that character whole, so
/// `--format json` gives the error an end: in a string, byte string, interpolated and character
/// literal, and a Core W character literal's `\x` running into `€`.
#[test]
fn an_escape_error_ends_past_a_multibyte_character() {
    for (name, lit, (col, end)) in [
        ("main.weir", r#""a\é""#, (30, 32)),
        ("main.weir", r#"b"a\é""#, (31, 33)),
        ("main.weir", r#"f"a\é""#, (31, 33)),
        ("main.weir", r"'\é'", (28, 31)),
        ("main.w", r"'\é'", (28, 31)),
        ("main.w", r"'\x1€'", (28, 33)),
    ] {
        let src = format!("fn main() -> Int {{ let s = {lit}; 0 }}\n");
        let (code, json, err) = run(name, &src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{src}{json}{err}");
        let primary = format!("\"line\":1,\"col\":{col},\"end_line\":1,\"end_col\":{end}");
        assert!(json.contains(&primary), "{src}{json}");
    }
}

/// A string or byte string spanning lines of a CRLF source holds `\n` at each line end, as
/// rustc reads CRLF as LF, so a literal's bytes do not depend on how the checkout ends its lines;
/// a CR elsewhere is a `"…"` literal's character and a byte string's S-Parse; and `weir fmt` of
/// such a file is a fixed point that keeps that meaning.
#[test]
fn a_crlf_line_end_in_a_literal_is_a_newline() {
    let src = "use std::string::{println};\r\n\r\nconst EX: &[u8] = b\"ab\r\ncd\";\r\n\
               const SX: Str = \"ab\r\ncd\";\r\n\r\n\
               fn main() -> () with Stdout {\r\n    \
               println(f\"{EX.len()} {SX.len()}\");\r\n}\r\n";
    let (code, out, err) = run("crlf.weir", src, &["run"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with("5 5\n"), "{out}");
    let (code, once, err) = run("crlf.weir", src, &["fmt"]);
    assert_eq!(code, 0, "{err}");
    let (code, twice, err) = run("crlf.weir", &once, &["fmt"]);
    assert_eq!((code, twice.as_str()), (0, once.as_str()), "{err}");
    let (code, out, err) = run("crlf.weir", &once, &["run"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with("5 5\n"), "{out}");
    let bare = "fn main() -> usize { let s = \"a\rb\"; let b = b\"a\rb\"; s.len() + b.len() }\n";
    let (code, _, err) = run("bare_cr.weir", bare, &["check", "--format", "short"]);
    assert_eq!(code, 1);
    assert!(
        err.starts_with(
            "bare_cr.weir:1:48: error[S-Parse]: a byte string holds printable ASCII only: \
             write the control character U+000D as `\\x0d`"
        ),
        "{err}"
    );
    let text = "fn main() -> usize { \"a\rb\".len() }\n";
    let (code, out, err) = run("text_cr.weir", text, &["run"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with("outcome: value 3\n"), "{out}");
}

/// A local named `par` read as `par[…]` fails to parse as the `par` expression it starts: the
/// S-Parse, where the parse failed, carries a note at `par` saying the local needs another name
/// (the agent benchmark's grep-t1, r10817: `par-name.weir`); an error later in a `par`
/// expression carries none.
#[test]
fn par_as_a_local_name_notes_the_keyword() {
    let rename = "a local named `par` needs another name";
    for (src, primary) in [
        (
            "fn first(xs: &[Int]) -> Int with Panic { xs[0] }\n\
             fn main() -> Int with Panic {\n    \
                 let par: [Int; 2] = [3, 4];\n    \
                 first(&par[..])\n\
             }\n",
            "\"line\":4,\"col\":16",
        ),
        (
            "fn main() -> Int {\n    let par: Int = 2;\n    par[1] + 1\n}\n",
            "\"line\":3,\"col\":9",
        ),
    ] {
        let (code, json, err) = run("main.weir", src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{src}{err}");
        let (head, notes) = json.split_once("\"notes\"").expect("a diagnostic");
        assert!(head.contains("S-Parse") && head.contains(primary), "{json}");
        assert!(notes.contains(rename), "{json}");
    }
    let src = "fn main() -> Int {\n    par[c] i in 1..4 { }\n    0\n}\n";
    let (code, json, err) = run("main.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    assert!(json.contains("S-Parse") && !json.contains(rename), "{json}");
}

/// R-Canon at a bound on an associated type (`where I::Item: Display`) instantiated at a borrow
/// prints the type as written, `I::Item`, never its hidden parameter, and names the bound on
/// the referent (the agent benchmark's bag-t2, r10817: `canon-ref.weir`); with that bound
/// written, the program checks.
#[test]
fn canon_on_an_associated_borrow_names_the_referent_bound() {
    let src = "use std::buf::{Buf};\n\
               use std::iter::{Iterator};\n\
               use std::string::{Display, print, println};\n\
               fn show<I: Iterator>(it: I) with Stdout, I::E where I::Item: Display {\n    \
                   for x in it { print(&x) };\n    \
                   println(&\"\")\n\
               }\n\
               fn main() with Alloc, Stdout {\n    \
                   let v: Buf<Int> = Buf::new();\n    \
                   v.push(1);\n    \
                   show(v.iter());\n    \
                   destroy v;\n\
               }\n";
    let (code, json, err) = run("main.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        json.contains("\"code\":\"R-Canon\"")
            && json.contains("serves `I::Item: canon(Display)` of `show`")
            && json.contains("bound its referent instead, `I: Iterator<Item = &T>, T: Display`")
            && !json.contains("I__Item"),
        "{json}"
    );
    let fixed = src
        .replace(
            "fn show<I: Iterator>",
            "fn show<I: Iterator<Item = &T>, T: Display>",
        )
        .replace(" where I::Item: Display", "")
        .replace("print(&x)", "print(x)");
    let (code, _, err) = run("main.weir", &fixed, &["check"]);
    assert_eq!(code, 0, "{fixed}{err}");
}

/// The suggestions and notes this round's message fixes add, by `--format json` (backlog L36
/// items 2, 6, 18, 19, 21, 22; tests/fixes.rs applies each): per program, each text with the
/// number of times the output holds it.
#[test]
fn message_fixes_name_what_to_write() {
    let owned = |b: &str| format!("\"title\":\"declare `{b}`: no value of `T` holds a borrow\"");
    let cases = [
        (
            "an iterator writing its position after borrowing an item: R-Escape",
            "use std::buf::{Buf};\n\
             use std::iter::{Iterator};\n\
             struct Node<T> { val: T, next: Option<usize> }\n\
             struct Iter<T>: forget { nodes: &Buf<Node<T>>, cur: Option<usize> }\n\
             impl<T> Iterator for Iter<T> {\n    \
                 type Item = &T;\n    \
                 fn next(&mut self) -> Option<&T> {\n        \
                     let nodes = self.nodes;\n        \
                     let Some(i) = self.cur else { return None };\n        \
                     if i < nodes.len() { let v = &nodes[i].val; self.cur = nodes[i].next; Some(v) } else { None }\n    \
                 }\n\
             }\n\
             fn main() -> Int { 0 }\n",
            vec![(owned("T: owned"), 1), ("\"code\":\"R-Escape\"".into(), 1)],
        ),
        (
            "a list putting its old head behind the new one: R-Loan",
            "struct Node<T> { val: T, next: Option<Box<Node<T>>> }\n\
             struct List<T> { head: Option<Box<Node<T>>> }\n\
             impl<T: drops {Alloc}> List<T> {\n    \
                 fn push(&mut self, v: T) with Alloc {\n        \
                     let old = replace(&mut self.head, None);\n        \
                     let _ = replace(&mut self.head, Some(Box::new(Node { val: v, next: old })));\n    \
                 }\n\
             }\n\
             fn main() -> Int { 0 }\n",
            vec![(owned("T: drops {Alloc} + owned"), 1), ("\"code\":\"R-Loan\"".into(), 1)],
        ),
        (
            "`.len()` on a `String` and on a `&String`, whose dereference reaches no built-in",
            "use std::string::{String};\n\
             fn f(s: &String) -> usize { s.len() }\n\
             fn main() -> usize with Alloc { let s = String::new(); let n = s.len(); destroy s; n }\n",
            vec![
                ("which `String` does not implement".into(), 2),
                ("\"title\":\"write `byte_len`, the type's own method whose name holds `len`\"".into(), 2),
                ("\"new_text\":\"byte_len\"".into(), 2),
            ],
        ),
        (
            "`.len()` on a type parameter: the plain message",
            "fn f<T>(x: &T) -> usize { x.len() }\nfn main() -> usize { 0 }\n",
            vec![
                ("\"message\":\"no `std::iter::ExactSizeIterator<T>` capability in scope\"".into(), 1),
                ("\"fixes\":[]".into(), 1),
            ],
        ),
        (
            "`.len()` beside a receiverless `from_len`: no method to offer",
            "struct W: copy { n: usize }\n\
             impl W { fn from_len(n: usize) -> W { W { n: n } } }\n\
             fn main() -> usize { let w = W::from_len(3); w.len() }\n",
            vec![
                ("which `W` does not implement".into(), 1),
                ("\"fixes\":[]".into(), 1),
            ],
        ),
        (
            "an unsuffixed literal at a receiverless trait method",
            "trait From<S> { fn from(s: S) -> Self; }\n\
             struct Duration: copy { ns: u64 }\n\
             impl From<u64> for Duration { fn from(s: u64) -> Duration { Duration { ns: s } } }\n\
             fn main() -> u64 { let d = Duration::from(1000); d.ns }\n",
            vec![
                ("\"title\":\"the literal `1000` has no type here: suffix it, `1000u64`\"".into(), 1),
                ("\"new_text\":\"u64\"".into(), 1),
                ("\"line\":4,\"col\":47,\"end_line\":4,\"end_col\":47".into(), 1),
            ],
        ),
        (
            "a struct hiding a variant, beside an enum without one",
            "struct Var { val: Int }\n\
             enum Expr: copy { Var(Int), Lit(Int) }\n\
             enum Op: copy { Add }\n\
             fn ev(e: Expr) -> Int { match e { Expr::Var(l) => l, Lit(n) => n } }\n\
             fn main() -> Int { ev(Var(1)) }\n",
            vec![
                ("unknown function `Var`: struct `Var` hides the variant of `Expr` written `Expr::Var`".into(), 1),
                ("\"new_text\":\"Expr::Var\"".into(), 1),
            ],
        ),
        (
            "a struct hiding the variants of two enums: the plain message",
            "struct Var { val: Int }\n\
             enum Expr: copy { Var(Int), Lit(Int) }\n\
             enum Term: copy { Var(Int) }\n\
             fn ev(e: Expr) -> Int { match e { Expr::Var(l) => l, Lit(n) => n } }\n\
             fn main() -> Int { ev(Var(1)) }\n",
            vec![
                ("\"message\":\"unknown function `Var`\"".into(), 1),
                ("\"fixes\":[]".into(), 1),
            ],
        ),
        (
            "a user type's own method of near name: one with a receiver, private in this file",
            "struct Bag { n: usize }\n\
             impl Bag {\n    \
                 fn a_len() -> usize { 0 }\n    \
                 fn byte_len(&self) -> usize { self.n }\n\
             }\n\
             fn f(b: &Bag) -> usize { b.len() }\n\
             fn main() -> usize { Bag::a_len() }\n",
            vec![
                ("which `Bag` does not implement".into(), 1),
                ("\"new_text\":\"byte_len\"".into(), 1),
            ],
        ),
        (
            "a std type whose only method of near name is private (`Components::len_before_body`)",
            "use std::path::{Path};\n\
             fn main() -> usize { let c = Path::new(\"a/b\").components(); c.len() }\n",
            vec![
                ("does not implement".into(), 1),
                ("\"fixes\":[]".into(), 1),
            ],
        ),
        (
            "a literal whose type another argument fixed: no suffix",
            "trait Scale<S> { fn scale(s: S, k: S) -> Self; }\n\
             struct Duration: copy { ns: u64 }\n\
             impl Scale<u64> for Duration { fn scale(s: u64, k: u64) -> Duration { Duration { ns: s *% k } } }\n\
             fn main() -> u64 { let d = Duration::scale(1000, 3u32); d.ns }\n",
            vec![("has no type here".into(), 0)],
        ),
        (
            "an impl of the trait exists, an untyped literal is the fault: no \"does not implement\"",
            "trait Scale<S> { fn scale(&self, s: S) -> Self; }\n\
             struct D: copy { v: u64 }\n\
             impl Scale<u32> for D { fn scale(&self, s: u32) -> D { D { v: 0 } } }\n\
             fn main() -> u64 { let d = D { v: 1 }; let e = d.scale(3); e.v }\n",
            vec![
                ("does not implement".into(), 0),
                ("suffix it, `3u32`".into(), 1),
            ],
        ),
        (
            "an impl of the trait exists, an argument's type is the fault: no note, no fix",
            "trait Scale<S> { fn scale(&self, s: S) -> Self; }\n\
             struct D: copy { v: u64 }\n\
             impl Scale<u32> for D { fn scale(&self, s: u32) -> D { D { v: 0 } } }\n\
             fn main() -> u64 { let d = D { v: 1 }; let k: u64 = 3; let e = d.scale(k); e.v }\n",
            vec![
                ("does not implement".into(), 0),
                ("\"fixes\":[]".into(), 1),
            ],
        ),
        (
            "a literal the one impl's type cannot hold: no suffix",
            "trait From<S> { fn from(s: S) -> Self; }\n\
             struct Small: copy { v: u8 }\n\
             impl From<u8> for Small { fn from(s: u8) -> Small { Small { v: s } } }\n\
             fn main() -> u8 { let d = Small::from(1000); d.v }\n",
            vec![("has no type here".into(), 0)],
        ),
        (
            "a list over two parameters: `owned` only where one parameter is meant",
            "struct Node<T> { val: T, next: Option<Box<Node<T>>> }\n\
             struct List<K, T> { key: K, head: Option<Box<Node<T>>> }\n\
             impl<K, T: drops {Alloc}> List<K, T> {\n    \
                 fn push(&mut self, v: T) with Alloc {\n        \
                     let old = replace(&mut self.head, None);\n        \
                     let _ = replace(&mut self.head, Some(Box::new(Node { val: v, next: old })));\n    \
                 }\n\
             }\n\
             fn main() -> Int { 0 }\n",
            vec![
                (owned("T: drops {Alloc} + owned"), 1),
                ("declare `K".into(), 0),
            ],
        ),
        (
            "a hidden variant of an enum imported under an alias",
            "use std::btree::{Bound as B};\n\
             struct Included: copy { n: Int }\n\
             fn lo(b: B<Int>) -> Int { match b { B::Included(n) => n, _ => 0 } }\n\
             fn main() -> Int { lo(Included(1)) }\n",
            vec![("\"new_text\":\"B::Included\"".into(), 1)],
        ),
        (
            "a near-name method taking another argument: no fix",
            "struct P: copy { x: Int }\n\
             impl P { fn byte_len(&self, extra: Int) -> usize { 0 } }\n\
             fn main() -> usize { let p = P { x: 1 }; p.len() }\n",
            vec![
                ("does not implement".into(), 1),
                ("\"fixes\":[]".into(), 1),
            ],
        ),
        (
            "R-Canon's referent bound takes a name the function does not use",
            "use std::buf::{Buf};\n\
             use std::iter::{Iterator};\n\
             use std::string::{Display, print, println};\n\
             fn show<T: copy, I: Iterator>(t: T, it: I) -> T with Stdout, I::E where I::Item: Display {\n    \
                 for x in it { print(&x) };\n    \
                 println(&\"\");\n    \
                 t\n\
             }\n\
             fn main() -> Int with Alloc, Stdout {\n    \
                 let v: Buf<Int> = Buf::new();\n    \
                 let r = show(5, v.iter());\n    \
                 destroy v;\n    \
                 r\n\
             }\n",
            vec![("`I: Iterator<Item = &U>, U: Display`".into(), 1)],
        ),
    ];
    for (what, src, holds) in cases {
        let (code, json, err) = run("main.weir", src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{what}: {err}");
        for (text, n) in holds {
            assert_eq!(
                json.matches(text.as_str()).count(),
                n,
                "{what}: {text}\n{json}"
            );
        }
    }
}

/// A slice pattern at a type it cannot take apart names the form that does (surface.md §4.2): a
/// closure's parameter of unknown type its annotation, a `Buf` the view `match &v[..]`; a
/// scrutinee already in error adds no message of its own.
#[test]
fn slice_pattern_refusals_name_the_form_that_matches() {
    let cases = [
        (
            "a closure's parameter",
            "fn main() -> u32 {\n    let f = |w| match w {\n        [x, ..] => 1u32,\n        _ => 0,\n    };\n    0\n}\n",
            "a closure's parameter `|w: &[u8]|`",
        ),
        (
            "a `Buf`",
            "use std::buf::{Buf};\nfn f(v: Buf<u32>) -> u32 {\n    match v {\n        [x, ..] => 1,\n        _ => 0,\n    }\n}\nfn main() -> u32 { 0 }\n",
            "match a view of it, `match &v[..]",
        ),
        (
            "a struct, whose message names no view",
            "struct P {\n    x: u32,\n}\nfn f(p: P) -> u32 {\n    match p {\n        [x, ..] => 1,\n        _ => 0,\n    }\n}\nfn main() -> u32 { 0 }\n",
            "\"message\":\"a slice pattern where `P` is matched\"",
        ),
    ];
    for (what, src, text) in cases {
        let (code, json, err) = run("main.weir", src, &["check", "--format", "json"]);
        assert_eq!(code, 1, "{what}: {err}");
        assert_eq!(
            json.matches("\"code\":\"S-Type\"").count(),
            1,
            "{what}\n{json}"
        );
        assert_eq!(json.matches(text).count(), 1, "{what}: {text}\n{json}");
    }
    let src =
        "fn main() -> u32 {\n    match nope {\n        [x, ..] => 1,\n        _ => 0,\n    }\n}\n";
    let (code, json, err) = run("main.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(json.matches("\"code\":\"S-Name\"").count(), 1, "{json}");
    assert_eq!(json.matches("\"code\":\"S-Type\"").count(), 0, "{json}");
}

/// An `f"…"` literal's diagnostics are each once, where the source has them (surface.md §5,
/// decisions 4042, 10449): a missing `Alloc` at explicit materialization beside a hole's
/// unknown name, with another hole's own missing `Alloc` its note,
/// the function's other use (surface.md §12 "One `S-Cap` per unit and capability"); a hole
/// without `Display` after another hole at that hole; a moved value a hole borrows named by the
/// hole, the text after it adding no report of its own.
#[test]
fn interpolated_literal_reports_each_error_once_where_written() {
    let check = |src: &str| {
        let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{out}{err}");
        errors_only(&(out + &err))
    };
    let no_alloc = check(
        "use std::string::{String, Display};\n\
         fn mk() -> Int with Alloc {\n\
             let b = Box::new(3);\n\
             *b\n\
         }\n\
         fn label(n: Int) -> usize {\n\
             let s = String::from_fmt(f\"n = {zz}, twice {mk()}\");\n\
             let k = s.byte_len();\n\
             destroy s;\n\
             k\n\
         }\n\
         fn main() -> usize with Alloc {\n\
             label(3)\n\
         }\n",
    );
    let errors: Vec<&str> = no_alloc.lines().filter(|l| l.contains("error[")).collect();
    assert_eq!(
        errors,
        [
            "main.weir:7:33: error[S-Name]: `zz` is not in scope",
            "main.weir:7:9: error[S-Cap]: no `Alloc` capability in scope, which `String::from_fmt` needs; 1 other use in `label` needs `Alloc` too",
        ],
        "{no_alloc}"
    );
    assert!(
        no_alloc.contains("main.weir:7:45: note: `mk` needs `Alloc` here too"),
        "{no_alloc}"
    );
    let second_hole = check(
        "use std::string::{String, Display};\n\
         struct Point: copy { x: Int }\n\
         fn main() -> Int {\n\
             let a = 1;\n\
             let p = Point { x: 2 };\n\
             let _f = f\"{a}{p}\";\n\
             0\n\
         }\n",
    );
    assert_eq!(
        second_hole,
        "main.weir:6:16: error[R-Canon]: no canonical handler of `Display<Point>` serves `B: canon(Display)` of `std::string::formatted_then`\n\
         main.weir:6:16: help: `Display` has no derive: write `impl Display for Point { fn fmt(&self) with Fmt { … } }` beside `Point`'s declaration, with `use std::string::{Display, Fmt};`\n",
    );
    let moved = check(
        "use std::string::{String, println};\n\
         fn main() -> Int with Alloc, Stdout {\n\
             let s = String::from_str(\"a\");\n\
             let r = &s;\n\
             let t = s;\n\
             println(f\"a{r}\");\n\
             0\n\
         }\n",
    );
    let errors: Vec<&str> = moved.lines().filter(|l| l.contains("error[")).collect();
    assert_eq!(
        errors,
        [
            "main.weir:6:13: error[R-Escape]: `r` depends on `s`, which has been moved or destroyed",
            "main.weir:6:13: error[R-Escape]: the interpolated value `r` depends on `s`, which has been moved or destroyed",
            "main.weir:6:13: error[R-Escape]: the temporary holding `r` depends on `s`, which has been moved or destroyed",
            "main.weir:6:1: error[R-Escape]: argument 1 depends on `s`, which has been moved or destroyed",
        ],
        "{moved}"
    );
}

/// The attributes written on an associated row (`F::E portable cross`) bind each capability a
/// copy at a row puts in its place, once each, beside its effect's declared default
/// (`rows::expand_caps`, decision 10565): `Log`, with no default, gets both, and `Note`, whose
/// default says both already, gets neither again. A surface case cannot see this: the verdict is
/// the same with an attribute missing or doubled.
#[test]
fn assoc_row_bound_binds_each_row_capability_once() {
    let src = "effect Log {\n    fn log(n: Int);\n}\n\
         effect Note default portable cross {\n    fn note(n: Int);\n}\n\
         handler Count(n: Atomic<Int>): shared for Log {\n\
             fn log(n: Int) {\n        let _ = self.n.fetch_add(n, SeqCst);\n    }\n}\n\
         handler Mark(n: Atomic<Int>): shared for Note {\n\
             fn note(n: Int) {\n        let _ = self.n.fetch_add(n, SeqCst);\n    }\n}\n\
         fn app<F: Fn() -> Int>(f: F) -> Int with F::E portable cross {\n    f.call()\n}\n\
         fn main() -> Int {\n\
             let r = 0;\n\
             with Count(atomic(0)) {\n\
                 with Mark(atomic(0)) {\n\
                     r = app(|| {\n                log(1);\n                note(2);\n                41\n            })\n\
                 }\n\
             };\n\
             r\n\
         }\n";
    let (code, out, err) = run("main.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}{err}");
    let copy: Vec<&str> = out
        .lines()
        .filter(|l| l.starts_with("fn app__row_"))
        .collect();
    assert_eq!(
        copy,
        [
            "fn app__row_2_3Log_4Note<F: canon(Fn0__std__fun__row_Log_Note<Int>)>[__row_F__Log: Log portable cross, __row_F__Note: Note portable cross](f: F) -> Int {"
        ],
        "{out}"
    );
}

/// An integer literal receiver settles to its default type only for a method that type has
/// (decision 10490): `reverse_bits` is `u8`'s and not `Int`'s, so `x` stays a literal and the
/// message names it, not `Int`.
#[test]
fn literal_receiver_keeps_its_type_for_a_method_its_default_lacks() {
    let src = "fn main() -> Int {\n\
         let x = 7;\n\
         let a = x.reverse_bits();\n\
         let y: u8 = x;\n\
         0\n\
         }\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert_eq!(
        out + &err,
        "main.weir:3:11: error[S-Name]: unknown method `reverse_bits` on an integer literal\n"
    );
}

/// A hole's format specification reports where it is written (surface.md §2, §5, decision
/// 10600): a refused form (`#?`, `.*`) is `S-Parse` at the form, naming what to write; a `:`
/// followed by no whole spec is `S-Parse` at the `:`, naming the grammar, and a hole whose
/// expression is followed by anything else names only the `}`; a type that cannot
/// honour the spec is `R-Canon` at the hole, naming the trait its view needs (`FmtInt` for a
/// radix on a `Str`, `Debug` for `?`), then at the calls that hold the view.
#[test]
fn format_specification_diagnostics_are_pinned() {
    let check = |src: &str| {
        let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{out}{err}");
        errors_only(&(out + &err))
    };
    let parse_src = "use std::string::{String};\n\
         fn main() -> Int {\n\
         \x20   let a = 1;\n\
         \x20   let _f = f\"{a:#?} {a:8.*}\";\n\
         \x20   let _g = f\"<{a:>4 }>\";\n\
         \x20   let _h = f\"{a b}\";\n\
         \x20   0\n\
         }\n";
    let parse = check(parse_src);
    assert_eq!(
        parse.lines().collect::<Vec<_>>(),
        [
            "main.weir:4:19: error[S-Parse]: `#?` (pretty `Debug`) is not in Weir: write `?`",
            "main.weir:4:27: error[S-Parse]: a precision taken from an argument (`.*`) is not in Weir: a hole holds one expression, so write the precision as a number",
            "main.weir:5:19: error[S-Parse]: expected `}` closing the interpolated expression, or a `:` and a format specification running to it, Rust's `[[fill]align][sign]['#']['0'][width]['.'precision]type`, found `:`",
            "main.weir:6:19: error[S-Parse]: expected `}` closing the interpolated expression, found `b`",
        ],
        "{parse}"
    );
    // A refusal spans its form: `.*`, two columns.
    let (_, json, _) = run("main.weir", parse_src, &["check", "--format", "json"]);
    assert!(
        json.contains(r#""line":4,"col":27,"end_line":4,"end_col":29"#),
        "{json}"
    );
    let missing = check(
        "use std::string::{String};\n\
         struct Point: copy { x: Int }\n\
         fn main() -> Int {\n\
         \x20   let a = 1;\n\
         \x20   let s = \"ab\";\n\
         \x20   let p = Point { x: 2 };\n\
         \x20   let _g = f\"{a:04}{s:x}\";\n\
         \x20   let _h = f\"[{p:>5?}]\";\n\
         \x20   0\n\
         }\n",
    );
    assert_eq!(
        missing.lines().collect::<Vec<_>>(),
        [
            "main.weir:7:23: error[R-Canon]: no canonical handler of `std::string::FmtInt<Str>` serves `T: canon(std::string::FmtInt)` of `std::string::int_fmt`",
            "main.weir:7:23: error[R-Canon]: no canonical handler of `std::string::Display<std::string::IntFmt<Str>>` serves `B: canon(std::string::Display)` of `std::string::formatted_then`: `canon std::string::Display<std::string::IntFmt<T>>` matches it at `T = Str`, and no canonical handler of `std::string::FmtInt<Str>` serves `T: canon(std::string::FmtInt)` of `canon std::string::Display<std::string::IntFmt<T>>`",
            "main.weir:8:18: error[R-Canon]: no canonical handler of `std::debug::Debug<Point>` serves `T: canon(std::debug::Debug)` of `std::debug::debugged`",
            "main.weir:8:18: help: write `impl Debug for Point = DeriveDebug;` beside `Point`'s declaration, with `use std::debug::{Debug, DeriveDebug};`",
            "main.weir:8:18: error[R-Canon]: no canonical handler of `std::string::Display<std::debug::Debugged<Point>>` serves `T: canon(std::string::Display)` of `std::string::padded`: `canon std::string::Display<std::debug::Debugged<T>>` matches it at `T = Point`, and no canonical handler of `std::debug::Debug<Point>` serves `T: canon(std::debug::Debug)` of `canon std::string::Display<std::debug::Debugged<T>>`",
            "main.weir:8:18: error[R-Canon]: no canonical handler of `std::string::Display<std::string::Padded<std::debug::Debugged<Point>>>` serves `B: canon(std::string::Display)` of `std::string::formatted`: `canon std::string::Display<std::string::Padded<T>>` matches it at `T = std::debug::Debugged<Point>`, and no canonical handler of `std::string::Display<std::debug::Debugged<Point>>` serves `T: canon(std::string::Display)` of `canon std::string::Display<std::string::Padded<T>>`: `canon std::string::Display<std::debug::Debugged<T>>` matches it at `T = Point`, and no canonical handler of `std::debug::Debug<Point>` serves `T: canon(std::debug::Debug)` of `canon std::string::Display<std::debug::Debugged<T>>`",
        ],
        "{missing}"
    );
    // A moved value a spec'd hole borrows is named by the hole's expression, in the view and in
    // the literal's call alike (`Made::View`).
    let moved = check(
        "use std::string::{String, println};\n\
         fn main() -> Int with Alloc, Stdout {\n\
         \x20   let o = String::from_str(\"a\");\n\
         \x20   let r = &o;\n\
         \x20   let t = o;\n\
         \x20   println(f\"a{r:>3}\");\n\
         \x20   0\n\
         }\n",
    );
    assert_eq!(
        moved
            .lines()
            .filter(|l| l.contains("error["))
            .collect::<Vec<_>>(),
        [
            "main.weir:6:17: error[R-Escape]: `r` depends on `o`, which has been moved or destroyed",
            "main.weir:6:17: error[R-Escape]: the interpolated value `r` depends on `o`, which has been moved or destroyed",
            "main.weir:6:17: error[R-Escape]: the temporary holding `r:>3` depends on `o`, which has been moved or destroyed",
            "main.weir:6:17: error[R-Escape]: the interpolated value `r` depends on `o`, which has been moved or destroyed",
            "main.weir:6:17: error[R-Escape]: the temporary holding `r` depends on `o`, which has been moved or destroyed",
            "main.weir:6:5: error[R-Escape]: argument 1 depends on `o`, which has been moved or destroyed",
        ],
        "{moved}"
    );
}

/// A scratch package directory: `weir.pkg` holding `manifest`, and `files` (name, text) beside it.
fn package(manifest: &str, files: &[(&str, &str)]) -> Scratch {
    let dir = Scratch::new("pkg");
    std::fs::write(dir.join("weir.pkg"), manifest).expect("write manifest");
    for (file, text) in files {
        std::fs::write(dir.join(file), text).expect("write file");
    }
    dir
}

/// `weir <args> main.w` in `dir`: (exit code, stdout, stderr).
fn in_package(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let mut all = args.to_vec();
    all.push("main.w");
    weir_in(dir, &all)
}

const PKG_MAIN: &str = "pub fn id(x: Int) -> Int { x }\nfn main() -> Int { id(1) }\n";

/// `weir check` on the committed fixture `tests/cli/pkg/lib` (its `main.iface` is the blessed
/// interface) passes.
#[test]
fn package_fixture_passes_its_committed_interface() {
    let lib = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cli/pkg/lib");
    let (code, _, err) = in_package(&lib, &["check"]);
    assert_eq!(code, 0, "{err}");
}

#[test]
fn package_interface_is_checked_and_blessed() {
    let dir = package("package lib\n", &[("main.w", PKG_MAIN)]);
    // No `main.iface` yet: the `pub` item has no committed interface.
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[R-Interface]"), "{err}");
    // Blessing writes it from the program, and then `check` passes.
    let (code, _, err) = in_package(dir.path(), &["interface", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 0, "{err}");
    // A stale line in the committed interface is an R-Interface diagnostic.
    let iface = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
    std::fs::write(dir.join("main.iface"), iface.replace("id", "ident")).expect("write iface");
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[R-Interface]"), "{err}");
}

/// A `pub const`'s value is in its file's interface (systems.md §12.3): blessing writes it, and
/// a changed value is one R-Interface at the `const`, as a changed signature is one at its
/// `fn`; neither header is reported again as a removed item (decision 473).
#[test]
fn package_interface_checks_pub_const_values() {
    let src = "pub const LIMIT: Int = 3;\npub fn id(x: Int) -> Int { x }\nfn main() -> Int { id(LIMIT) }\n\
               pub const KEYS: Array[2] u8 = [0u8, 255u8];\n";
    let dir = package("package lib\n", &[("main.w", src)]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let iface = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
    assert!(iface.contains("pub const LIMIT: Int = 3\n"), "{iface}");
    assert!(
        iface.contains("pub const KEYS: Array[2] u8 = [0, 255]\n"),
        "{iface}"
    );
    let two = src.replace("id(x: Int)", "id(x: Int, y: Int)");
    for (edited, want) in [
        (
            src.replace("= 3;", "= 4;"),
            "main.w:1:1: error[R-Interface]: ",
        ),
        (
            two.replace("id(LIMIT)", "id(LIMIT, 1)"),
            "main.w:2:1: error[R-Interface]: ",
        ),
    ] {
        std::fs::write(dir.join("main.w"), &edited).expect("write main.w");
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{err}");
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(err.contains(want), "{err}");
    }
}

/// A `pub fn` with no entry in its file's committed `.iface` (unpublished) whose caller fails
/// one of its `pub` defaults: the R-Bound is the function's, at the capability parameter,
/// declaring the default at its widest (the opt-in); a caller failing a bound the function
/// writes keeps it at the call (R-Interface, `Diag::relocate`), and `--format json` offers the
/// declaration as a fix.
#[test]
fn package_unpublished_pub_default_failure_is_the_functions() {
    let src = "handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }\n\
               pub fn idx[io: Io]() -> Unit { io.readable() }\n\
               pub fn fixed[io: Io any]() -> Unit { io.readable() }\n\
               fn main() -> Unit { with io = Hop { idx[io](); fixed[io]() } }\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[R-Bound]").count(), 2, "{err}");
    assert!(
        err.contains(
            "main.w:2:12: error[R-Bound]: `idx` is `pub` with no entry in `main.iface` yet, and its undeclared `io: any` takes the `pub` default, which its callers did not need while it was private: declare `io: Io migrates`"
        ),
        "{err}"
    );
    assert!(err.contains("main.w:4:54: error[R-Bound]: "), "{err}");
    let (code, out, err) = in_package(dir.path(), &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        out.contains("\"title\":\"declare `io: Io migrates` for `io: Io`\""),
        "{out}"
    );
}

/// Each R-Bound at a call cites only the constraints requiring its component (a `shared` one
/// also `portable`'s), so an unpublished function's `pub` default failure moves to the
/// function exactly when no constraint requires it (decision 1540). `idx`'s inferred `portable`
/// (which its `pub` signature must declare) is not why `io: any` fails, so that failure is
/// still `idx`'s; `g`'s failure of `shared`, which `sh` requires, stays at the call though
/// `g`'s `any` constraint carries `idx`'s relocation.
#[test]
fn package_relocated_default_failure_cites_its_own_constraints() {
    let src = "handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }\n\
               fn keep[q: Io portable]() -> Unit { () }\n\
               pub fn idx[io: Io]() -> Unit { keep[io](); io.readable() }\n\
               fn main() -> Unit { with io = Hop { idx[io]() } }\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:3:12: error[R-Bound]: `idx` is `pub` with no entry in `main.iface` yet, and its undeclared `io: any` takes the `pub` default"),
        "{err}"
    );
    assert!(!err.contains("`io: any` required"), "{err}");

    let src = "handler Hop(mut n: Int) for Io strict { once readable() cont k { self.n = 1; migrate(); resume k(()) } }\n\
               pub fn idx[io: Io]() -> Unit { io.readable() }\n\
               fn sh[q: Io shared]() -> Unit { () }\n\
               fn g[c: Io]() -> Unit { sh[c](); idx[c]() }\n\
               fn main() -> Unit { with io = Hop(0) { g[io]() } }\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "main.w:2:12: error[R-Bound]: `idx` is `pub` with no entry in `main.iface` yet"
        ),
        "{err}"
    );
    assert!(
        err.contains("main.w:5:42: error[R-Bound]: the `Io` capability supplied for `c` does not satisfy `g`'s bound: its token may not change threads") && err.contains("`c: shared` required"),
        "{err}"
    );
}

/// A `pub fn` whose signature says nothing of its `Panic` publishes whether it must halt
/// (R-Bound clause 4, R-Interface): `--bless` writes it where the body holds a linear value
/// across the panic and nowhere else, a caller reads it from the entry, an entry asking for
/// more than the body needs is accepted and `--check` reports it narrowable, and a body that
/// comes to need it exceeds its entry. An entry may not contradict a kind the signature writes.
#[test]
fn package_publishes_whether_a_panic_must_halt() {
    let base = "handler CatchPanic for Panic { raise panic(m: Str) { event(\"caught\"); 0 } }\n\
                struct Tx: linear {}\n\
                pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic(\"oob\") } else { i } }\n\
                pub fn held[p: Panic](i: Int) -> Int { let t = Tx {}; let v = idx[p](i); discard t; v }\n";
    let main =
        |f: &str| format!("{base}fn main() -> Int {{ with cp = CatchPanic {{ {f}[cp](1) }} }}\n");
    let dir = package("package lib\n", &[("main.w", &main("idx"))]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let raises = "pub fn idx[p: Panic](i: Int) -> Int\n  bound p: Panic any\n  aborts: p.panic\n  scheduling point: p not quiet\n";
    let halts = |f: &str| {
        format!(
            "pub fn {f}[p: Panic](i: Int) -> Int\n  bound p: Panic {{ panic: terminal }} any\n  scheduling point: p not quiet\n"
        )
    };
    let committed = std::fs::read_to_string(dir.join("main.iface")).expect("blessed");
    assert_eq!(committed, iface(&format!("{}\n{raises}", halts("held"))));
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");

    std::fs::write(dir.join("main.w"), main("held")).expect("write main.w");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:5:48: error[R-Bound]: the `Panic` capability supplied for `p` does not satisfy `held`'s bound: it supplies `panic: raise`; `p.panic: terminal`, as its interface says; install a `terminal` handler around the call (`PanicIsFatal`)"),
        "{err}"
    );

    let both = iface(&format!("{}\n{}", halts("held"), halts("idx")));
    std::fs::write(dir.join("main.iface"), &both).expect("write main.iface");
    std::fs::write(
        dir.join("main.w"),
        format!("{base}fn main() -> Int {{ 0 }}\n"),
    )
    .expect("write");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");

    let checked = ["interface", "--check", "main.iface"];
    let (_, out, err) = in_package(dir.path(), &checked);
    assert!(
        out.contains("narrowable") && out.contains("idx") && !out.contains("held"),
        "{out}{err}"
    );

    let neither = committed.replace(" { panic: terminal }", "");
    let neither = neither.replacen("any\n", "any\n  aborts: p.panic\n", 1);
    std::fs::write(dir.join("main.iface"), neither).expect("write main.iface");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains(
            "main.w:4:1: error[R-Interface]: `held`'s body exceeds its declaration in `main.iface`"
        ),
        "{err}"
    );

    for (kind, entry) in [("terminal", ""), ("raise", " { panic: terminal }")] {
        let src = format!(
            "pub fn f[p: Panic {{panic: {kind}}}](i: Int) -> Int {{ if i > 9 {{ p.panic(\"x\") }} else {{ i }} }}\n"
        );
        let text = format!(
            "pub fn f[p: Panic](i: Int) -> Int\n  bound p: Panic{entry} any\n  scheduling point: p not quiet\n"
        );
        let dir = package(
            "package lib\n",
            &[("main.w", &src), ("main.iface", &iface(&text))],
        );
        let (code, _, err) = in_package(dir.path(), &["check", "--lib", "--format", "short"]);
        assert_eq!(code, 1, "{kind}: {err}");
        assert!(err.contains("error[R-Interface]: `f`"), "{kind}: {err}");
    }
}

/// A committed entry may say a function holds its capability's token across that capability's
/// migration `always` (the entry may be above the body's fact, R-Interface). That fact names no
/// migration of the capability supplied, so a caller under inferred bounds checks the token at
/// the call, narrowing its own bound, rather than handing the hold on as its own
/// `holds_tokens` (decision 1540): `outer` needs `ex: portable`, which `main`'s exclusive
/// `Inline`, with state it writes plainly, does not give, and the R-Bound says so (not R-Migrate
/// at `main`'s call; decision 6180).
#[test]
fn package_always_token_hold_entry_is_checked_by_the_caller() {
    let src = "effect Exec { linear op pause() -> Unit; }\n\
               handler Inline(mut n: Int) for Exec { linear pause() cont k { self.n = self.n +% 1; resume k(()) } }\n\
               pub fn twice[ex: Exec migrates]() -> Unit { ex.pause(); ex.pause() }\n\
               fn outer[ex: Exec]() -> Unit { twice[ex]() }\n\
               fn main() -> Int {\n    with ex = Inline(0) { outer[ex]() };\n    0\n}\n";
    let iface = "pub fn twice[ex: Exec]() -> Unit\n  bound ex: Exec\n  scheduling point: always\n  holds the token of ex across its migration: always\n";
    let dir = package("package lib\n", &[("main.w", src), ("main.iface", iface)]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.w:6:33: error[R-Bound]: the `Exec` capability supplied for `ex` does not satisfy `outer`'s bound: its token may not change threads (its handler has fields and an exclusive receiver, and its clauses write its state plainly; R-ShareCap, R-SharedState); `ex: portable` required"),
        "{err}"
    );
    assert!(!err.contains("error[R-Migrate]"), "{err}");
}

/// A call of a declared function reads its committed entry's `may diverge` and ambient atoms
/// (`runs foreign code`, `performs with no capability: …`), not its body's (the divergence call
/// graph; R-Interface): `b`, committed without either, calls `a`, whose entry was blessed with
/// one while its body now has neither, and is one R-Interface. An extern without a row runs
/// foreign code, one with a row performs its atoms, and so does its caller. Each fact is its own
/// line: `diverge` and `foreign` are never listed among the atoms performed with no capability.
#[test]
fn package_callers_read_a_declared_entrys_reach() {
    let externs =
        "extern \"C\" fn x() -> Int { 1 }\nextern \"C\" fn y() -> Int with { block } { 1 }\n";
    for (body, fact) in [
        ("loop { () }", "may diverge"),
        ("x()", "runs foreign code"),
        ("y()", "performs with no capability: block"),
    ] {
        let v1 = format!(
            "{externs}pub fn a() -> Int {{ {body} }}\npub fn b() -> Int {{ 1 }}\nfn main() -> Int {{ b() }}\n"
        );
        let dir = package("package lib\nunsafe main\n", &[("main.w", &v1)]);
        let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
        assert_eq!(code, 0, "{err}");
        let iface = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
        assert_eq!(iface.matches(fact).count(), 1, "{iface}");
        let performs = usize::from(fact.starts_with("performs"));
        assert_eq!(
            iface.matches("performs with no capability").count(),
            performs,
            "{iface}"
        );
        let v2 = format!(
            "{externs}pub fn a() -> Int {{ 1 }}\npub fn b() -> Int {{ a() }}\nfn main() -> Int {{ b() }}\n"
        );
        std::fs::write(dir.join("main.w"), v2).expect("write main.w");
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{err}");
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(err.contains("main.w:4:1: error[R-Interface]: "), "{err}");
    }
}

/// One `--bless` writes what the bodies say, whatever the files it replaces hold: a change at the
/// end of a chain of `pub fn`s, across modules, reaches every entry in one run.
#[test]
fn package_bless_reaches_its_fixpoint_in_one_run() {
    let low = |body: &str| format!("pub fn low() -> Int {{ {body} }}\n");
    let dir = package(
        "package lib\n",
        &[
            ("low.weir", &low("1")),
            (
                "mid.weir",
                "use low::{low};\n\npub fn mid() -> Int { low() }\n\npub fn upper() -> Int { mid() }\n",
            ),
            (
                "top.weir",
                "use mid::{upper};\n\npub fn top() -> Int { upper() }\n\nfn main() -> Int { top() }\n",
            ),
        ],
    );
    let bless = || weir_in(dir.path(), &["interface", "--bless", "top.weir"]);
    let (code, _, err) = bless();
    assert_eq!(code, 0, "{err}");
    for body in ["loop { }", "1"] {
        std::fs::write(dir.join("low.weir"), low(body)).expect("write low.weir");
        let (code, out, err) = bless();
        assert_eq!(code, 0, "{err}");
        assert_eq!(out.matches("wrote ").count(), 3, "{out}");
        let (code, out, err) = bless();
        assert_eq!(code, 0, "{err}");
        assert_eq!(out.matches(" is current").count(), 3, "{out}");
        let (code, _, err) = weir_in(dir.path(), &["check", "top.weir"]);
        assert_eq!(code, 0, "{err}");
    }
}

/// A declared function's body reaching an extern's declared atoms its committed entry does not
/// state is R-Interface, as `foreign` is (R-NoAmbient clause 1).
#[test]
fn package_declared_entry_bounds_extern_atoms() {
    let src = |body: &str| {
        format!(
            "extern \"C\" fn y() -> Int with {{ block }} {{ 1 }}\nfn h() -> Int {{ y() }}\npub fn a() -> Int {{ {body} }}\nfn main() -> Int {{ a() }}\n"
        )
    };
    let dir = package("package lib\nunsafe main\n", &[("main.w", &src("1"))]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    std::fs::write(dir.join("main.w"), src("h()")).expect("write main.w");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("main.w:3:1: error[R-Interface]: "), "{err}");
}

/// A `pub fn`'s `cross` round-trips through its committed entry:
/// the bound line writes it, so a caller reading the entry may supply a `cross` handler, as
/// `Dir::read_all`'s callers supply `Evented` or `MemFs`. Without `cross`, the `pub` default
/// `local` refuses that handler where its dispatch is observable: `ping` takes a `held` task.
#[test]
fn package_entry_keeps_a_declared_cross() {
    let src = |bound: &str| {
        format!(
            "effect E {{ tail op ping(f: held fn() -> Unit) -> Unit; }}\n\
             handler H(s: Slots[Unit, once]) for E shared cross {{ tail ping(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }} finally {{ loop {{ if slot_next(self.s) {{ let k = slot_take(self.s); resume k(()); slot_done(self.s) }} else {{ break }} }}; slot_drop(self.s) }} }}\n\
             pub fn wide[e: E{bound}]() -> Unit {{ e.ping(|| -> Unit {{ () }}) }}\n\
             fn main[al: Alloc]() -> Int {{ with e = H(slots[al]()) {{ wide[e]() }}; 0 }}\n"
        )
    };
    let dir = package("package lib\n", &[("main.w", &src(" cross"))]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let iface = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
    assert!(iface.contains("  bound e: E any cross\n"), "{iface}");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");
    let dir = package("package lib\n", &[("main.w", &src("")), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("undeclared `e: local` takes the `pub` default"),
        "{err}"
    );
}

/// The `unsafe` permission is per module (S-Unsafe, decision 2300): a Core W file's `unsafe`
/// block and declared extern row are rejected in a module its manifest does not list, by the
/// package pass, and accepted in one it lists.
#[test]
fn package_unsafe_is_permitted_per_core_w_module() {
    let src =
        "extern \"C\" fn y() -> Int with { block } { 1 }\nfn main() -> Int { unsafe { y() } }\n";
    for manifest in ["package lib\n", "package lib\nunsafe other\n"] {
        let dir = package(manifest, &[("main.w", src)]);
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{err}");
        assert_eq!(err.matches("error[S-Unsafe]").count(), 2, "{err}");
        assert!(
            err.contains("main.w:2:20: error[S-Unsafe]: module `lib::main` may not contain an `unsafe` block: its package's weir.pkg permits `unsafe` per module, so add the line `unsafe main`"),
            "{err}"
        );
        assert!(
            err.contains("main.w:1:1: error[S-Unsafe]: module `lib::main` may not contain an extern's declared row"),
            "{err}"
        );
        // An unchecked run skips the checker, not the package pass: it is refused the same.
        let (code, _, err) = in_package(dir.path(), &["run", "--format", "short", "--unchecked"]);
        assert_eq!(code, 1, "{err}");
        assert_eq!(err.matches("error[S-Unsafe]").count(), 2, "{err}");
    }
    let dir = package("package lib\nunsafe main\n", &[("main.w", src)]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");
}

/// A surface module's `unsafe` forms (a block, an extern's declared row or `link`, an `unsafe
/// portable` assertion) are S-Unsafe at elaboration unless its package's manifest lists the module, which
/// names it by its path under the root; another module of the package stays without it, and
/// with the line the program elaborates to the Core W it means and runs.
#[test]
fn package_unsafe_is_permitted_per_surface_module() {
    let raw = "use std::raw::{alloc_raw, free_raw, ptr_offset, ptr_read, ptr_write};\npub fn sum(n: usize) -> u64 with Alloc, Free {\n    let p = alloc_raw::<u64>(n);\n    let s = 0u64;\n    unsafe {\n        for i in 0usize..n { ptr_write(ptr_offset(p, i), 3u64) };\n        for i in 0usize..n { s +%= ptr_read(ptr_offset(p, i)) };\n        free_raw(p, n);\n    }\n    s\n}\nextern \"C\" fn y() -> Int with { block } { 1 }\nstruct Cell<T>: destruct unsafe portable(T) { p: Ptr<T> }\nextern \"C\" fn z(x: i32) -> i32 link \"abs\" { x }\n";
    let main = "use sys::raw::{sum};\nfn main() -> u64 with Alloc, Free { sum(3usize) }\n";
    let dir = Scratch::new("pkg");
    std::fs::create_dir(dir.join("sys")).expect("mkdir sys");
    std::fs::write(dir.join("main.weir"), main).expect("write main");
    std::fs::write(dir.join("sys/raw.weir"), raw).expect("write raw");
    for manifest in ["package app\n", "package app\nunsafe main\n"] {
        std::fs::write(dir.join("weir.pkg"), manifest).expect("write manifest");
        let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
        assert_eq!(code, 1, "{err}");
        assert_eq!(err.matches("error[").count(), 4, "{err}");
        for (at, what) in [
            ("5:5", "an `unsafe` block"),
            ("12:15", "an extern's declared row"),
            ("13:26", "an `unsafe portable` assertion"),
            ("14:15", "an extern's declared row"),
        ] {
            let want = format!(
                "sys/raw.weir:{at}: error[S-Unsafe]: module `app::sys::raw` may not contain {what}: its package's weir.pkg permits `unsafe` per module, so add the line `unsafe sys::raw`"
            );
            assert!(err.contains(&want), "{want}\n{err}");
        }
    }
    std::fs::write(dir.join("weir.pkg"), "package app\nunsafe sys::raw\n").expect("manifest");
    let (code, _, err) = weir_in(
        dir.path(),
        &["interface", "--format", "short", "--bless", "main.weir"],
    );
    assert_eq!(code, 0, "{err}");
    let (code, out, err) = weir_in(dir.path(), &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 9\ntrace: \n"),
        "{err}"
    );
}

/// A manifest's `unsafe` line names one module path; a bare `unsafe`, a path that is not
/// identifiers and a repeated line are manifest errors (exit 2).
#[test]
fn package_unsafe_lines_name_modules() {
    for (manifest, want) in [
        (
            "package lib\nunsafe\n",
            "weir.pkg:2: `unsafe` names one module",
        ),
        (
            "package lib\nunsafe a::b c\n",
            "weir.pkg:2: `unsafe` names one module",
        ),
        (
            "package lib\nunsafe a-b\n",
            "weir.pkg:2: `unsafe a-b` is not a module path",
        ),
        (
            "package lib\nunsafe a::__b\n",
            "weir.pkg:2: `unsafe a::__b` is not a module path",
        ),
        (
            "package lib\nunsafe main\nunsafe main\n",
            "weir.pkg:3: duplicate `unsafe main`",
        ),
    ] {
        let dir = package(manifest, &[("main.w", PKG_MAIN)]);
        let (code, _, err) = in_package(dir.path(), &["check"]);
        assert_eq!(code, 2, "{err}");
        assert!(err.contains(want), "{want}\n{err}");
    }
}

#[test]
fn package_manifest_errors_exit_2() {
    let dir = package("package lib\nfrobnicate\n", &[("main.w", PKG_MAIN)]);
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("weir.pkg:2:"), "{err}");
    // A package name is part of its files' Core W names, so it must be an identifier.
    let dir = package("package my-lib\n", &[("main.w", PKG_MAIN)]);
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("weir.pkg:1: package name `my-lib`"), "{err}");
}

const MOD_MAIN: &str = include_str!("cli/pkg/modules/main.weir");
const MOD_UTIL: &str = include_str!("cli/pkg/modules/lib/util.weir");

/// The committed fixture `tests/cli/pkg/modules`: `main.weir`, in no package, loads
/// `lib/util.weir` of package `lib`, which passes its committed `lib/util.iface`.
#[test]
fn package_module_fixture_passes_its_committed_interface() {
    let dir = Path::new(ROOT).join("tests/cli/pkg/modules");
    let (code, out, err) = weir_in(&dir, &["check", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// Field visibility (surface.md §11, decision 4470): outside `Cache`'s module its private `cap`
/// is named by no access, literal or pattern; each message names the field, the struct and the
/// module, with the accessor or constructor the module offers. The `pub` field `hits` is free.
#[test]
fn private_field_messages_name_field_struct_module_and_accessor() {
    let dir = Scratch::new("field-vis");
    let cache = "pub struct Cache {\n    pub hits: usize,\n    cap: usize,\n}\n\nimpl Cache {\n    \
                 pub fn new(cap: usize) -> Cache {\n        Cache { hits: 0usize, cap }\n    }\n\n    \
                 pub fn cap(&self) -> usize {\n        self.cap\n    }\n}\n";
    let main = "use cache::{Cache};\n\nfn main() -> usize with Panic {\n    \
                let c = Cache::new(2usize);\n    c.hits += 1usize;\n    c.cap = 0usize;\n    \
                let d = Cache { hits: 0usize };\n    let n = match &c {\n        \
                Cache { hits } => *hits,\n    };\n    c.hits + c.cap() + n\n}\n";
    std::fs::write(dir.join("cache.weir"), cache).expect("write module");
    std::fs::write(dir.join("main.weir"), main).expect("write entry");
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:6:7: error[S-Name]: field `cap` of `Cache` is private to module `cache`; its \
         accessor is the method `cap()`\n\
         main.weir:7:13: error[S-Name]: `Cache` is built only in module `cache`: its field `cap` \
         is private; call `Cache::new`\n\
         main.weir:9:9: error[S-Match]: pattern `Cache { … }` must end with `..`: field `cap` of \
         `Cache` is private to module `cache`\n"
    );
}

/// The committed fixture `tests/cli/assoc`: module `source` declares a trait with an associated
/// type, an associated const default and a provided method; `main.weir` implements it, bounds
/// `S: Source` and `S: Source<Item = Int>`, reads `S::SIZE` and calls `take_or` on both.
#[test]
fn trait_associated_items_cross_modules() {
    let dir = Path::new(ROOT).join("tests/cli/assoc");
    let (code, out, err) = weir_in(&dir, &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 14\ntrace: \n"),
        "{err}"
    );
}

/// The committed fixture `tests/cli/named_row`: `dev` declares a `pub row` with an effect of its
/// own, which `main` does not import. The published interface lists the row's atoms, and
/// R-UnusedCap's fix spells the ones left as the file may write them.
#[test]
fn a_named_row_crosses_modules() {
    let dir = Path::new(ROOT).join("tests/cli/named_row");
    let (code, out, err) = weir_in(&dir, &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 108\ntrace: \n"),
        "{err}"
    );
    let (_, out, _) = weir_in(&dir, &["interface", "main.weir"]);
    assert!(
        !out.contains("Device") && out.contains("bound Bells: dev::Bells any"),
        "{out}"
    );
    let (_, _, err) = weir_in(&dir, &["check", "--format", "short", "unused.weir"]);
    assert!(
        err.contains("help: write the rest of `Device`: `Alloc, dev::Bells {ring: tail}`"),
        "{err}"
    );
}

/// The committed fixture `tests/cli/inherent_const`: `units` and `main` each declare a struct
/// `Meters` with a const `STEP`; `Meters::STEP` in each resolves the type its module sees
/// (`inherent_const`), so `units::step()` reads 7, not `main`'s private 1.
#[test]
fn inherent_const_resolves_the_type_of_its_module() {
    let dir = Path::new(ROOT).join("tests/cli/inherent_const");
    let (code, out, err) = weir_in(&dir, &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 71\ntrace: \n"),
        "{err}"
    );
}

/// `use a::b;` imports module `a::b` when `a/b.weir` exists, even where `a.weir` declares an
/// item `b` (which `use a::{b};` reaches), and item `b` of `a` otherwise; a module so imported
/// is written `b::X` or by its whole path `a::b::X`, in expressions and in rows (decision 4901).
#[test]
fn use_of_a_nested_path_imports_its_module() {
    let dir = Scratch::new("nested-use");
    std::fs::create_dir(dir.join("net")).expect("mkdir net");
    std::fs::write(
        dir.join("net/http.weir"),
        "pub effect Conn { fn id() -> Int; }\npub fn port() -> Int { 80 }\n",
    )
    .expect("write net/http");
    std::fs::write(
        dir.join("net.weir"),
        "pub fn http() -> Int { 1 }\npub fn tls() -> Int { 3 }\n",
    )
    .expect("write net");
    let main = "use net::http;\nuse net::tls;\nuse net::{http};\n\
        handler One for http::Conn { fn id() { 5 } }\n\
        fn id_of() -> Int with net::http::Conn { id() }\n\
        fn main() -> Int { with One { http::port() +% net::http::port() +% tls() +% http() +% id_of() } }\n";
    std::fs::write(dir.join("main.weir"), main).expect("write entry");
    let (code, out, err) = weir_in(dir.path(), &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 169\ntrace: \n"),
        "{err}"
    );
}

/// Each loaded file is in the package of its own nearest manifest (decision 571): a
/// module of package `lib` needs its `.iface` though the entry is in no package; `--bless` from
/// the entry writes no other package's (decision 4213) and names the command that does, which
/// writes it and none for the entry; under an outer package the entry needs its own, and
/// `lib`'s is still checked as `lib`'s.
#[test]
fn package_membership_is_per_file() {
    let dir = Scratch::new("pkg-mod");
    std::fs::create_dir(dir.join("lib")).expect("mkdir lib");
    std::fs::write(dir.join("lib/weir.pkg"), "package lib\n").expect("write manifest");
    std::fs::write(dir.join("lib/util.weir"), MOD_UTIL).expect("write module");
    let main = MOD_MAIN.replace(
        "fn main",
        "pub fn twice() -> Int {\n    answer()\n}\n\nfn main",
    );
    std::fs::write(dir.join("main.weir"), main).expect("write entry");
    let check = || weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    let bless = |file| {
        weir_in(
            dir.path(),
            &["interface", "--format", "short", "--bless", file],
        )
    };

    let (code, _, err) = check();
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("lib/util.weir:1:1: error[R-Interface]: `lib/util.iface` is missing: it commits the interfaces of the file's `pub` item; package `lib` rewrites it: `weir interface --bless lib/util.weir`"),
        "{err}"
    );
    let (code, _, err) = bless("main.weir");
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("weir: `lib/util.iface` is not current, and it belongs to package `lib` (lib), and main.weir is in no package: bless it there with `weir interface --bless lib/util.weir`"),
        "{err}"
    );
    assert!(!dir.join("lib/util.iface").exists());
    let (code, out, err) = bless("lib/util.weir");
    assert_eq!((code, out.as_str()), (0, "wrote lib/util.iface\n"), "{err}");
    assert!(dir.join("lib/util.iface").exists() && !dir.join("main.iface").exists());
    let (code, _, err) = check();
    assert_eq!(code, 0, "{err}");

    // Inside a package, another package is reached only through a `dep` line (decision 4105).
    std::fs::write(dir.join("weir.pkg"), "package outer\n").expect("write outer manifest");
    let (code, _, err) = check();
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.weir:1:1: error[S-Module]: `lib/util.weir` is in package `lib`, which package `outer` reaches only as a dependency: add `dep lib path lib` to its weir.pkg"),
        "{err}"
    );
    std::fs::write(dir.join("weir.pkg"), "package outer\ndep lib path lib\n")
        .expect("write outer manifest");
    let (code, _, err) = check();
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("main.weir:1:1: error[R-Interface]: `main.iface` is missing"),
        "{err}"
    );
    let (code, out, err) = bless("main.weir");
    assert_eq!((code, out.as_str()), (0, "wrote main.iface\n"), "{err}");
    let (code, _, err) = check();
    assert_eq!(code, 0, "{err}");

    std::fs::write(dir.join("lib/util.iface"), "").expect("empty lib's interface");
    let (code, _, err) = check();
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("lib/util.weir:1:1: error[R-Interface]: `lib::util::answer` has no entry"),
        "{err}"
    );
}

/// Beside another error the interfaces an edit left behind are one line, and `--bless`, which
/// that error refuses, prints it alone (decision 16102).
#[test]
fn stale_interfaces_stand_behind_other_errors() {
    let dir = Scratch::new("stale-behind");
    std::fs::write(dir.join("weir.pkg"), "package p\n").expect("write manifest");
    std::fs::write(dir.join("util.weir"), "pub fn one() -> Int { 1 }\n").expect("write module");
    let main = |tail: &str| {
        let text = format!(
            "use util;\n\npub fn two() -> Int {{ util::one() +% 1 }}\n\nfn main() -> {tail}\n"
        );
        std::fs::write(dir.join("main.weir"), text).expect("write entry");
    };
    let run = |args: &[&str]| {
        let (code, _, err) = weir_in(dir.path(), args);
        (code, err)
    };
    let check = ["check", "--format", "short", "main.weir"];
    main("Int { two() }");
    let (code, err) = run(&check);
    assert_eq!(
        (code, err.matches("error[R-Interface]").count()),
        (1, 2),
        "{err}"
    );
    main("Bool { two() }");
    let (code, err) = run(&check);
    assert_eq!(
        (code, err.matches("error[R-Interface]").count()),
        (1, 1),
        "{err}"
    );
    assert!(
        err.contains("2 differences from committed `.iface` files in 2 modules"),
        "{err}"
    );
    let (code, err) = run(&["interface", "--bless", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("error[W-Type]") && !err.contains("R-Interface"),
        "{err}"
    );
    assert!(!dir.join("main.iface").exists());
}

/// Writes `files` (path, text) under `dir`, making their directories.
fn write_tree(dir: &Path, files: &[(&str, &str)]) {
    for (file, text) in files {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, text).expect("write file");
    }
}

/// A destroy runs the glue of the types its code names (R-NoAmbient, decision 680): a
/// package's `pub fn` destroying its own `Ticket` is not charged with the glue of another
/// module's struct calling an extern, so its committed entry still holds once the entry module
/// declares one (advrev4 AttackModules); a generic `pub fn` destroying its `T` is charged where
/// it is instantiated.
#[test]
fn package_destroy_reaches_only_the_glue_its_code_names() {
    let dir = Scratch::new("pkg-glue");
    let util = "struct Ticket: destruct { n: Int } drop { () }\n\n\
                pub fn spend(n: Int) -> Int {\n    let t = Ticket { n: n };\n    n\n}\n\n\
                pub fn spend_all<T>(x: T) -> Int {\n    1\n}\n";
    let app = |decls: &str, body: &str| {
        format!("use util::{{spend, spend_all}};\n\n{decls}fn main() -> Int {{\n    {body}\n}}\n")
    };
    write_tree(
        dir.path(),
        &[
            ("weir.pkg", "package lib\n"),
            ("util.weir", util),
            ("main.weir", &app("", "spend(2)")),
        ],
    );
    let (code, _, err) = weir_in(
        dir.path(),
        &["interface", "--format", "short", "--bless", "main.weir"],
    );
    assert_eq!(code, 0, "{err}");
    let iface = std::fs::read_to_string(dir.join("util.iface")).expect("iface");
    assert_eq!(
        iface,
        self::iface(
            "pub fn spend__lib__util(n: Int) -> Int\n\n\
             pub fn spend_all__lib__util<T>(x: T) -> Int\n  destroys values of T\n"
        )
    );
    let noisy = "extern \"C\" fn log_c(n: Int) -> Int { n }\n\n\
                 struct Noisy: destruct { n: Int } drop { log_c(self.n); () }\n\n";
    std::fs::write(
        dir.join("main.weir"),
        app(noisy, "let c = Noisy { n: 1 };\n    spend(2)"),
    )
    .expect("write main.weir");
    let (code, out, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let rt = "fn rt() -> Int within realtime {\n    spend_all(Noisy { n: 1 })\n}\n\n";
    std::fs::write(dir.join("main.weir"), app(&format!("{noisy}{rt}"), "rt()"))
        .expect("write main.weir");
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains(
            "main.weir:8:5: error[R-Residual]: the residual row of `rt` contains `foreign`"
        ),
        "{err}"
    );
}

/// Another package's `pub fn` read as a header has no body: whether it destroys values of its
/// type parameters is its committed entry's `destroys values of` (decision 680), so an app
/// function handing it a struct whose glue calls an extern reaches that glue, and a `realtime`
/// caller of that function reads `foreign` (R-Residual). (kills `delete match arm Unit::Fn(n)
/// in call_graph` at the `entry` closure)
#[test]
fn header_destroys_entry_charges_callers_of_its_callers() {
    let dir = Scratch::new("pkg-glue-header");
    write_tree(
        dir.path(),
        &[
            ("d/weir.pkg", "package d\n"),
            ("d/u.weir", "pub fn spend_all<T>(x: T) -> Int {\n    1\n}\n"),
            (
                "main.weir",
                "use d::u::{spend_all};\n\n\
                 extern \"C\" fn log_c(n: Int) -> Int { n }\n\n\
                 struct Noisy: destruct { n: Int } drop { log_c(self.n); () }\n\n\
                 fn mid(x: Noisy) -> Int {\n    spend_all(x)\n}\n\n\
                 fn rt() -> Int within realtime {\n    mid(Noisy { n: 1 })\n}\n\n\
                 fn main() -> Int {\n    rt()\n}\n",
            ),
        ],
    );
    let d = dir.join("d");
    let (code, _, err) = weir_in(&d, &["interface", "--format", "short", "--bless", "u.weir"]);
    assert_eq!(code, 0, "{err}");
    let iface = std::fs::read_to_string(d.join("u.iface")).expect("iface");
    assert_eq!(
        iface,
        self::iface("pub fn spend_all__d__u<T>(x: T) -> Int\n  destroys values of T\n")
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains(
            "main.weir:12:5: error[R-Residual]: the residual row of `rt` contains `foreign`"
        ),
        "{err}"
    );
}

/// A header's `writes regions` line reads back each storage it names (decision 1920): `type T`
/// is the storage behind the caller's type argument, `allocator a` the allocator state of the
/// argument's region. `each` handing a `Ref` into `a` writes storage of region `a`, which a
/// task on another thread reads through `r`; `fill` allocates in `a`, which a task holding `a`
/// reaches (R-Spawn both). Read as a plain region named `type T` or `allocator a`, neither
/// line wrote anything the caller has, and both were accepted.
#[test]
fn header_writes_regions_reads_back_type_and_allocator() {
    let dir = Scratch::new("pkg-writes");
    let main = |f: &str, child: &str, call: &str| {
        format!(
            "use d::u::{{{f}}};\nuse std::task::{{Pool, Scope}};\n\n\
             fn peek(a: &Arena) -> Int {{ 1 }}\n\n\
             fn main() -> Int with Alloc, Reactor, Sys, Threads {{\n    \
             let a = arena();\n    let r = alloc_ref(a, 1);\n    \
             with Pool(slots(), 2, atomic(false)) {{\n        with Scope(open()) {{\n            \
             fork(|| {{ {child} }});\n            let k = {call};\n        }}\n    }};\n    \
             *r\n}}\n"
        )
    };
    write_tree(
        dir.path(),
        &[
            ("d/weir.pkg", "package d\n"),
            (
                "d/u.weir",
                "pub fn fill(a: &Arena) -> Int {\n    let h = alloc_ref(a, 4);\n    *h\n}\n\n\
                 pub fn each<T>(x: &T, f: fn(&T)) -> Int {\n    f(x);\n    1\n}\n",
            ),
            (
                "each.weir",
                &main("each", "let x = *r;", "each(&r, |h: &Ref<Int> in a| { })"),
            ),
            ("fill.weir", &main("fill", "let q = peek(&a);", "fill(&a)")),
        ],
    );
    let d = dir.join("d");
    let (code, _, err) = weir_in(&d, &["interface", "--format", "short", "--bless", "u.weir"]);
    assert_eq!(code, 0, "{err}");
    let iface = std::fs::read_to_string(d.join("u.iface")).expect("iface");
    assert!(iface.contains("  writes regions type T\n"), "{iface}");
    assert!(iface.contains("  writes regions allocator a\n"), "{iface}");
    for (file, what) in [
        ("each", "storage of region `a`"),
        ("fill", "the allocator of region `a`"),
    ] {
        let (code, _, err) = weir_in(
            dir.path(),
            &["check", "--format", "short", &format!("{file}.weir")],
        );
        assert_eq!(code, 1, "{err}");
        let want = format!("{file}.weir:12:21: error[R-Spawn]: this writes {what}");
        assert!(err.contains(&want), "{err}");
    }
}

const STD_MAIN: &str = "use std::map::{HashMap};\nuse std::cmp::{Eq, Hash};\n\n\
                        fn main() -> Int with Alloc, Free, Panic {\n    \
                        let m: HashMap<Int, Int> = HashMap::new();\n    m.insert(1, 41);\n    \
                        let r = match m.get(&1) {\n        Some(v) => *v + 1,\n        None => 0,\n    };\n    \
                        destroy m;\n    r\n}\n";

/// `use std::…` is a reserved root (decision 825): the std the binary embeds, from a file in a
/// package or in none, whatever the working directory, checked against its committed
/// interfaces as headers and run with its bodies.
#[test]
fn std_root_is_reached_from_any_file() {
    let dir = Scratch::new("std-root");
    write_tree(
        dir.path(),
        &[
            ("app/weir.pkg", "package app\n"),
            ("app/main.weir", STD_MAIN),
            ("loose/main.weir", STD_MAIN),
        ],
    );
    for (cwd, file) in [
        (dir.path().to_path_buf(), "app/main.weir"),
        (dir.join("app"), "main.weir"),
        (dir.path().to_path_buf(), "loose/main.weir"),
        (dir.join("loose"), "main.weir"),
    ] {
        let (code, out, err) = weir_in(&cwd, &["check", file]);
        assert_eq!((code, out.as_str()), (0, "ok\n"), "check {file}: {err}");
        let (code, out, err) = weir_in(&cwd, &["run", file]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 42\ntrace: \n"),
            "run {file}: {err}"
        );
    }
}

/// A `std/` directory beside an entry is not reached by `use std::…`; a user package named `std`
/// loading its own `map.weir` beside the embedded `std::map` is S-Module, as any two files of
/// one module path are.
#[test]
fn std_root_shadows_and_conflicts() {
    let dir = Scratch::new("std-conflict");
    write_tree(
        dir.path(),
        &[
            ("own/std/cmp.weir", "pub fn shadow() -> Int {\n    1\n}\n"),
            (
                "own/main.weir",
                "use std::cmp::{shadow};\n\nfn main() -> Int {\n    shadow()\n}\n",
            ),
            ("mine/weir.pkg", "package std\n"),
            ("mine/map.weir", "pub fn mine() -> Int {\n    1\n}\n"),
            (
                "mine/main.weir",
                "use map::{mine};\nuse std::map::{HashMap};\n\nfn main() -> Int {\n    mine()\n}\n",
            ),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "own/main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("own/main.weir:1:16: error[S-Name]: module `cmp` has no item `shadow`"),
        "{err}"
    );
    let (code, _, err) = weir_in(
        dir.path(),
        &["check", "--format", "short", "mine/main.weir"],
    );
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "mine/main.weir:2:1: error[S-Module]: `mine/map.weir` and `<std>/map.weir` are both module `std::map`"
        ),
        "{err}"
    );
}

/// S-Builtin holds each `#[builtin]` declaration of a std module (here a copy of std, its
/// package) to the compiler's built-ins: a function by its name and parameter count (optional
/// ones included), a type, effect or handler by the built-in and prelude ones, and a method by
/// the methods the surface finds on its `impl`'s type, which it takes by `self`.
#[test]
fn builtin_declarations_are_held_to_the_builtins() {
    let dir = Scratch::new("builtin-decls");
    let std_dir = dir.join("std");
    std::fs::create_dir(&std_dir).expect("mkdir std");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    for entry in std::fs::read_dir(&root).expect("read std") {
        let path = entry.expect("std entry").path();
        if path.is_file() {
            std::fs::copy(&path, std_dir.join(path.file_name().expect("a name"))).expect("copy");
        }
    }
    let src = "#[builtin]\npub fn nosuch(x: Int) -> Int;\n\n\
               #[builtin]\npub fn rc<T>(v: T, w: T) -> Rc<T>;\n\n\
               #[builtin]\npub fn alloc_raw<T>(n: usize, align: usize) -> Ptr<T> with Alloc;\n\n\
               #[builtin]\npub type Rc<T>;\n\n\
               #[builtin]\npub type Nope;\n\n\
               #[builtin]\npub effect Nope2 {\n    fn f();\n}\n\n\
               #[builtin]\npub handler Nope3 for Nope2;\n\n\
               pub struct S {}\n\n\
               impl S {\n    #[builtin]\n    pub fn count_ones(self) -> Int;\n}\n\n\
               impl char {\n    #[builtin]\n    pub fn wrap<D>(self) -> D;\n}\n\n\
               impl Int {\n    #[builtin]\n    pub fn count_ones(self) -> Int;\n}\n\n\
               impl u8 {\n    #[builtin]\n    pub fn coin(self) -> Bool;\n}\n\n\
               impl<T> Option<T> {\n    #[builtin]\n    pub fn unwrap(o: Option<T>) -> T;\n}\n\n\
               impl [u8] {\n    #[builtin]\n    pub fn nosuch(self) -> Int;\n}\n\n\
               impl (Int, Int) {\n    #[builtin]\n    pub fn first(self) -> Int;\n}\n";
    std::fs::write(std_dir.join("bi.weir"), src).expect("write bi.weir");
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "std/bi.weir"]);
    assert_eq!(code, 1, "{err}");
    let got: Vec<&str> = err.lines().filter(|l| l.contains("[S-Builtin]")).collect();
    let at = |pos: &str, msg: &str| format!("std/bi.weir:{pos}: error[S-Builtin]: {msg}");
    let want = [
        at("2:8", "`nosuch` is no built-in function"),
        at(
            "5:8",
            "`rc` takes 1 arguments, so its declaration has as many parameters, not 2",
        ),
        at("14:10", "`Nope` is no built-in or prelude type"),
        at("17:12", "`Nope2` is no built-in or prelude effect"),
        at("22:13", "`Nope3` is no built-in or prelude handler"),
        at("28:12", "`count_ones` is no built-in method of `S`"),
        at("33:12", "`wrap` is no built-in method of `char`"),
        at("38:12", "`count_ones` is no built-in method of `Int`"),
        at("43:12", "`coin` is no built-in method of `u8`"),
        at(
            "48:12",
            "`unwrap` takes no receiver: a built-in method's declaration takes `self`, and a path form (`Box::new`) is documented on its type",
        ),
        at("53:12", "`nosuch` is no built-in method of `[u8]`"),
        at("58:12", "a built-in method is declared on a built-in type"),
    ];
    assert_eq!(got, want, "{err}");
}

/// The diamond of decision 621: package `a`'s files are named and resolve their
/// `use` paths from `a`'s root whichever entry loads them, so `a/x.iface` blessed from `a`'s
/// own entry or from the app's is one file both accept, and `a`'s `c::y` is `a/c/y.weir`, not
/// the app's `c/y.weir`.
#[test]
fn package_files_are_named_from_their_package_root() {
    let dir = Scratch::new("pkg-diamond");
    write_tree(
        dir.path(),
        &[
            (
                "main.weir",
                "use a::x::{a_ver};\nuse b::z::{b_ver};\nfn main() -> Int { a_ver() *% 10 +% b_ver() }\n",
            ),
            (
                "b/z.weir",
                "use c::y::{ver};\npub fn b_ver() -> Int { ver() }\n",
            ),
            ("c/y.weir", "pub fn ver() -> Int { 2 }\n"),
            ("a/weir.pkg", "package a\n"),
            (
                "a/m.weir",
                "use x::{a_ver};\nfn main() -> Int { a_ver() }\n",
            ),
            (
                "a/x.weir",
                "use c::y::{ver};\npub fn a_ver() -> Int { ver() }\n",
            ),
            ("a/c/y.weir", "pub fn ver() -> Int { 1 }\n"),
        ],
    );
    let a = dir.join("a");
    let ifaces = || {
        let read = |p: &str| std::fs::read_to_string(dir.join(p)).expect("iface");
        (read("a/x.iface"), read("a/c/y.iface"))
    };
    let want = (
        iface("pub fn a_ver__a__x() -> Int\n"),
        iface("pub fn ver__a__c__y() -> Int\n"),
    );
    let run_both = || {
        let (code, out, err) = weir_in(&a, &["run", "m.weir"]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 1\ntrace: \n"),
            "{err}"
        );
        let (code, out, err) = weir_in(dir.path(), &["run", "main.weir"]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 12\ntrace: \n"),
            "{err}"
        );
        let (code, out, err) = weir_in(&dir.join("a/c"), &["check", "../m.weir"]);
        assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    };

    let (code, _, err) = weir_in(&a, &["interface", "--bless", "m.weir"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(ifaces(), want);
    run_both();
    let (code, _, err) = weir_in(dir.path(), &["interface", "--bless", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(ifaces(), want);
    run_both();
}

/// A package's entry file is named as a module of its package, `main` aside (decision
/// 621): `lib/util.iface` blessed with `util.weir` as the entry is the one the
/// app, which `use`s it, accepts, and which the app's blessing, refusing to write it, names
/// (decision 4213); a package file whose stem is not an identifier is S-Module, as it could
/// never be `use`d.
#[test]
fn package_entry_is_named_as_a_module_of_its_package() {
    let dir = Scratch::new("pkg-entry");
    let util = "pub struct Point: copy { pub x: Int }\n\npub fn make(x: Int) -> Point {\n    Point { x: x }\n}\n\nfn main() -> Int {\n    make(3).x\n}\n";
    write_tree(
        dir.path(),
        &[
            (
                "main.weir",
                "use lib::util::{make};\n\nfn main() -> Int {\n    make(4).x\n}\n",
            ),
            ("lib/weir.pkg", "package lib\n"),
            ("lib/util.weir", util),
        ],
    );
    let lib = dir.join("lib");
    let want = iface("pub fn make__lib__util(x: Int) -> Point__lib__util\n");
    let iface = || std::fs::read_to_string(dir.join("lib/util.iface")).expect("iface");
    let run_both = || {
        let (code, out, err) = weir_in(&lib, &["run", "--format", "short", "util.weir"]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 3\ntrace: \n"),
            "{err}"
        );
        let (code, out, err) = weir_in(dir.path(), &["run", "--format", "short", "main.weir"]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 4\ntrace: \n"),
            "{err}"
        );
    };

    let (code, _, err) = weir_in(
        &lib,
        &["interface", "--format", "short", "--bless", "util.weir"],
    );
    assert_eq!(code, 0, "{err}");
    assert_eq!(iface(), want);
    run_both();
    std::fs::remove_file(dir.join("lib/util.iface")).expect("remove iface");
    let (code, _, err) = weir_in(
        dir.path(),
        &["interface", "--format", "short", "--bless", "main.weir"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("bless it there with `weir interface --bless lib/util.weir`"),
        "{err}"
    );
    let (code, _, err) = weir_in(
        dir.path(),
        &["interface", "--format", "short", "--bless", "lib/util.weir"],
    );
    assert_eq!(code, 0, "{err}");
    assert_eq!(iface(), want);
    run_both();

    std::fs::write(dir.join("lib/my-util.weir"), util).expect("write file");
    let (code, _, err) = weir_in(&lib, &["check", "--format", "short", "my-util.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("my-util.weir:1:1: error[S-Module]: `my-util.weir` is at `my-util` in package `lib`, which is not a module path"),
        "{err}"
    );
}

/// Two files with one module path, here of two packages both named `lib`, are an S-Module
/// error rather than one Core W name for two items.
#[test]
fn package_module_paths_must_be_distinct() {
    let dir = Scratch::new("pkg-twins");
    write_tree(
        dir.path(),
        &[
            (
                "main.weir",
                "use l1::util::{one};\nuse l2::util::{two};\nfn main() -> Int { one() +% two() }\n",
            ),
            ("l1/weir.pkg", "package lib\n"),
            ("l1/util.weir", "pub fn one() -> Int { 1 }\n"),
            ("l2/weir.pkg", "package lib\n"),
            ("l2/util.weir", "pub fn two() -> Int { 2 }\n"),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "main.weir:2:1: error[S-Module]: `l1/util.weir` and `l2/util.weir` are both module `lib::util`"
        ),
        "{err}"
    );
}

const PKG_EFFECT: &str =
    "pub fn f[e: Stderr]() -> Int { e.write(\"x\"); 1 }\nfn main[e: Stderr]() -> Int { f[e]() }\n";

/// The committed `.iface` is read strictly and compared exactly (decision 571): a
/// forged entry before the real one, a line that is no interface line (an ambient-atom line
/// naming no atom included), the entry of an item that is not `pub` or of no item, and a layout
/// change are each R-Interface.
#[test]
fn package_interface_is_exact() {
    let dir = package("package p\n", &[("main.w", PKG_EFFECT)]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let real = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
    let body = real
        .strip_prefix(&iface(""))
        .expect("a blessed `.iface` starts with the header")
        .to_string();
    let forged = "pub fn f[e: Stderr]() -> Int\n  effects: {} (reviewed: pure)\n";
    let cases = [
        (
            iface(&format!("{forged}\n{body}")),
            vec![
                "main.w:1:1: error[R-Interface]: `main.iface` line 8 repeats the entry at line 5",
                "`f`'s entry in `main.iface` does not read back: \
                 `effects: {} (reviewed: pure)`: `effects: {} (reviewed: pure)` is no interface line",
            ],
        ),
        (
            format!("{real}# reviewed: pure\n"),
            vec!["`main.iface` line 8 is not an interface line: `# reviewed: pure`"],
        ),
        (
            iface(&body.replacen('\n', "\n  performs with no capability: Alloc,\n", 1)),
            vec!["`performs with no capability: Alloc,` is no interface line"],
        ),
        (
            format!("{real}\nfn main[e: Stderr]() -> Int\n"),
            vec!["`main.iface` line 9 is the entry of an item that is not `pub`"],
        ),
        (
            format!("{real}\npub fn g() -> Int\n"),
            vec!["`main.iface` has an entry for `g`, which is not a `pub` item of `main.w`"],
        ),
        (
            real.replace('\n', "\r\n"),
            vec!["`main.iface` line 1 is not as `weir interface --bless` writes it"],
        ),
        (
            format!("{real}\n"),
            vec!["`main.iface` line 8 is not as `weir interface --bless` writes it"],
        ),
        // The header is part of the text: a file without it, or with it edited, differs.
        (
            body.clone(),
            vec![
                "`main.iface` line 1 is not as `weir interface --bless` writes it (its `#` header",
            ],
        ),
        (
            real.replacen("# The committed", "# My committed", 1),
            vec!["`main.iface` line 1 is not as `weir interface --bless` writes it"],
        ),
    ];
    for (text, wants) in cases {
        std::fs::write(dir.join("main.iface"), &text).expect("write iface");
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, 1, "{text}\n{err}");
        assert_eq!(err.matches("error[").count(), wants.len(), "{text}\n{err}");
        for want in wants {
            assert!(err.contains(want), "{text}\n{want}\nin\n{err}");
        }
    }
}

/// `--bless` replaces a symlinked `.iface` with a file and leaves the link's target alone.
#[cfg(unix)]
#[test]
fn package_bless_replaces_a_symlinked_iface() {
    let dir = package("package lib\n", &[("main.w", PKG_MAIN)]);
    let target = dir.join("target.txt");
    std::fs::write(&target, "precious\n").expect("write target");
    std::os::unix::fs::symlink(&target, dir.join("main.iface")).expect("symlink");
    let (code, _, err) = in_package(dir.path(), &["interface", "--bless"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        std::fs::read_to_string(&target).expect("target"),
        "precious\n"
    );
    let meta = std::fs::symlink_metadata(dir.join("main.iface")).expect("iface");
    assert!(meta.file_type().is_file());
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 0, "{err}");
}

/// `check --explain` exits as `check` does: an R-Interface is a diagnostic (exit 1), printed
/// after the explanation, and a changed signature shows both headers.
#[test]
fn package_explain_reports_package_diagnostics() {
    let dir = package("package lib\n", &[("main.w", PKG_MAIN)]);
    std::fs::write(dir.join("main.iface"), "pub fn id(x: Int) -> Bool\n").expect("write iface");
    let (code, out, err) = in_package(
        dir.path(),
        &["check", "--format", "short", "--explain", "1"],
    );
    assert_eq!(code, 1, "{out}{err}");
    assert!(!out.is_empty(), "the explanation is printed");
    assert!(
        err.contains(
            "main.w:1:1: error[R-Interface]: `id`'s signature differs from its entry in \
             `main.iface`: `- pub fn id(x: Int) -> Bool`, `+ pub fn id(x: Int) -> Int`"
        ),
        "{err}"
    );
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let (code, out, err) = in_package(
        dir.path(),
        &["check", "--format", "short", "--explain", "1"],
    );
    assert_eq!(code, 0, "{out}{err}");
}

/// `weir check --lib` checks a file without `main` (decision 634); without the flag that is
/// W-Name.
#[test]
fn check_lib_needs_no_main() {
    let src = "fn id(x: Int) -> Int { x }\n";
    let (code, out, err) = run("lib.w", src, &["check", "--lib"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let (code, _, err) = run("lib.w", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[W-Name]: no `main` function"), "{err}");
}

const PKG_DECLARED: &str = "effect Lg { tail op log(m: Str) -> Unit; }\n\
    handler L for Lg { tail log(m: Str) { event(m) } }\n\
    pub fn calm[l: Lg]() -> Unit { let u = U { x: 0 }; destroy[l] u }\n\
    pub fn outer[l: Lg]() -> Unit { calm[l]() }\n\
    pub fn still[l: Lg terminates]() -> Unit { calm[l]() }\n\
    fn main() -> Unit { with l = L { outer[l]() } }\n\
    struct U: destruct { x: Int }\n";

/// A `pub fn`'s committed entry, not its body, is what its callers read (R-Interface, decision
/// 634): `calm`'s, with one line written into it by hand, which stays above the body. A
/// scheduling point it declares is one of `outer` and `still` where the capability they supply
/// has the cause, and their entries do not declare it. `no` is no cause; a row cause `{names any}` holds
/// of no capability and `{names any ground {heap, block, io, halt, thread, foreign}}` of one that may diverge, not `still`'s `terminates` one;
/// `#i` names only a capability past the last, so `#0` reads back as nothing.
#[test]
fn package_declared_entries_are_what_callers_read() {
    let dir = package("package lib\n", &[("main.w", PKG_DECLARED)]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let blessed = std::fs::read_to_string(dir.join("main.iface")).expect("iface");
    let calm = "pub fn calm[l: Lg]() -> Unit\n  bound l: Lg any\n";
    assert!(blessed.contains(calm), "{blessed}");
    let outer = "main.w:4:1: error[R-Interface]: `outer`'s body exceeds its declaration";
    let still = "main.w:5:1: error[R-Interface]: `still`'s body exceeds its declaration";
    let unread = "main.w:3:1: error[R-Interface]: `calm`'s entry in `main.iface` does not read back: `scheduling point: #0 not quiet`";
    for (line, wants) in [
        (
            "scheduling point: l row wider than {Lg}",
            vec![outer, still],
        ),
        ("scheduling point: no", vec![]),
        ("scheduling point: l row wider than {names any}", vec![]),
        (
            "scheduling point: l row wider than {names any ground {heap, block, io, halt, thread, foreign}}",
            vec![outer],
        ),
        ("scheduling point: #0 not quiet", vec![unread]),
    ] {
        let text = blessed.replace(calm, &format!("{calm}  {line}\n"));
        std::fs::write(dir.join("main.iface"), &text).expect("write iface");
        let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
        assert_eq!(code, i32::from(!wants.is_empty()), "{line}\n{err}");
        assert_eq!(err.matches("error[").count(), wants.len(), "{line}\n{err}");
        for want in wants {
            assert!(err.contains(want), "{line}\n{want}\nin\n{err}");
        }
    }
}

/// A module of another package is loaded whole by every command, as a run loads it: an entry
/// of its committed `.iface` that does not read back is reported at its item, for its own
/// package to re-bless, by the consumer's check.
#[test]
fn package_dependency_entry_must_read_back() {
    let dir = Scratch::new("pkg-header");
    write_tree(
        dir.path(),
        &[
            ("main.weir", MOD_MAIN),
            ("lib/weir.pkg", "package lib\n"),
            ("lib/util.weir", MOD_UTIL),
            (
                "lib/util.iface",
                "pub fn answer__lib__util() -> Int\n  frobnicate\n",
            ),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains(
            "lib/util.weir:1:1: error[R-Interface]: `lib::util::answer`'s entry in \
             `lib/util.iface` does not read back: `frobnicate`: `frobnicate` is no interface \
             line; package `lib` rewrites it: `weir interface --bless lib/util.weir`"
        ),
        "{err}"
    );
}

/// What the R-Interface and R-Bound fixes write: a missing entry inserted in header order, the
/// entries one blank line apart, as a file of two entries `--bless` wrote, which checks; and
/// the `pub` default an unpublished function's caller needed, declared at its widest.
#[test]
fn package_fix_texts() {
    let src = "effect Lg { tail op log(m: Str) -> Unit; }\n\
               pub fn one(x: Int) -> Int { x }\n\
               pub fn two[l: Lg]() -> Unit { l.log(\"a\") }\n";
    let dir = package("package lib\n", &[("main.w", src)]);
    let (code, _, err) = in_package(dir.path(), &["interface", "--format", "short", "--bless"]);
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short", "--lib"]);
    assert_eq!(code, 0, "{err}");
    let three = format!("{src}pub fn three() -> Int {{ 3 }}\n");
    std::fs::write(dir.join("main.w"), three).expect("write main.w");
    let (code, out, err) = in_package(dir.path(), &["check", "--lib", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    let text = iface(
        "pub fn one(x: Int) -> Int\n\npub fn three() -> Int\n\npub fn two[l: Lg]() -> Unit\n  bound l: Lg any\n  scheduling point: l not quiet\n",
    );
    let want = format!(r#""new_text":"{}""#, text.replace('\n', "\\n"));
    assert!(out.contains(&want), "{out}");

    let src = "handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }\n\
               pub fn pause[io: Io]() -> Unit { io.readable() }\n\
               fn main() -> Unit { with io = Hop { pause[io]() } }\n";
    let dir = package("package lib\n", &[("main.w", src)]);
    let (code, _, err) = in_package(dir.path(), &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "main.w:2:14: error[R-Bound]: `pause` is `pub` with no entry in `main.iface` yet"
        ) && err.contains("declare `io: Io migrates`\n"),
        "{err}"
    );
}

/// `weir test` (systems.md §13.1, decision 1050): design §1.6 as a test under `std::sim::world`,
/// and tests that halt, unwind, run out of fuel and fail on one `coin()` path. Each test is its
/// own run, so a failing one stops none of the others; the exit code is the worst test's (9 for
/// an unwind or halt over 4 for an inconclusive run), and `--explore` holds each test to every
/// path.
const TESTS: &str = "use std::time::{Clock};
use std::rand::{Random};
use std::sim::{Draws, world};

fn backoff(tries: Int) -> Int with Clock, Random, Panic {
    let waited = 0;
    let i = 0;
    while i < tries {
        waited += Random.next() % 4;
        i += 1;
    };
    Clock.now() + waited
}

#[test]
fn backoff_waits_four() with Alloc, Panic {
    let t = world(1000, Draws::Seed(42), || backoff(3));
    if t != 1004 { Panic.panic(\"backoff\") }
}

#[test]
fn halts() with Panic {
    event(\"before\");
    Panic.panic(\"boom\")
}

#[test]
fn unwinds() with Throw<Str> {
    Throw.throw(\"thrown\")
}

#[test]
fn spins() {
    loop {}
}

#[test]
fn flips() with Panic {
    if coin() { Panic.panic(\"heads\") }
}
";

#[test]
fn test_runs_each_test() {
    let (code, out) = weir("tests.weir", TESTS, &["test"]);
    assert_eq!(code, 9, "{out}");
    assert_eq!(
        out,
        "test backoff_waits_four: ok\n\
         test halts: FAILED\n  outcome: halt \"boom\" at 24:5\n  trace: before, fatal:boom\n\
         test unwinds: FAILED\n  outcome: unwind \"thrown\"\n  trace: \n\
         test spins: FAILED\n  outcome: inconclusive (fuel limit exhausted: per-run limit 1000000; raise it with `--max-fuel <n>`, or run it compiled, with no fuel: `weir test --native`)\n  trace: \n\
         test flips: ok\n\
         5 tests: 2 passed, 3 failed\n"
    );
    let (code, out) = weir("tests.weir", TESTS, &["test", "--explore"]);
    assert_eq!(code, 9, "{out}");
    assert!(
        out.starts_with("test backoff_waits_four: ok, 1 paths\n"),
        "{out}"
    );
    assert!(
        out.contains(
            "test flips: FAILED\n  paths: 2 (all), inconclusive: 0\n  \
             outcome: every path ends in an outcome\n    value (): 1 paths\n    \
             halt \"heads\": 1 paths\n"
        ),
        "{out}"
    );
    assert!(out.ends_with("5 tests: 1 passed, 4 failed\n"), "{out}");
}

/// A failing `assert_eq` under `weir test` (decision 4885) halts with both values in the halt's
/// message by their `Debug` text (decision 10484), at the test's call, its row `Panic, Free` with
/// no `Stderr`; a passing one is `ok`.
#[test]
fn test_reports_a_failing_assert_eq_with_its_values() {
    let src = "use std::test::{assert_eq, assert_ne};\n\
               #[test]\n\
               fn sums() with Panic, Free {\n    \
                   assert_ne(1, 2);\n    \
                   assert_eq(1 + 1, 3);\n\
               }\n\
               #[test]\n\
               fn equal() with Panic, Free { assert_eq(\"a\", \"a\") }\n";
    let (code, out) = weir("t.weir", src, &["test"]);
    assert_eq!(code, 9, "{out}");
    assert_eq!(
        out,
        "test sums: FAILED\n  outcome: halt \"assert_eq failed: left 2, right 3\" at 5:5\n  \
         trace: fatal:assert_eq failed: left 2, right 3\n\
         test equal: ok\n\
         2 tests: 1 passed, 1 failed\n"
    );
}

/// The root's halt for `panic_detail` copies at most 4096 bytes of the detail and ends in `…`
/// past them; a detail of exactly 4096 bytes is whole (decision 4885).
#[test]
fn panic_detail_halt_bounds_its_detail() {
    for (n, cut) in [(4096, false), (4097, true)] {
        let src = format!(
            "fn main[p: Panic]() -> Int {{\n    let b = array_repeat(0u8, {n});\n    \
             panic_detail[p](\"m\", array_view(&b))\n}}\n"
        );
        let (code, out) = weir("t.w", &src, &["run"]);
        assert_eq!(code, 9, "{out}");
        let detail = "\u{FFFD}".repeat(4096) + if cut { "…" } else { "" };
        let want = format!("outcome: halt \"m: {detail}\" at 3:5\n");
        assert!(out.starts_with(&want), "{n}: {out}");
    }
}

/// `weir test --coins <test>=<path>` (decision 2060) replays that test on the path given, as
/// `weir run --coins` does `main`; every other test keeps its default path. A name that is no
/// test, a malformed path (the old `true`/`false` items, an item that is no plain decimal,
/// indices out of order or repeated in either space: decisions 4520, 4592), a test named twice
/// and `--explore` with it exit 2 and run nothing.
#[test]
fn test_coins_per_test() {
    let (code, out) = weir("tests.weir", TESTS, &["test", "--coins", "flips=0"]);
    assert_eq!(code, 9, "{out}");
    assert!(out.starts_with("test backoff_waits_four: ok\n"), "{out}");
    assert!(
        out.ends_with(
            "test flips: FAILED\n  outcome: halt \"heads\" at 39:17\n  trace: fatal:heads\n5 tests: 1 passed, 4 failed\n"
        ),
        "{out}"
    );
    let (code, out) = weir("tests.weir", TESTS, &["test", "--coins", "flips=(none)"]);
    assert_eq!(code, 9, "{out}");
    assert!(
        out.ends_with("test flips: ok\n5 tests: 2 passed, 3 failed\n"),
        "{out}"
    );
    let refused = [
        (
            &["test", "--coins", "nope=0"][..],
            "`--coins` names `nope`, which is no test",
        ),
        (
            &["test", "--coins", "0"][..],
            "`--coins` takes `<test>=<path>`",
        ),
        (&["test", "--coins", "flips=yes"][..], "not `yes`"),
        (
            &["test", "--coins", "flips=true"][..],
            "`--coins` takes the increasing indices of the `true` answers (`7,13`), each pause's after a `p` (`p0`), not `true`",
        ),
        (&["test", "--coins", "flips=2,1"][..], "not `1`"),
        (&["test", "--coins", "flips=1,1"][..], "not `1`"),
        (&["test", "--coins", "flips=+1"][..], "not `+1`"),
        (&["test", "--coins", "flips=0,p1,p1"][..], "not `p1`"),
        (
            &["test", "--coins", "flips=0", "--coins", "flips=(none)"][..],
            "names test `flips` twice",
        ),
        (
            &["test", "--explore", "--coins", "flips=0"][..],
            "`--explore` and `--coins` exclude each other",
        ),
    ];
    for (args, msg) in refused {
        let (code, out, err) = run("tests.weir", TESTS, args);
        assert_eq!((code, out.as_str()), (2, ""), "{args:?}: {err}");
        assert!(err.contains(msg), "{args:?}: {err}");
    }
}

/// `weir test --filter <text>` runs only the tests whose printed name contains the text, or
/// one of several (a package's test is named by its module, so `b::` selects a module's); the
/// summary then counts the tests left out. It composes with `--explore`,
/// `--coins` and a package directory. A filter no test matches, and a `--coins` naming a test
/// the filter leaves out, exit 2 and run nothing.
#[test]
fn test_filter_selects_by_name() {
    let test = |args: &[&str]| {
        let mut all = vec!["test"];
        all.extend(args);
        weir("tests.weir", TESTS, &all)
    };
    assert_eq!(
        test(&["--filter", "flips"]),
        (
            0,
            "test flips: ok\n1 tests: 1 passed, 0 failed, 4 filtered out\n".into()
        )
    );
    assert_eq!(
        test(&["--filter", "wind"]),
        (
            9,
            "test unwinds: FAILED\n  outcome: unwind \"thrown\"\n  trace: \n\
             1 tests: 0 passed, 1 failed, 4 filtered out\n"
                .into()
        )
    );
    assert_eq!(
        test(&["--filter", "flip", "--filter", "four"]),
        (
            0,
            "test backoff_waits_four: ok\ntest flips: ok\n\
             2 tests: 2 passed, 0 failed, 3 filtered out\n"
                .into()
        )
    );
    let (code, out) = test(&["--filter", "s"]);
    assert_eq!(code, 9, "{out}");
    assert!(
        out.ends_with("5 tests: 2 passed, 3 failed, 0 filtered out\n"),
        "{out}"
    );
    assert_eq!(
        test(&["--explore", "--filter", "flips"]),
        (
            9,
            "test flips: FAILED\n  paths: 2 (all), inconclusive: 0\n  \
             outcome: every path ends in an outcome\n    value (): 1 paths\n    \
             halt \"heads\": 1 paths\n\
             1 tests: 0 passed, 1 failed, 4 filtered out\n"
                .into()
        )
    );
    assert_eq!(
        test(&["--filter", "flips", "--coins", "flips=0"]),
        (
            9,
            "test flips: FAILED\n  outcome: halt \"heads\" at 39:17\n  trace: fatal:heads\n\
             1 tests: 0 passed, 1 failed, 4 filtered out\n"
                .into()
        )
    );
    let refused = [
        (
            &["test", "--filter", "nope"][..],
            "weir: `--filter` matches no test of the program\n",
        ),
        (
            &[
                "test", "--filter", "flips", "--filter", "nope", "--coins", "halts=0",
            ][..],
            "weir: `--coins` names test `halts`, which `--filter` leaves out\n",
        ),
        (
            &["test", "--filter", "flips", "--coins", "nope=0"][..],
            "weir: `--coins` names `nope`, which is no test of the program\n",
        ),
    ];
    for (args, msg) in refused {
        assert_eq!(
            run("tests.weir", TESTS, args),
            (2, String::new(), msg.to_string()),
            "{args:?}"
        );
    }
    let (code, out, err) = run("none.weir", "fn main() {}\n", &["test", "--filter", "x"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");

    let dir = package(
        "package demo\n",
        &[
            ("a.weir", "#[test]\nfn one() {}\n\n#[test]\nfn two() {}\n"),
            ("b.weir", "#[test]\nfn three() {}\n"),
        ],
    );
    let (code, out, err) = weir_in(dir.path(), &["test", "--filter", "b::", "."]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "test demo::b::three: ok\n1 tests: 1 passed, 0 failed, 2 filtered out\n"
        ),
        "{err}"
    );
}

/// `weir test <dir>` walks each directory of the package once: two links of a directory to
/// itself (`sub/l0 -> .`, `sub/l1 -> .`) end the walk at once, and the module is named by its
/// real path, not one through a link.
#[cfg(unix)]
#[test]
fn test_of_a_package_walks_a_link_cycle_once() {
    let dir = package("package demo\n", &[]);
    std::fs::create_dir(dir.join("sub")).expect("mkdir");
    std::fs::write(dir.join("sub/x.weir"), "#[test]\nfn one() {}\n").expect("write");
    for link in ["sub/l0", "sub/l1"] {
        std::os::unix::fs::symlink(".", dir.join(link)).expect("symlink");
    }
    let (code, out, err) = weir_in(dir.path(), &["test", "."]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "test demo::sub::x::one: ok\n1 tests: 1 passed, 0 failed\n"
        ),
        "{err}"
    );
}

/// `weir test`'s exit codes over the worst test: 0 when every test passes (or there is none),
/// 4 when the worst ran out of fuel; a `.w` program's `#[test]` runs as a surface one's does.
/// A test file needs no `main`, which `weir check` still asks of a program.
#[test]
fn test_exit_codes() {
    let src = "#[test]\nfn spins() {\n    loop {}\n}\n\n#[test]\nfn ok() {}\n";
    let (code, out) = weir("spin.weir", src, &["test", "--format", "short"]);
    assert_eq!(code, 4, "{out}");
    assert!(
        out.ends_with("test ok: ok\n2 tests: 1 passed, 1 failed\n"),
        "{out}"
    );
    let (code, out) = weir(
        "none.weir",
        "fn main() {}\n",
        &["test", "--format", "short"],
    );
    assert_eq!((code, out.as_str()), (0, "0 tests: 0 passed, 0 failed\n"));
    let (code, out) = weir(
        "ok.weir",
        "#[test]\nfn ok() {}\n",
        &["test", "--format", "short", "--explore"],
    );
    assert_eq!(
        (code, out.as_str()),
        (0, "test ok: ok, 1 paths\n1 tests: 1 passed, 0 failed\n")
    );
    let core = "#[test]\nfn t[p: Panic]() -> Unit { p.panic(\"core\") }\n";
    let (code, out) = weir("core.w", core, &["test", "--format", "short"]);
    assert_eq!(code, 9, "{out}");
    assert!(
        out.starts_with("test t: FAILED\n  outcome: halt \"core\" at 2:28\n"),
        "{out}"
    );
    let (code, _, err) = run(
        "ok.weir",
        "#[test]\nfn ok() {}\n",
        &["check", "--format", "short"],
    );
    assert_eq!(code, 1);
    assert_eq!(
        err,
        "ok.weir:1:1: error[W-Name]: no `main` function (this file has `#[test]` functions: weir test)\n"
    );
    let (code, _, err) = run("core.w", core, &["kernel", "--format", "short"]);
    assert_eq!(code, 2);
    assert!(
        err.contains("outside the fragment: `#[test]` function"),
        "{err}"
    );
}

/// `weir kernel` leaves out a handler R-Spawn clause 25 may refuse, which `KW.check` does not
/// transcribe: one given a capability, with a field naming a region beside a borrow field
/// (decision 16503). Given none it stays inside, as `weir check` accepts it.
#[test]
fn kernel_leaves_out_a_handler_judged_as_a_call() {
    let program = |caps: &str, given: &str, clause: &str| {
        format!(
            "struct Node: forget copy {{ v: Int }}\neffect Go {{ tail op go() -> Unit; }}\nhandler I for Go {{ tail go() {{ () }} }}\nhandler H{caps}(p: &Node, n: Ref[_] Node) for Go {{ tail go() {{ {clause}let n = self.n; n.v = 9 }} }}\nfn main[al: Alloc]() -> Int {{\n    let a = arena[al]();\n    let y = alloc_ref(a, Node {{ v: 1 }});\n    with i = I {{ i.go(); with g = H{given}(&*y, y) {{ g.go() }} }};\n    y.v\n}}\n"
        )
    };
    let given = program("[i: Go]", "[i]", "i.go(); ");
    let (code, _, err) = run("given.w", &given, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("8:26: error[R-Spawn]: `H` writes"), "{err}");
    let (code, _, err) = run("given.w", &given, &["kernel"]);
    assert_eq!(
        (code, err.as_str()),
        (
            2,
            "outside the fragment: a handler naming a region beside a borrow field (R-Spawn clause 15) at given.w:4\n"
        )
    );
    let alone = program("", "", "");
    let (code, _, err) = run("alone.w", &alone, &["check"]);
    assert_eq!(code, 0, "{err}");
    let (code, _, err) = run("alone.w", &alone, &["kernel"]);
    assert_eq!(code, 0, "{err}");
}

/// `weir kernel` refuses a program R-UnusedCap rejects, which the model does not state, at the
/// unused parameter's line, and exports it once the parameter goes (kills `src/cli.rs: replace
/// unused_caps -> Vec<crate::syntax::Span> with vec![]`).
#[test]
fn kernel_refuses_an_unused_capability_parameter() {
    let unused = "fn f[p: Panic]() -> Int { 1 }\nfn main[p: Panic]() -> Int { f[p]() }\n";
    let (code, out, err) = run("unused.w", unused, &["kernel"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert_eq!(
        err,
        "outside the fragment: unused capability parameter (R-UnusedCap) at unused.w:1\n"
    );
    let used = "fn f() -> Int { 1 }\nfn main() -> Int { f() }\n";
    let (code, out, err) = run("used.w", used, &["kernel"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with('{'), "{out}");
}

/// `weir kernel` keeps a program outside at each call W-Type clause 13's capability sentence
/// refuses, its recursion growing the forwarding handler it installs (decision 15430): the model
/// has no capability graph. Each growing call is named, by the export and by `--coverage`, in
/// Core W and in a surface program; one forwarding handler installed once, outside the
/// recursion, is not refused for it (kills `growing_supplies -> Vec<Span>` with `vec![]` and
/// with `vec![Default::default()]`).
#[test]
fn kernel_keeps_growing_recursions_outside() {
    let root = Path::new(ROOT);
    let grows = "tests/corpus/reject/R-forward-recursion-grows.w";
    let surface = "tests/surface/reject/W-type-forward-recursion-grows.weir";
    for (path, line) in [(grows, 10), (surface, 16)] {
        let (code, out, err) = weir_in(root, &["kernel", path]);
        assert_eq!(
            (code, out.as_str(), err),
            (
                2,
                "",
                format!(
                    "outside the fragment: instance-growing recursion (W-Type clause 13) at {path}:{line}\n"
                )
            )
        );
    }
    let (code, out, err) = weir_in(root, &["kernel", "--coverage", grows]);
    assert_eq!((code, err.as_str()), (0, ""));
    let why = "instance-growing recursion (W-Type clause 13)";
    assert_eq!(
        out,
        format!(
            "fn lvl ({grows}:8): outside\n  {why} ({grows}:10)\n\
             fn deep ({grows}:14): outside\n  {why} ({grows}:15)\n\
             fn main ({grows}:17): outside\n  via fn `lvl` ({grows}:8): {why} ({grows}:10)\n  \
             via fn `deep` ({grows}:14): {why} ({grows}:15)\ninside: 0 of 3 functions\n"
        )
    );
    let once = "tests/corpus/accept/A-forward-recursion-one-instance.w";
    let (code, out, err) = weir_in(root, &["kernel", "--coverage", once]);
    assert_eq!((code, err.as_str()), (0, ""));
    assert!(
        out.contains("closure") && !out.contains("instance-growing"),
        "{out}"
    );
}

/// An inline hint is native code's alone: `weir kernel` and `weir interface` of a program with
/// hints on a function, a generic one, a `pub` one and a clause of each kind print what they
/// print of the program without them (written on the same lines, so every line number agrees).
#[test]
fn kernel_and_interface_drop_inline_hints() {
    let hinted = "effect Ask { tail op get(x: Int) -> Int; fallible op half(x: Int) -> Int; once op hop() -> Unit; linear op step() -> Unit; }\n\
                  handler H for Ask {\n\
                  #[inline(always)] tail get(x: Int) { x +% 1 }\n\
                  #[inline(never)] fallible half(x: Int) { x +% x }\n\
                  #[inline] once hop() cont k { resume k(()) }\n\
                  #[inline(never)] linear step() cont k { resume k(()) }\n\
                  }\n\
                  handler Catch for Throw { #[inline] raise throw(m: Str) { () } }\n\
                  #[inline] fn id<T>(x: T) -> T { x }\n\
                  #[inline(always)] pub fn twice(x: Int) -> Int { x +% x }\n\
                  #[inline(never)] fn ask[a: Ask](x: Int) -> Int { a.hop(); a.step(); a.half(a.get(x)) }\n\
                  fn quit[t: Throw]() -> Unit { t.throw(\"done\") }\n\
                  fn main() -> Int { with c = Catch { quit[c]() }; twice(with h = H { ask[h](id<Int>(5)) }) }\n";
    let plain = ["#[inline] ", "#[inline(always)] ", "#[inline(never)] "]
        .iter()
        .fold(hinted.to_string(), |s, h| s.replace(h, ""));
    assert!(!plain.contains("#["), "{plain}");
    for args in [&["kernel"][..], &["interface"]] {
        let (code, out, err) = run("hinted.w", hinted, args);
        assert_eq!(code, 0, "{args:?}: {err}");
        assert_eq!((code, out, err), run("hinted.w", &plain, args), "{args:?}");
    }
}

/// `weir interface --since` classes an inline hint added to a function `body`: its text
/// changed, and nothing a caller is checked against did.
#[test]
fn interface_since_classes_a_hint_edit_body() {
    let dir = Scratch::new("cli-since-hint");
    let (repo, home) = (dir.join("repo"), dir.join("cache"));
    std::fs::create_dir_all(&repo).expect("mkdir");
    let file = repo.join("hint.w");
    let base = "fn helper(x: Int) -> Int { x +% 1 }\npub fn g(x: Int) -> Int { helper(x) }\nfn main() -> Int { g(1) }\n";
    std::fs::write(&file, base).expect("write");
    let first = commit_all(&repo, "no hints");
    let hinted = (base.replace("fn helper", "#[inline(always)]\nfn helper"))
        .replace("pub fn g", "#[inline(never)]\npub fn g");
    std::fs::write(&file, hinted).expect("write");
    let (code, out, err) = weir_home(&repo, &home, &["interface", "--since", &first, "hint.w"]);
    let want = format!(
        "body      fn helper(x: Int) -> Int\nbody      pub fn g(x: Int) -> Int\n2 items differ from {first}\n"
    );
    assert_eq!((code, out.as_str()), (0, want.as_str()), "{err}");
}

/// Each misplaced inline hint's W-Parse says what is wrong and what to write, at the line its
/// corpus case pins.
#[test]
fn misplaced_inline_hints_say_why() {
    let item = |what: &str, attr: &str| {
        format!(
            "error[W-Parse]: an inline hint marks a function or a handler clause, not {what} item: remove `{attr}`"
        )
    };
    let cases = [
        (include_str!("corpus/reject/R-inline-hint-on-struct.w"), "5:1", item("a `struct`", "#[inline]")),
        (include_str!("corpus/reject/R-inline-hint-on-enum.w"), "5:1", item("an `enum`", "#[inline(always)]")),
        (include_str!("corpus/reject/R-inline-hint-on-const.w"), "5:1", item("a `const`", "#[inline]")),
        (include_str!("corpus/reject/R-inline-hint-on-effect.w"), "5:1", item("an `effect`", "#[inline(never)]")),
        (include_str!("corpus/reject/R-inline-hint-on-limit.w"), "5:1", item("a `limit`", "#[inline]")),
        (include_str!("corpus/reject/R-inline-hint-on-handler.w"), "6:1", item("a `handler`", "#[inline]")),
        (include_str!("corpus/reject/R-inline-hint-on-canon.w"), "7:1", item("a `canon`", "#[inline]")),
        (
            include_str!("corpus/reject/R-inline-hint-on-extern.w"),
            "5:1",
            "error[W-Parse]: an `extern` function takes no inline hint: its body is the interpreter's model, which a linked build replaces with the foreign function, so a hint would hold in one build and not in another; remove `#[inline(never)]`".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-before-brace.w"),
            "8:5",
            "error[W-Parse]: an inline hint marks the clause after it, and none follows: remove `#[inline]`".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-after-pub.w"),
            "5:5",
            "error[W-Parse]: an attribute comes before `pub`, not after it: move it before `pub`".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-at-end.w"),
            "6:1",
            "error[W-Parse]: an inline hint marks the function after it, and none follows: remove `#[inline(never)]`".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-bad-argument.w"),
            "5:10",
            "error[W-Parse]: `inline` takes `always` or `never` in parentheses: write `#[inline]`, `#[inline(always)]` or `#[inline(never)]`".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-twice.w"),
            "6:1",
            "error[W-Parse]: a second inline hint: an item or clause takes one of `#[inline]`, `#[inline(always)]`, `#[inline(never)]` and `#[cold]`; keep the one you mean".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-twice-on-clause.w"),
            "8:5",
            "error[W-Parse]: a second inline hint: an item or clause takes one of `#[inline]`, `#[inline(always)]`, `#[inline(never)]` and `#[cold]`; keep the one you mean".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-clause-test.w"),
            "7:5",
            "error[W-Parse]: a handler clause takes no attribute but an inline hint: `#[inline]`, `#[inline(always)]`, `#[inline(never)]` or `#[cold]`".to_string(),
        ),
        (
            include_str!("corpus/reject/R-inline-hint-on-finally.w"),
            "8:5",
            "error[W-Parse]: an inline hint marks a handler clause, not a `finally` block: remove `#[inline]`".to_string(),
        ),
    ];
    for (src, at, want) in cases {
        let (code, _, err) = run("hint.w", src, &["check", "--format", "short"]);
        assert_eq!(
            (code, err.as_str()),
            (1, format!("hint.w:{at}: {want}\n").as_str()),
            "{src}"
        );
    }
}

/// `main` and a `#[test]` function take a hint like any function (ruling 6 as amended): a
/// hinted test, the hint on either side of `#[test]`, runs under `weir test`.
#[test]
fn a_hinted_test_runs() {
    let src = "#[inline]\n#[test]\nfn a() -> Unit { () }\n#[test]\n#[inline(never)]\nfn b() -> Unit { () }\n";
    let (code, out) = weir("hinted-test.w", src, &["test", "--format", "short"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("test a: ok") && out.contains("test b: ok"),
        "{out}"
    );
}

/// An attribute's word and a hint's argument name no imported item: `use … as never` and
/// `use … as test` leave `#[inline(never)]` and `#[test]` alone, while the alias still names
/// the item elsewhere.
#[test]
fn an_import_alias_leaves_attribute_words_alone() {
    for src in [
        "use std::buf::{Buf as never};\n#[inline(never)]\nfn f(b: &never<Int>) -> Int { 0 }\nfn main() -> Int { 0 }\n",
        "use std::buf::{Buf as test};\n#[test]\nfn t() -> Unit { () }\nfn f(b: &test<Int>) -> Int { 0 }\nfn main() -> Int { 0 }\n",
        "use std::buf::{Buf as inline};\n#[inline]\nfn f(b: &inline<Int>) -> Int { 0 }\nfn main() -> Int { 0 }\n",
    ] {
        let (code, _, err) = run("alias.w", src, &["check", "--format", "short"]);
        assert_eq!((code, err.as_str()), (0, ""), "{src}");
    }
}

/// `weir kernel --coverage` reports per function whether it is inside the fragment: every
/// function of a program `weir kernel` exports is; one outside lists each construct its own
/// declaration holds, each one an item it reaches holds (`via`), and what no item holds
/// (`program`), where `weir kernel` names only the first; an unused capability parameter is its
/// function's.
#[test]
fn kernel_coverage_reports_each_function() {
    let inside = "fn f() -> Int { 1 }\nfn main() -> Int { f() }\n";
    let (code, out, err) = run("in.w", inside, &["kernel", "--coverage"]);
    assert_eq!((code, err.as_str()), (0, ""));
    assert_eq!(
        out,
        "fn f (in.w:1): inside\nfn main (in.w:2): inside\ninside: 2 of 2 functions\n"
    );
    let outside = "fn g() -> Int { 1 }\nfn h() -> Int { return 2 }\nfn u[p: Panic]() -> Int { 1 }\n\
                   fn main[p: Panic]() -> Int { let a = g(); let b = u[p](); h() }\n";
    let (code, out, err) = run("out.w", outside, &["kernel", "--coverage"]);
    assert_eq!((code, err.as_str()), (0, ""));
    assert_eq!(
        out,
        "fn g (out.w:1): inside\n\
         fn h (out.w:2): outside\n  `return` (out.w:2)\n\
         fn u (out.w:3): outside\n  unused capability parameter (R-UnusedCap) (out.w:3)\n\
         fn main (out.w:4): outside\n  \
         via fn `h` (out.w:2): `return` (out.w:2)\n  \
         via fn `u` (out.w:3): unused capability parameter (R-UnusedCap) (out.w:3)\n\
         inside: 1 of 4 functions\n"
    );
    let (code, _, err) = run("out.w", outside, &["kernel"]);
    assert_eq!(
        (code, err.as_str()),
        (
            2,
            "outside the fragment: unused capability parameter (R-UnusedCap) at out.w:3\n"
        )
    );
    // A surface program reads std's committed interfaces alone, which the export admits
    // (decision 9221).
    let (code, out, _) = run("m.weir", "fn main() {}\n", &["kernel", "--coverage"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "fn main (m.weir:1): inside\ninside: 1 of 1 functions\n")
    );
}

/// `weir kernel --coverage`'s whole-program flags read the program as it elaborates, without the
/// std items it does not reach (surface.md §11): a tracked owner beside no struct with a `home`
/// field among the items `main` reaches keeps `main` inside, as `weir kernel` exports it. With
/// the whole of std lowered, a std struct nothing reaches had kept it outside.
#[test]
fn kernel_coverage_reads_the_program_as_it_elaborates() {
    let path = "tests/surface/accept/A-tracked-destroy-caps.weir";
    let (code, out, err) = weir_in(Path::new(ROOT), &["kernel", "--coverage", path]);
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (
            0,
            format!("fn main ({path}:6): inside\ninside: 1 of 1 functions\n").as_str(),
            ""
        )
    );
    let (code, _, err) = weir_in(Path::new(ROOT), &["kernel", path]);
    assert_eq!(code, 0, "{err}");
}

/// `weir kernel` writes a surface program's own items and, of the std modules it loads, only the
/// items they reach, as `weir check` checks them (decision 9220): `main` reaching std's `assert`
/// exports it and none of `std::test`'s generic items, and a program reaching one stops there.
#[test]
fn kernel_cuts_std_to_reach() {
    let src = "use std::test::{assert};\n\nfn main() -> Int with Panic {\n    assert(1 < 2, \"ok\");\n    0\n}\n";
    let (code, out, err) = run("a.weir", src, &["kernel"]);
    assert_eq!((code, err.as_str()), (0, ""));
    assert!(out.contains(r#""name":"assert__std__test""#), "{out}");
    assert!(!out.contains("assert_eq__std__test"), "{out}");
    // `assert_eq`'s `T: Eq` reaches `std::cmp`'s generic `Eq` (std/cmp.weir:92).
    let src = "use std::test::{assert_eq};\n\nfn main() -> Int with Panic, Alloc {\n    assert_eq(1, 1);\n    0\n}\n";
    let (code, _, err) = run("b.weir", src, &["kernel"]);
    assert_eq!(
        (code, err.as_str()),
        (
            2,
            "outside the fragment: generic `effect` at <std>/cmp.weir:92\n"
        )
    );
}

/// The census follows what each function names: a generic struct through its type (its `T`
/// field no construct of its own), a handler through `with` and its effect through the
/// capability, an enum through a variant; it goes on into an outside type's arguments (`Ptr`'s
/// `u8`) and an outside expression's operands (a `loop`'s literals, noted once), and names a
/// repeated or built-in item name at its item.
#[test]
fn kernel_coverage_follows_names_and_goes_on() {
    let src = "struct W<T>: forget { w: T }\n\
               enum Sel: forget { A, B }\n\
               effect Lg { tail op log(n: Int) -> Int; }\n\
               handler H for Lg { tail log(n: Int) { let h = 'h'; n } }\n\
               const C: char = 'c';\n\
               fn wrap() -> W<Int> { W<Int> { w: 1 } }\n\
               fn sel() -> Sel { A }\n\
               fn lg() -> Int { with l = H { l.log(1) } }\n\
               fn ch() -> Int { let c = C; 1 }\n\
               fn pt(q: Ptr[heap] u8) -> Int { 1 }\n\
               fn lp(n: Int) -> Int { if n > 0 { n } else { loop { let x = 'a'; let y = 'b'; } } }\n\
               fn main() -> Int { let a = wrap(); let b = sel(); let c = lg(); ch() }\n";
    let (code, out, err) = run("c.w", src, &["kernel", "--coverage"]);
    assert_eq!((code, err.as_str()), (0, ""));
    assert_eq!(
        out,
        "fn wrap (c.w:6): outside\n  \
         a repeated or built-in item name `wrap` (c.w:6)\n  \
         type parameter or generic type (c.w:6)\n  \
         type argument (c.w:6)\n  \
         via struct `W` (c.w:1): generic `struct` (c.w:1)\n\
         fn sel (c.w:7): inside\n\
         fn lg (c.w:8): outside\n  via handler `H` (c.w:4): character literal (c.w:4)\n\
         fn ch (c.w:9): outside\n  `const` `C` of type `char` (c.w:9)\n\
         fn pt (c.w:10): outside\n  `Ptr` type (c.w:10)\n  `u8` type (c.w:10)\n\
         fn lp (c.w:11): outside\n  `loop` (c.w:11)\n  character literal (c.w:11)\n\
         fn main (c.w:12): outside\n  \
         `wrap()` (c.w:12)\n  \
         via struct `W` (c.w:1): generic `struct` (c.w:1)\n  \
         via handler `H` (c.w:4): character literal (c.w:4)\n  \
         via fn `wrap` (c.w:6): a repeated or built-in item name `wrap` (c.w:6)\n  \
         via fn `wrap` (c.w:6): type parameter or generic type (c.w:6)\n  \
         via fn `wrap` (c.w:6): type argument (c.w:6)\n  \
         via fn `ch` (c.w:9): `const` `C` of type `char` (c.w:9)\n\
         inside: 1 of 7 functions\n"
    );
}

/// A package's diagnostics (R-Interface here) are `weir check`'s: `weir elaborate --format json`
/// does not compute them, and `weir kernel --coverage` names the package's interfaces, which no
/// item holds (kills `src/cli.rs`: delete the match arm `Command::Elaborate |
/// Command::Kernel{..} | Command::Diagnostics(Scope::Elaboration)` in `command`).
#[test]
fn package_diagnostics_are_not_elaborations() {
    let dir = package("package lib\n", &[("main.w", PKG_MAIN), ("main.iface", "")]);
    let (code, _, err) = in_package(dir.path(), &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[R-Interface]"), "{err}");
    let (code, out, err) = in_package(dir.path(), &["elaborate", "--format", "json"]);
    assert_eq!((code, out.as_str()), (0, "{\"diagnostics\":[]}\n"), "{err}");
    let (code, out, _) = in_package(dir.path(), &["kernel", "--coverage"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "fn id (main.w:1): outside\n  program: package interfaces\n\
             fn main (main.w:2): outside\n  program: package interfaces\n\
             inside: 0 of 2 functions\n"
        )
    );
}

/// `weir test` checks the program first: an S-Test removes the test, which is listed `not run`
/// with its error; a test's row the root does not supply (W-Root, as at `main`) is an error of
/// its declaration, which keeps every test from running.
#[test]
fn test_rejects_before_running() {
    let src = "#[test]\npub fn t() {}\n\nfn main() {}\n";
    let (code, out, err) = run("pub.weir", src, &["test", "--format", "short"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test t: not run: it has an error: S-Test at pub.weir:1:1\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        )
    );
    assert_eq!(
        err,
        "pub.weir:1:1: error[S-Test]: test `t` may not be `pub`\n"
    );
    let src =
        "use std::time::{Clock};\n\n#[test]\nfn t() with Clock {\n    let _n = Clock.now();\n}\n";
    let (code, out, err) = run("clock.weir", src, &["test", "--format", "short"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test t: not run: the program has an error no test runs around: W-Root at clock.weir:4:13\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        )
    );
    assert_eq!(
        err,
        "clock.weir:4:13: error[W-Root]: the root supplies no handler for `Clock`\n"
    );
}

/// The outside review's program (round r11349): a function no test calls is ill-typed and a
/// test is valid. The test runs and passes, the error is printed, and the run exits 1; a test
/// calling the function is named `not run`, with the error and the item it reaches it through,
/// whether the error is the check's (W-Type) or the elaboration's, which leaves the function
/// without its body (S-Name).
#[test]
fn test_runs_the_tests_whose_reach_checked_and_names_the_rest_not_run() {
    let src = "fn broken() -> Int {\n    let x: Int = true;\n    x\n}\n\n\
               fn helper() -> Int {\n    2\n}\n\n\
               #[test]\nfn passes() {\n    let y = helper();\n}\n";
    let (code, out, err) = run("review.weir", src, &["test", "--format", "short"]);
    assert_eq!(
        (code, out.as_str()),
        (1, "test passes: ok\n1 tests: 1 passed, 0 failed\n"),
        "{err}"
    );
    assert!(err.contains("expected `Int`, found `Bool`"), "{err}");
    let calls = format!("{src}\n#[test]\nfn calls() {{\n    let z = broken();\n}}\n");
    let (code, out, err) = run("review.weir", &calls, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test passes: ok\n\
             test calls: not run: it reaches `broken`, which has an error: W-Type at review.weir:2:18\n\
             2 tests: 1 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let unknown = calls.replace("let x: Int = true;\n    x", "nosuch()");
    let (code, out, err) = run("review.weir", &unknown, &["test", "--format", "short"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test passes: ok\n\
             test calls: not run: it reaches `broken`, which has an error: S-Name at review.weir:2:5\n\
             2 tests: 1 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    assert!(err.contains("unknown function `nosuch`"), "{err}");
    // An error at a body's first byte, a body with no value, is the body's.
    let empty = calls.replace("let x: Int = true;\n    x", "");
    let (code, out, err) = run("review.weir", &empty, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test passes: ok\n\
             test calls: not run: it reaches `broken`, which has an error: W-Type at review.weir:1:20\n\
             2 tests: 1 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    // A test whose own body has the error, one reaching a function the elaboration left without
    // its body because it reads a `const` reaching a body left out, and a clean one, which the
    // removed `const` keeps from running.
    let own = "fn broken() -> Int {\n    nosuch()\n}\n\nconst C: Int = broken();\n\n\
               fn reads() -> Int {\n    C\n}\n\n\
               #[test]\nfn through_a_const() {\n    let n = reads();\n}\n\n\
               #[test]\nfn itself() {\n    let b: Bool = 1;\n}\n\n\
               #[test]\nfn clean() {}\n";
    let (code, out, err) = run("own.weir", own, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test through_a_const: not run: it reaches `reads`, which the errors above left without its body\n\
             test itself: not run: it has an error: W-Type at own.weir:18:19\n\
             test clean: not run: the errors above removed declarations, so a name may resolve to another item\n\
             3 tests: 0 passed, 0 failed, 3 not run\n"
        ),
        "{err}"
    );
}

/// Tests reaching rejected code, each blocked by its own: a function called directly or through
/// two calls, a handler's clause run through the capability the test installs, a trait `impl`
/// resolved canonically in a generic function, and a struct's drop body; a test reaching none of
/// them runs.
const REACHES: &str = "effect Ask {\n    fn ask() -> Int;\n}\n\n\
    handler Bad for Ask {\n    fn ask() {\n        let x: Int = true;\n        x\n    }\n}\n\n\
    trait Size {\n    fn size(&self) -> Int;\n}\n\n\
    struct P {\n    v: Int,\n}\n\n\
    impl Size for P {\n    fn size(&self) -> Int {\n        let x: Int = true;\n        x\n    }\n}\n\n\
    struct D {\n    v: Int,\n} drop {\n    let x: Int = true;\n}\n\n\
    fn broken() -> Int {\n    let x: Int = true;\n    x\n}\n\n\
    fn mid() -> Int {\n    broken()\n}\n\n\
    fn top() -> Int {\n    mid()\n}\n\n\
    fn uses() -> Int with Ask {\n    ask()\n}\n\n\
    fn measure<T: Size>(t: &T) -> Int {\n    t.size()\n}\n\n\
    fn fine() -> Int {\n    3\n}\n\n\
    #[test]\nfn direct() {\n    let a = broken();\n}\n\n\
    #[test]\nfn through_two_calls() {\n    let a = top();\n}\n\n\
    #[test]\nfn through_a_clause() {\n    with Bad {\n        let v = uses();\n    }\n}\n\n\
    #[test]\nfn through_an_impl() {\n    let p = P { v: 1 };\n    let n = measure(&p);\n}\n\n\
    #[test]\nfn through_a_drop() {\n    let d = D { v: 1 };\n}\n\n\
    #[test]\nfn clean() {\n    let n = fine();\n}\n";

/// The lines `REACHES`'s blocked tests print, whatever runs the rest.
const REACHES_BLOCKED: &str = "test direct: not run: it reaches `broken`, which has an error: W-Type at reaches.weir:34:18\n\
    test through_two_calls: not run: it reaches `broken`, which has an error: W-Type at reaches.weir:34:18\n\
    test through_a_clause: not run: it reaches `Bad`, which has an error: W-Type at reaches.weir:7:22\n\
    test through_an_impl: not run: it reaches `impl Size for P`, which has an error: W-Type at reaches.weir:22:22\n\
    test through_a_drop: not run: it reaches `D`, which has an error: W-Type at reaches.weir:30:18\n";

#[test]
fn test_does_not_run_a_test_that_reaches_a_rejected_function() {
    let (code, out, err) = run("reaches.weir", REACHES, &["test", "--format", "short"]);
    assert_eq!(
        (code, out),
        (
            1,
            format!("{REACHES_BLOCKED}test clean: ok\n6 tests: 1 passed, 0 failed, 5 not run\n")
        ),
        "{err}"
    );
    assert_eq!(
        err.matches("expected `Int`, found `Bool`").count(),
        4,
        "{err}"
    );
    // Under a filter the summary counts what it selects.
    let filter = ["test", "--filter", "a_clause", "--filter", "a_drop"];
    let (code, out, err) = run("reaches.weir", REACHES, &filter);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test through_a_clause: not run: it reaches `Bad`, which has an error: W-Type at reaches.weir:7:22\n\
             test through_a_drop: not run: it reaches `D`, which has an error: W-Type at reaches.weir:30:18\n\
             2 tests: 0 passed, 0 failed, 2 not run, 4 filtered out\n"
        ),
        "{err}"
    );
}

/// No test runs when no Core W exists (a parse error), and every test is named `not run` when
/// an `S-` error outside every body removes a declaration (here a function, for its row's
/// unknown effect) or the check reports an error of a declaration (a field's unknown type, a
/// name declared twice, a package's stale interface): each is the program's.
#[test]
fn test_runs_nothing_on_a_parse_error_or_a_declaration_error() {
    let clean = "\n#[test]\nfn clean() {}\n";
    let parse = format!("fn broken( {{\n{clean}");
    let (code, out, err) = run("parse.weir", &parse, &["test", "--format", "short"]);
    assert_eq!((code, out.as_str()), (1, ""));
    assert!(err.contains("S-Parse"), "{err}");
    let src = format!("fn sig() -> Int with Nosuch {{\n    1\n}}\n{clean}");
    let (code, out, err) = run("removed.weir", &src, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test clean: not run: the program has an error no test runs around: S-Name at removed.weir:1:22\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let src = format!("struct S {{\n    v: Nosuch,\n}}\n{clean}");
    let (code, out, err) = run("decl.weir", &src, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test clean: not run: the program has an error no test runs around: W-Name at decl.weir:2:8\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    // A declaration's error is the program's, though it starts where a body ends.
    let twice = "fn h() -> Int { 1 }fn h() -> Int { 2 }\n#[test]\nfn t() -> Unit { () }\n";
    let (code, out, err) = run("twice.w", twice, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test t: not run: the program has an error no test runs around: W-Name at twice.w:1:20\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let main = "pub fn id(x: Int) -> Int { x }\n#[test]\nfn t() -> Unit { () }\n";
    let dir = package("package lib\n", &[("main.w", main), ("main.iface", "")]);
    let (code, out, err) = in_package(dir.path(), &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test t: not run: the program has an error no test runs around: R-Interface at main.w:1:1\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
}

/// `--explore` and `--native` run the tests `weir test` runs around the same errors.
#[test]
fn test_explore_takes_the_same_partition() {
    let (code, out, err) = run("reaches.weir", REACHES, &["test", "--explore"]);
    assert_eq!(
        (code, out),
        (
            1,
            format!(
                "{REACHES_BLOCKED}test clean: ok, 1 paths\n6 tests: 1 passed, 0 failed, 5 not run\n"
            )
        ),
        "{err}"
    );
    let (code, out, err) = run("reaches.weir", REACHES, &["test", "--native"]);
    assert_eq!(
        (code, out),
        (
            1,
            format!("{REACHES_BLOCKED}test clean: ok\n6 tests: 1 passed, 0 failed, 5 not run\n")
        ),
        "{err}"
    );
}

/// Each `not run` line of `out`, `weir test`'s output on `src` saved as `name`, names an error
/// `weir check --lib --format json` reports, by rule and position: never one the run did not print.
fn not_run_causes_are_printed(name: &str, src: &str, out: &str) {
    let (_, json) = weir(name, src, &["check", "--lib", "--format", "json"]);
    let json = weir::json::Json::parse(&json).expect("json");
    let ds = (json.get("diagnostics").and_then(|d| d.as_arr())).expect("list");
    fn text(j: Option<&weir::json::Json>) -> &str {
        j.and_then(|j| j.as_str()).expect("text")
    }
    fn number(j: Option<&weir::json::Json>) -> i64 {
        j.and_then(|j| j.as_i64()).expect("number")
    }
    let printed: Vec<String> = (ds.iter())
        .map(|d| {
            let p = d.get("primary");
            format!(
                "{} at {}:{}:{}",
                text(d.get("code")),
                text(p.and_then(|p| p.get("file"))),
                number(p.and_then(|p| p.get("line"))),
                number(p.and_then(|p| p.get("col")))
            )
        })
        .collect();
    for line in out.lines().filter(|l| l.contains(": not run: ")) {
        if let Some((_, cause)) = line.rsplit_once(": ")
            && cause.contains(" at ")
        {
            assert!(
                printed.iter().any(|p| p == cause),
                "{line}\nnot in {printed:?}"
            );
        }
    }
}

/// The review's programs (round r11349): one helper body's `S-` error makes elaboration remove
/// a `const` whose initialiser reaches it, and with it an inherent `impl` (`S::N` then reads the
/// trait's `N`, `s.kind()` calls the trait's method) or a trait `impl` and, by a cascade
/// `S-Cap`, the function `choice` (`choice(3)` then calls the prelude's built-in). Each test
/// would pass against what is left, and fails against the program written, once the error is
/// gone: a removed declaration keeps every test from running.
const REDIRECTED: [(&str, &str, &str); 3] = [
    (
        "assoc.weir",
        r#"use std::test::{assert_eq};

trait Named {
    const N: Int = 1;
}

struct S {
    v: Int,
}

impl Named for S {}

impl S {
    const N: Int = helper();
}

fn helper() -> Int {
    nosuch();
    2
}

#[test]
fn reads_n() with Panic, Free {
    assert_eq(S::N, 1);
}
"#,
        "assert_eq failed: left 2, right 1",
    ),
    (
        "meth.weir",
        r#"use std::test::{assert_eq};

trait Kind {
    fn kind(&self) -> Int;
}

struct S: copy {
    v: Int,
}

impl Kind for S {
    fn kind(&self) -> Int {
        1
    }
}

impl S {
    const LIMIT: Int = limit();

    fn kind(&self) -> Int {
        2
    }
}

fn limit() -> Int {
    nosuch();
    8
}

#[test]
fn which() with Panic, Free {
    let s = S { v: 0 };
    assert_eq(s.kind(), 1);
}
"#,
        "assert_eq failed: left 2, right 1",
    ),
    (
        "builtin.weir",
        r#"use std::test::{assert_eq};

const K: Int = kvalue();

fn kvalue() -> Int {
    nosuch();
    1
}

trait Size {
    fn size(&self) -> Int;
}

struct P {
    v: Int,
}

impl Size for P {
    fn size(&self) -> Int {
        self.v *% K
    }
}

fn choice(n: Int) -> Int {
    let p = P { v: n };
    p.size() *% 4
}

#[test]
fn chooses() with Panic, Free {
    assert_eq(choice(3), 0);
}
"#,
        "assert_eq failed: left 12, right 0",
    ),
];

#[test]
fn test_runs_nothing_a_removed_declaration_may_have_redirected() {
    let removed = "the errors above removed declarations, so a name may resolve to another item";
    for (name, src, fails) in REDIRECTED {
        let test = src.rsplit_once("fn ").expect("a test").1;
        let test = test.split_once('(').expect("its name").0;
        let blocked =
            format!("test {test}: not run: {removed}\n1 tests: 0 passed, 0 failed, 1 not run\n");
        for args in [
            &["test", "--format", "short"][..],
            &["test", "--format", "short", "--explore"],
        ] {
            let (code, out, err) = run(name, src, args);
            assert_eq!(
                (code, out.as_str()),
                (1, blocked.as_str()),
                "{name} {args:?}: {err}"
            );
            assert!(err.contains("unknown function `nosuch`"), "{name}: {err}");
        }
        let written = src.replace("    nosuch();\n", "");
        let (code, out, err) = run(name, &written, &["test"]);
        assert_eq!(code, 9, "{name}: {out}{err}");
        assert!(out.contains(fails), "{name}: {out}");
    }
    let (name, src, _) = REDIRECTED[0];
    let (code, out, err) = run(name, src, &["test", "--native"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            format!("test reads_n: not run: {removed}\n1 tests: 0 passed, 0 failed, 1 not run\n")
                .as_str()
        ),
        "{err}"
    );
}

/// A test the elaboration removes, its body naming a removed trait `impl`'s method, is listed
/// and counted: a run never prints fewer tests than the file declares.
#[test]
fn test_lists_the_tests_an_error_removed() {
    let src = "const K: Int = k();\n\nfn k() -> Int {\n    nosuch();\n    1\n}\n\n\
               trait Size {\n    fn size(&self) -> Int;\n}\n\n\
               struct P {\n    v: Int,\n}\n\n\
               impl Size for P {\n    fn size(&self) -> Int {\n        K\n    }\n}\n\n\
               fn measure<T: Size>(t: &T) -> Int {\n    t.size()\n}\n\n\
               #[test]\nfn clean() {}\n\n\
               #[test]\nfn via_generic() {\n    let p = P { v: 1 };\n    let n = measure(&p);\n}\n\n\
               #[test]\nfn via_method() {\n    let p = P { v: 1 };\n    let n = p.size();\n}\n";
    let (code, out, err) = run("timpl.weir", src, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test clean: not run: the errors above removed declarations, so a name may resolve to another item\n\
             test via_generic: not run: the errors above removed it\n\
             test via_method: not run: the errors above removed it\n\
             3 tests: 0 passed, 0 failed, 3 not run\n"
        ),
        "{err}"
    );
    let (code, out, err) = run("timpl.weir", &src.replace("    nosuch();\n", ""), &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "test clean: ok\ntest via_generic: ok\ntest via_method: ok\n3 tests: 3 passed, 0 failed\n"
        ),
        "{err}"
    );
    // A removed item cannot leave a name to a `use` import: the two in one scope are an error
    // at the `use` line, in no item, so no Core W is left and only the diagnostics print.
    let dir = Scratch::new("imported");
    write_tree(
        dir.path(),
        &[
            ("util.weir", "pub fn size() -> Int {\n    1\n}\n"),
            (
                "main.weir",
                "use util::{size};\n\nconst K: Int = k();\n\nfn k() -> Int {\n    nosuch();\n    2\n}\n\n\
                 fn size() -> Int {\n    K\n}\n\n#[test]\nfn sized() {\n    let n = size();\n}\n",
            ),
        ],
    );
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(err.contains("`size` is already in scope"), "{err}");
}

/// A local or parameter named like an item reaches nothing: a clean test runs beside a broken
/// `fn x` though a function it calls binds `x`, and beside a broken `fn k` though std's
/// `assert_eq` reaches code binding `k`. A variable no local binds still names an item: a unit
/// variant reaches its enum, and so the drop body of a type another variant holds. Every
/// `not run` line names a printed error.
#[test]
fn test_a_local_named_like_a_broken_item_reaches_nothing() {
    let local = "fn x() -> Int {\n    let y: Int = true;\n    y\n}\n\n\
                 fn fine() -> Int {\n    let x = 3;\n    x\n}\n\n\
                 #[test]\nfn clean() {\n    let n = fine();\n}\n";
    let std_local = "use std::test::{assert_eq};\n\n\
                     fn k() -> Int {\n    let y: Int = true;\n    y\n}\n\n\
                     #[test]\nfn adds() with Panic, Free {\n    assert_eq(1 + 2, 3);\n}\n";
    for (name, src, ran) in [
        ("local.weir", local, "test clean: ok\n"),
        ("std_local.weir", std_local, "test adds: ok\n"),
    ] {
        let (code, out, err) = run(name, src, &["test", "--format", "short"]);
        assert_eq!(
            (code, out),
            (1, format!("{ran}1 tests: 1 passed, 0 failed\n")),
            "{err}"
        );
        assert!(err.contains("expected `Int`, found `Bool`"), "{err}");
    }
    let variant = "struct D {\n    v: Int,\n} drop {\n    let x: Int = true;\n}\n\n\
                   enum E {\n    A,\n    B(D),\n}\n\n\
                   #[test]\nfn names_a_variant() {\n    let e = E::A;\n}\n";
    let (code, out, err) = run("variant.weir", variant, &["test"]);
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test names_a_variant: not run: it reaches `D`, which has an error: W-Type at variant.weir:4:18\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let (_, out, _) = run("reaches.weir", REACHES, &["test"]);
    not_run_causes_are_printed("reaches.weir", REACHES, &out);
    for (name, src, _) in REDIRECTED {
        let (_, out, _) = run(name, src, &["test"]);
        not_run_causes_are_printed(name, src, &out);
    }
}

/// A test outside the native slice: `deep` hands `guard` a literal naming the callback it was
/// handed, which supplies a closure's capability another handler (decision 1780's limit).
const NATIVE_OUTSIDE: &str =
    "handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn guard(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 { v +% guard(fn[p: Panic] || -> Int { f[p]() +% 1 }, n -% 1) } else { v }
}
#[test]
fn ok() -> Unit { () }
#[test]
fn deep() -> Unit { let v = guard(fn[p: Panic] || -> Int { p.panic(\"outer\") }, 2); () }
";

/// `weir test --native` (decision 1763) builds each test as a native binary's entry and runs it
/// once: the interpreter's lines, summary and exit code (`coin()` takes the binary's default
/// path, as `weir run`'s does). A test outside the native slice exits 2 naming it, after the
/// tests before it ran; diagnostics exit 1 and build nothing; `--native` excludes `--explore`.
#[test]
fn test_native_runs_each_test() {
    let src = TESTS.replace("#[test]\nfn spins() {\n    loop {}\n}\n\n", "");
    let (code, interpreted) = weir("tests.weir", &src, &["test"]);
    assert_eq!(code, 9, "{interpreted}");
    let (code, native) = weir("tests.weir", &src, &["test", "--native"]);
    assert_eq!((code, native.as_str()), (9, interpreted.as_str()));
    assert!(
        native.starts_with("test backoff_waits_four: ok\ntest halts: FAILED\n"),
        "{native}"
    );
    assert!(
        native.ends_with("test flips: ok\n4 tests: 2 passed, 2 failed\n"),
        "{native}"
    );
    // `--coins` per test: the binary replays the path as its own `--coins` does.
    let flip = ["test", "--coins", "flips=0"];
    let (code, interpreted) = weir("tests.weir", &src, &flip);
    assert_eq!(code, 9, "{interpreted}");
    assert!(
        interpreted.contains("test flips: FAILED\n  outcome: halt \"heads\""),
        "{interpreted}"
    );
    let (code, native) = weir("tests.weir", &src, &[&flip[..], &["--native"]].concat());
    assert_eq!((code, native.as_str()), (9, interpreted.as_str()));
    let (code, out, err) = run("outside.w", NATIVE_OUTSIDE, &["test", "--native"]);
    assert_eq!((code, out.as_str()), (2, "test ok: ok\n"), "{err}");
    assert!(
        err.starts_with("test deep: outside the native slice: "),
        "{err}"
    );
    let (code, out, err) = run(
        "pub.weir",
        "#[test]\npub fn t() {}\n",
        &["test", "--native"],
    );
    assert_eq!(
        (code, out.as_str()),
        (
            1,
            "test t: not run: it has an error: S-Test at pub.weir:1:1\n\
             1 tests: 0 passed, 0 failed, 1 not run\n"
        ),
        "{err}"
    );
    let (code, _, err) = run(
        "ok.weir",
        "#[test]\nfn ok() {}\n",
        &["test", "--native", "--explore"],
    );
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`--explore` and `--native` exclude each other"),
        "{err}"
    );
}

/// `weir <args>` in `cwd` with the dependency cache at `home` (`WEIR_HOME`).
fn weir_home(cwd: &Path, home: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(cwd)
        .env("WEIR_HOME", home)
        .args(args)
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    (
        out.status.code().expect("exit code"),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

/// Commits everything in `dir` (a git repository made on first use) with a fixed author and
/// date, so the commit id is the same on every run; returns it.
fn commit_all(dir: &Path, message: &str) -> String {
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(dir)
            .args(["-c", "user.name=weir", "-c", "user.email=weir@example.com"])
            .args([
                "-c",
                "init.defaultBranch=main",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(args)
            .env("GIT_AUTHOR_DATE", "2026-11-07T00:00:00Z")
            .env("GIT_COMMITTER_DATE", "2026-11-07T00:00:00Z")
            .output()
            .expect("run git");
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("utf-8")
    };
    if !dir.join(".git").exists() {
        git(&["init", "-q"]);
    }
    git(&["add", "-A"]);
    git(&["commit", "-q", "-m", message]);
    git(&["rev-parse", "HEAD"]).trim().to_string()
}

/// `weir fetch` verifies a tree before it installs it (decision 10960): a tree holding a
/// symlink, or whose hash differs from the lockfile's pin, never reaches the cache.
#[test]
fn fetch_refuses_before_installing() {
    let dir = Scratch::new("fetch-verify");
    let home = dir.join("cache");
    let units = dir.join("units");
    dep_package(&units, "package units\n", ("convert.weir", DEP_CONVERT));
    let rev = commit_all(&units, "units");
    let url = format!("file://{}", units.display());
    let shop = dir.join("shop");
    let manifest =
        |rev: &str| format!("package shop\ndep units git {url} rev {rev} with {{ Panic }}\n");
    write_tree(&shop, &[("weir.pkg", &manifest(&rev))]);
    let (code, _, err) = weir_home(&shop, &home, &["fetch"]);
    assert_eq!(code, 0, "{err}");
    let lock = std::fs::read_to_string(shop.join("weir.lock")).expect("lock");
    let hash = lock
        .split("hash ")
        .nth(1)
        .expect("a hash")
        .trim()
        .to_string();
    let forged = "sha256:".to_string() + &"0".repeat(64);
    std::fs::write(shop.join("weir.lock"), lock.replace(&hash, &forged)).expect("lock");
    std::fs::remove_dir_all(&home).expect("empty the cache");
    let (code, _, err) = weir_home(&shop, &home, &["fetch"]);
    assert_eq!(code, 7, "{err}");
    assert!(err.contains(&format!("pins {forged}")), "{err}");
    let cached = home.join("git").join(&rev);
    assert!(
        !cached.exists(),
        "a tree whose hash is not the pin was installed"
    );

    std::os::unix::fs::symlink("convert.weir", units.join("link.weir")).expect("symlink");
    let rev = commit_all(&units, "a symlink");
    std::fs::remove_file(shop.join("weir.lock")).expect("lock");
    write_tree(&shop, &[("weir.pkg", &manifest(&rev))]);
    let (code, _, err) = weir_home(&shop, &home, &["fetch"]);
    assert_eq!(code, 7, "{err}");
    assert!(err.contains("link.weir"), "{err}");
    assert!(
        !home.join("git").join(&rev).exists(),
        "a tree holding a symlink was installed"
    );
}

/// A dependency package in `dir`: its manifest and one module, blessed as a library so its
/// committed `.iface` is what its consumers read.
fn dep_package(dir: &Path, manifest: &str, module: (&str, &str)) {
    write_tree(dir, &[("weir.pkg", manifest), module]);
    let (code, _, err) = weir_in(dir, &["interface", "--bless", module.0]);
    assert_eq!(code, 0, "{err}");
}

const DEP_AREA: &str = "pub fn square(side: Int) -> Int with Panic {\n    side * side\n}\n";
const DEP_CONVERT: &str = "pub fn cm(m: Int) -> Int with Panic {\n    m * 100\n}\n";
const DEP_MAIN: &str = "use geometry::area::{square};\nuse units::convert::{cm};\n\nfn main() -> Int with Panic {\n    square(cm(2))\n}\n";

/// A package depending on a path package and a git package pinned by revision (decisions
/// 4100, 4101): before `weir fetch` the git dependency is not loaded; `weir fetch` clones it
/// into the cache and writes `weir.lock`, after which the program checks and runs. The lock is
/// reproducible (a second fetch, and a fetch into an emptied cache, write the same bytes), and
/// `--locked` accepts it, refuses a manifest naming a revision it does not pin before fetching,
/// and a check refuses a lock that pins another revision (R-Lock). `weir interface` and `weir
/// query` read the dependencies as headers.
#[test]
fn deps_path_and_git_build_run_and_lock() {
    let dir = Scratch::new("deps");
    let home = dir.join("cache");
    let units = dir.join("units");
    dep_package(&units, "package units\n", ("convert.weir", DEP_CONVERT));
    let rev = commit_all(&units, "units");
    dep_package(
        &dir.join("geometry"),
        "package geometry\n",
        ("area.weir", DEP_AREA),
    );
    let url = format!("file://{}", units.display());
    let manifest = |rev: &str| {
        format!(
            "package shop\ndep geometry path ../geometry with {{ Panic }}\ndep units git {url} rev {rev} with {{ Panic }}\n"
        )
    };
    let shop = dir.join("shop");
    write_tree(
        &shop,
        &[("weir.pkg", &manifest(&rev)), ("main.weir", DEP_MAIN)],
    );
    let weir = |args: &[&str]| weir_home(&shop, &home, args);

    let (code, _, err) = weir(&["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.weir:2:1: error[S-Module]: cannot load module `units::convert`: dependency `units` is not fetched; run `weir fetch`"),
        "{err}"
    );
    let (code, out, err) = weir(&["fetch"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        format!("fetched units {url} rev {rev}\nwrote weir.lock\n")
    );
    let lock = std::fs::read_to_string(shop.join("weir.lock")).expect("lock");
    let line = lock.lines().nth(1).expect("an entry");
    assert!(
        line.starts_with(&format!("units git {url} rev {rev} hash sha256:")),
        "{lock}"
    );
    let (code, out, err) = weir(&["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 40000\ntrace: \n"),
        "{err}"
    );
    let (code, out, err) = weir(&["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let (code, out, err) = weir(&["interface", "--format", "short", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with("fn main[Panic: Panic]() -> Int\n"), "{out}");
    let (code, out, err) = weir(&["query", "--format", "short", "type", "5:5", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "Int\n"), "{err}");

    // Reproducible: from the cache, and from an emptied cache.
    let (code, out, err) = weir(&["fetch"]);
    assert_eq!(
        (code, out),
        (0, format!("cached units {url} rev {rev}\n")),
        "{err}"
    );
    std::fs::remove_dir_all(&home).expect("empty the cache");
    let (code, out, err) = weir(&["fetch", "--locked"]);
    assert_eq!(
        (code, out),
        (0, format!("fetched units {url} rev {rev}\n")),
        "{err}"
    );
    assert_eq!(
        std::fs::read_to_string(shop.join("weir.lock")).expect("lock"),
        lock
    );

    // A changed manifest: `--locked` refuses it before fetching, and leaves the lock.
    std::fs::write(
        units.join("extra.weir"),
        "pub fn one() -> Int {\n    1\n}\n",
    )
    .expect("write");
    let rev2 = commit_all(&units, "extra");
    std::fs::write(shop.join("weir.pkg"), manifest(&rev2)).expect("write manifest");
    let (code, out, err) = weir(&["fetch", "--locked"]);
    assert_eq!((code, out.as_str()), (6, ""), "{err}");
    assert!(
        err.contains(&format!(
            "does not pin dependency `units` ({url} rev {rev2})"
        )),
        "{err}"
    );
    assert!(!home.join("git").join(&rev2).exists());
    assert_eq!(
        std::fs::read_to_string(shop.join("weir.lock")).expect("lock"),
        lock
    );
    let (code, out, err) = weir(&["fetch"]);
    assert_eq!(
        (code, out),
        (
            0,
            format!("fetched units {url} rev {rev2}\nwrote weir.lock\n")
        ),
        "{err}"
    );
    // Back to the first revision, which is cached but no longer pinned.
    std::fs::write(shop.join("weir.pkg"), manifest(&rev)).expect("write manifest");
    let (code, _, err) = weir(&["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(&format!("weir.pkg:3:1: error[R-Lock]: dependency `units` at rev {rev} is not pinned in `weir.lock`: run `weir fetch` in ")),
        "{err}"
    );
}

/// A dependency is identified by its source; the `dep` line's name is the depender's alias,
/// which its `use` paths start with (decision 4100). A ceiling naming no effect rejects a
/// dependency whose `pub fn` takes `Panic`, at the item, naming the effect and the manifest
/// line (R-Ceiling, decision 4102), and widening it accepts it again; an effect the ceiling
/// includes through `effect Alloc : Free` is admitted.
#[test]
fn deps_ceiling_names_the_item_and_the_effect() {
    let dir = Scratch::new("deps-ceiling");
    dep_package(
        &dir.join("geometry"),
        "package geometry\n",
        ("area.weir", DEP_AREA),
    );
    let main = "use geo::area::{square};\n\nfn main() -> Int with Panic {\n    square(3)\n}\n";
    let shop = dir.join("shop");
    write_tree(
        &shop,
        &[
            (
                "weir.pkg",
                "package shop\ndep geo path ../geometry with {}\n",
            ),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("../geometry/area.weir:1:1: error[R-Ceiling]: `geometry::area::square` takes `Panic`, outside the ceiling `with {}` that `weir.pkg` gives dependency `geo`"),
        "{err}"
    );
    assert!(
        err.contains("weir.pkg:2:1: note: the ceiling of dependency `geo`"),
        "{err}"
    );
    let (code, _, err) = weir_in(&shop, &["run", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[R-Ceiling]"), "{err}");
    std::fs::write(
        shop.join("weir.pkg"),
        "package shop\ndep geo path ../geometry with { Panic }\n",
    )
    .expect("write");
    let (code, out, err) = weir_in(&shop, &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 9\ntrace: \n"),
        "{err}"
    );

    let alloc = "pub fn keep(x: Int) -> Int with reserve Free {\n    x\n}\n";
    dep_package(&dir.join("mem"), "package mem\n", ("keep.weir", alloc));
    let main = "use mem::keep::{keep};\n\nfn main() -> Int with Alloc {\n    keep(4)\n}\n";
    write_tree(
        &shop,
        &[
            (
                "weir.pkg",
                "package shop\ndep mem path ../mem with { Alloc }\n",
            ),
            ("main.weir", main),
        ],
    );
    let (code, out, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");

    // An extern's declared row is authority no capability carries: its committed entry's
    // `performs with no capability` line is bounded too.
    let sys =
        "extern \"C\" fn y() -> Int with { block } { 1 }\n\npub fn poll() -> Int {\n    y()\n}\n";
    dep_package(
        &dir.join("ext"),
        "package ext\nunsafe sys\n",
        ("sys.weir", sys),
    );
    let main = "use ext::sys::{poll};\n\nfn main() -> Int {\n    poll()\n}\n";
    write_tree(
        &shop,
        &[
            (
                "weir.pkg",
                "package shop\ndep ext path ../ext unsafe with {}\n",
            ),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("../ext/sys.weir:3:1: error[R-Ceiling]: `ext::sys::poll` performs with no capability `block`, outside the ceiling `with {}`"),
        "{err}"
    );
    std::fs::write(
        shop.join("weir.pkg"),
        "package shop\ndep ext path ../ext unsafe with { block }\n",
    )
    .expect("write");
    let (code, out, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// A path from `std` or from a dependency's name loads the module its leading segments name with
/// no `use` (decision 10090; issue 4). From either, a path reaching no module says the root has
/// none so named, and any other out-of-scope module names its `use`, std's where std has one; a
/// rooted path in a file that also declares or imports the root's name is ambiguous, at its first
/// segment (decision 10091).
#[test]
fn rooted_paths_load_their_module() {
    let src = "fn main() -> usize with Env {\n    std::env::args_len()\n}\n";
    let (code, out, err) = run("env.weir", src, &["check", "--format", "short"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    let src = "fn main() -> usize with Env {\n    std::envv::args_len() +% std::f() +% env::args_len()\n}\n";
    let (code, _, err) = run("names.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "names.weir:2:5: error[S-Name]: the standard library has no module `std::envv`\n\
         names.weir:2:30: error[S-Name]: `std` names the standard library, whose items are each in one of its modules (`std::<module>::<item>`)\n\
         names.weir:2:42: error[S-Name]: no module `env` is in scope here (`use std::env;` brings it in, or write `std::env::…`)\n"
    );
    let dir = Scratch::new("rooted-ambiguous");
    let main = "use util::{std};\n\nfn main() -> usize with Env {\n    std::env::args_len()\n}\n";
    write_tree(
        dir.path(),
        &[
            ("main.weir", main),
            ("util.weir", "pub fn std() -> Int {\n    0\n}\n"),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:4:5: error[S-Name]: `std` is ambiguous: this path starts at the standard library, and this module also imports an item `std`; rename that one\n"
    );
    // Only `std` and a dependency's name are roots: a path into the package's own module tree
    // still needs its `use` (rooted_paths' `is_root`).
    let dir = Scratch::new("rooted-own");
    let main = "fn main() -> Int {\n    util::sub::seven()\n}\n";
    write_tree(
        dir.path(),
        &[
            ("main.weir", main),
            ("util/sub.weir", "pub fn seven() -> Int {\n    7\n}\n"),
        ],
    );
    let (code, _, err) = weir_in(dir.path(), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:2:5: error[S-Name]: no module `util::sub` is in scope here (`use util::sub;` brings it in)\n"
    );

    let dir = Scratch::new("rooted-deps");
    dep_package(
        &dir.join("geometry"),
        "package geometry\n",
        ("area.weir", DEP_AREA),
    );
    let shop = dir.join("shop");
    let manifest = "package shop\ndep geo path ../geometry with { Panic }\n";
    let main = "fn main() -> Int with Panic {\n    geo::area::square(3)\n}\n";
    write_tree(&shop, &[("weir.pkg", manifest), ("main.weir", main)]);
    let (code, out, err) = weir_in(&shop, &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 9\ntrace: \n"),
        "{err}"
    );
    let main = "fn geo() -> Int {\n    0\n}\n\nfn main() -> Int with Panic {\n    geo::area::square(3) +% geo::nope::f()\n}\n";
    std::fs::write(shop.join("main.weir"), main).expect("write");
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:6:5: error[S-Name]: `geo` is ambiguous: this path starts at dependency `geo`, and this module also declares an item `geo`; rename that one\n\
         main.weir:6:29: error[S-Name]: dependency `geo` has no module `geo::nope`\n"
    );
    // A path into an unfetched dependency, which has no files to look in, is its first
    // module's `use`'s S-Module (`Loading::rooted`).
    let manifest = "package shop\ndep units git https://example.invalid/units rev 0123456789abcdef0123456789abcdef01234567 with { Panic }\n";
    let main = "fn main() -> Int with Panic {\n    units::convert::cm(2)\n}\n";
    write_tree(&shop, &[("weir.pkg", manifest), ("main.weir", main)]);
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "main.weir:2:5: error[S-Module]: cannot load module `units::convert`: dependency `units` is not fetched; run `weir fetch`\n"
    );
}

/// A package's own ceilings (R-Ceiling clauses 4–5): `app with { … }` on its `package` line
/// bounds its root grant, each `main`'s and `#[test]`'s capabilities, and its externs' declared
/// rows; `lib with { … }` bounds its `pub fn` entries, and is the ceiling a `dep` line naming
/// the package takes when it writes none. Both read effect names, an included effect admitted
/// with the one that includes it.
#[test]
fn package_self_ceilings_bound_the_root_grant_and_pub_rows() {
    let dir = Scratch::new("self-ceiling");
    let app = dir.join("app");
    let main = "fn main() -> Int with Panic, Alloc {\n    let b = Box::new(2);\n    *b * 3\n}\n";
    write_tree(
        &app,
        &[
            ("weir.pkg", "package app app with { Panic }\n"),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("main.weir:1:30: error[R-Ceiling]: `main` takes `Alloc`, outside the `app` ceiling `with { Panic }` that package `app` gives itself in `weir.pkg`: it bounds the root grant"),
        "{err}"
    );
    assert!(
        err.contains("weir.pkg:1:1: note: the `app` ceiling of package `app`"),
        "{err}"
    );
    std::fs::write(
        app.join("weir.pkg"),
        "package app app with { Panic, Alloc }\n",
    )
    .expect("write");
    let (code, out, err) = weir_in(&app, &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 6\ntrace: \n"),
        "{err}"
    );
    // A bare name no prelude effect has names nothing (S-Name at the package line).
    std::fs::write(
        app.join("weir.pkg"),
        "package app app with { Panic, Alloc, Net }\n",
    )
    .expect("write");
    let (code, _, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("weir.pkg:1:1: error[S-Name]: `Net` in the ceiling of package `app` names no prelude effect"),
        "{err}"
    );
    std::fs::write(
        app.join("weir.pkg"),
        "package app app with { Panic } app with {}\n",
    )
    .expect("write");
    let (code, _, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`app with { … }` twice on the package line"),
        "{err}"
    );

    // `lib`: the package's own `pub fn`s, and the default ceiling of a `dep` line naming it.
    let geo = dir.join("geometry");
    dep_package(
        &geo,
        "package geometry lib with { Panic }\n",
        ("area.weir", DEP_AREA),
    );
    let (code, out, err) = weir_in(&geo, &["check", "--format", "short", "--lib", "area.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    std::fs::write(geo.join("weir.pkg"), "package geometry lib with {}\n").expect("write");
    let (code, _, err) = weir_in(&geo, &["check", "--format", "short", "--lib", "area.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("area.weir:1:1: error[R-Ceiling]: `square` takes `Panic`, outside the ceiling `with {}` that package `geometry` gives itself in `weir.pkg`"),
        "{err}"
    );
    let shop = dir.join("shop");
    let main = "use geo::area::{square};\n\nfn main() -> Int with Panic {\n    square(3)\n}\n";
    write_tree(
        &shop,
        &[
            ("weir.pkg", "package shop\ndep geo path ../geometry\n"),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("../geometry/area.weir:1:1: error[R-Ceiling]: `geometry::area::square` takes `Panic`, outside the ceiling `with {}` that `weir.pkg` gives dependency `geo`"),
        "{err}"
    );
    assert!(
        err.contains("../geometry/weir.pkg:1:1: note: the `lib` ceiling package `geometry` declares for itself"),
        "{err}"
    );
    // A ceiling the `dep` line writes is the depender's, whatever the dependency declares.
    std::fs::write(
        shop.join("weir.pkg"),
        "package shop\ndep geo path ../geometry with { Panic }\n",
    )
    .expect("write");
    let (code, out, err) = weir_in(&shop, &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 9\ntrace: \n"),
        "{err}"
    );
}

/// A foreign effect a dependency declares is authority the root supplies, not a handler its
/// callers choose, so a `pub fn` naming it is bounded by the depender's ceiling as any other
/// effect is (R-Ceiling, W-Root clause 6, as a Rust `-sys` crate's): a ceiling that leaves it
/// out rejects the function at the item, and one listing it by path accepts the program, whose
/// `main` the interpreter's root hands the dependency's model.
#[test]
fn deps_ceiling_bounds_a_foreign_effect() {
    let dir = Scratch::new("deps-ceiling-foreign");
    let desc = "pub effect Desc {\n    fn close(fd: i32) -> i32;\n}\n\nextern \"C\" fn c_close(fd: i32) -> i32 with {block} link \"close\";\n\nhandler DescLib: link for Desc {\n    fn close(fd: i32) {\n        c_close(fd)\n    }\n}\n\nhandler DescSim: model for Desc {\n    fn close(fd: i32) {\n        0i32\n    }\n}\n\npub fn shut(fd: i32) -> i32 with Desc {\n    close(fd)\n}\n";
    dep_package(
        &dir.join("sys"),
        "package sys\nunsafe desc\n",
        ("desc.weir", desc),
    );
    let main = "use sys::desc::{Desc, shut};\n\nfn main() -> Int with Desc {\n    Int::from(shut(3i32))\n}\n";
    let app = dir.join("app");
    write_tree(
        &app,
        &[
            (
                "weir.pkg",
                "package app\ndep sys path ../sys unsafe with {}\n",
            ),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("error[R-Ceiling]: `sys::desc::shut` takes `sys::desc::Desc`, outside the ceiling `with {}` that `weir.pkg` gives dependency `sys`"),
        "{err}"
    );
    std::fs::write(
        app.join("weir.pkg"),
        "package app\ndep sys path ../sys unsafe with { sys::desc::Desc }\n",
    )
    .expect("write");
    let (code, out, err) = weir_in(&app, &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 0\ntrace: \n"),
        "{err}"
    );
}

/// A dependency whose manifest grants `unsafe` to a module is accepted only on a `dep` line
/// ending in `unsafe` (R-UnsafeDep, decision 4103).
#[test]
fn deps_unsafe_needs_acknowledgement() {
    let dir = Scratch::new("deps-unsafe");
    dep_package(
        &dir.join("geometry"),
        "package geometry\nunsafe area\n",
        ("area.weir", DEP_AREA),
    );
    let main = "use geometry::area::{square};\n\nfn main() -> Int with Panic {\n    square(3)\n}\n";
    let shop = dir.join("shop");
    write_tree(
        &shop,
        &[
            ("weir.pkg", "package shop\ndep geometry path ../geometry\n"),
            ("main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("weir.pkg:2:1: error[R-UnsafeDep]: dependency `geometry` (package `geometry`) permits `unsafe` in its modules `area`: accept them by writing `unsafe` after its `dep` line's source, before any `with`"),
        "{err}"
    );
    std::fs::write(
        shop.join("weir.pkg"),
        "package shop\ndep geometry path ../geometry unsafe\n",
    )
    .expect("write");
    let (code, out, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// `weir test` runs the `#[test]`s of the entry's own package and never a dependency's, though
/// the dependency's module holding them is loaded (decision 4490); `weir test <dir>` loads every
/// module of the package at or above `dir` and runs their tests, and `weir test` alone is
/// `weir test .`; a directory in no package exits 2.
#[test]
fn test_runs_only_the_packages_own_tests() {
    let dir = Scratch::new("pkg-tests");
    let lib = "pub fn two() -> Int {\n    2\n}\n\n#[test]\nfn libs_own() {}\n";
    write_tree(
        dir.path(),
        &[
            ("lib/weir.pkg", "package lib\n"),
            ("lib/num.weir", lib),
            ("lib/more.weir", "#[test]\nfn more() {}\n"),
            ("app/weir.pkg", "package app\ndep lib path ../lib\n"),
            (
                "app/main.weir",
                "use lib::num::{two};\n\n#[test]\nfn mine() {\n    let x = two();\n}\n",
            ),
        ],
    );
    let lib = dir.join("lib");
    let (code, _, err) = weir_in(&lib, &["interface", "--bless", "num.weir"]);
    assert_eq!(code, 0, "{err}");
    let (code, out, err) = weir_in(&dir.join("app"), &["test", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "test mine: ok\n1 tests: 1 passed, 0 failed\n"),
        "{err}"
    );
    let all =
        "test lib::more::more: ok\ntest lib::num::libs_own: ok\n2 tests: 2 passed, 0 failed\n";
    let (code, out, err) = weir_in(dir.path(), &["test", "lib"]);
    assert_eq!((code, out.as_str()), (0, all), "{err}");
    let (code, out, err) = weir_in(&lib, &["test"]);
    assert_eq!((code, out.as_str()), (0, all), "{err}");
    let (code, _, err) = weir_in(dir.path(), &["test", "."]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("no `weir.pkg` at or above ."), "{err}");
}

/// A ceiling names a module's effect by its path, so a bare name no prelude effect has, a
/// trait bound's `Eq` written as `use` would bring it in, is S-Name at the `dep` line, naming
/// the path; the R-Ceiling a trait bound outside the ceiling gives names the effect by that path
/// (decision 4493).
#[test]
fn deps_ceiling_names_effects_by_path() {
    let dir = Scratch::new("deps-ceiling-path");
    let lib = "use std::cmp::{Eq};\n\npub fn same<K: Eq>(a: &K, b: &K) -> Bool {\n    a.eq(b)\n}\n";
    dep_package(&dir.join("lib"), "package lib\n", ("keys.weir", lib));
    let main =
        "use lib::keys::{same};\n\nfn main() -> Int {\n    if same(&3, &3) { 1 } else { 0 }\n}\n";
    let app = dir.join("app");
    let manifest =
        |ceiling: &str| format!("package app\ndep lib path ../lib with {{ {ceiling} }}\n");
    write_tree(&app, &[("weir.pkg", &manifest("Eq")), ("main.weir", main)]);
    let (code, _, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("weir.pkg:2:1: error[S-Name]: `Eq` in the ceiling of dependency `lib` names no prelude effect, and a ceiling names any other effect by its path from the root: write its path, `std::cmp::Eq`"),
        "{err}"
    );
    assert!(
        err.contains("error[R-Ceiling]: `lib::keys::same` takes `std::cmp::Eq`, outside the ceiling `with { Eq }`"),
        "{err}"
    );
    std::fs::write(app.join("weir.pkg"), manifest("std::cmp::Eq")).expect("write");
    let (code, out, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// The dependency graph's own rules (decision 4106), judged on the manifests whichever files
/// load: a cycle (R-DepCycle), two packages of one declared name (R-DepName), a source holding
/// no package (R-DepSource); `weir fetch` reports them too, and refuses a directory in no
/// package (exit 2).
#[test]
fn deps_graph_rules() {
    let dir = Scratch::new("deps-graph");
    let main = "fn main() -> Int {\n    1\n}\n";
    write_tree(
        dir.path(),
        &[
            ("a/weir.pkg", "package a\ndep b path ../b\n"),
            ("a/main.weir", main),
            ("b/weir.pkg", "package b\ndep a path ../a\n"),
            ("g1/weir.pkg", "package geometry\n"),
            ("g2/weir.pkg", "package geometry\n"),
            (
                "c/weir.pkg",
                "package c\ndep one path ../g1\ndep two path ../g2\ndep gone path ../nowhere\n",
            ),
            ("c/main.weir", main),
        ],
    );
    let (code, _, err) = weir_in(&dir.join("a"), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "../b/weir.pkg:2:1: error[R-DepCycle]: package `a` depends on itself: a → b → a"
        ),
        "{err}"
    );
    let (code, _, err) = weir_in(&dir.join("c"), &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("../g2/weir.pkg:1:1: error[R-DepName]: package `geometry` at `../g2` and package `geometry` at `../g1` are both in one dependency graph"),
        "{err}"
    );
    assert!(
        err.contains(
            "weir.pkg:4:1: error[R-DepSource]: dependency `gone`: `../nowhere` is not a directory"
        ),
        "{err}"
    );
    let (code, _, err) = weir_in(&dir.join("c"), &["fetch"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[R-DepName]"), "{err}");
    let (code, _, err) = weir_in(dir.path(), &["fetch"]);
    assert_eq!(code, 2, "{err}");

    // A git package's dependencies are git revisions: a path in its manifest would name a
    // directory of whoever fetched it.
    let gp = dir.join("gp");
    write_tree(&gp, &[("weir.pkg", "package gp\ndep b path ../b\n")]);
    let rev = commit_all(&gp, "gp");
    let home = dir.join("cache");
    let manifest = format!("package d\ndep gp git file://{} rev {rev}\n", gp.display());
    write_tree(&dir.join("d"), &[("weir.pkg", &manifest)]);
    let (code, _, err) = weir_home(&dir.join("d"), &home, &["fetch"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with("error[R-DepSource]: package `gp` is fetched by git, so its dependency `b` must be a git revision,")
            && err.contains("/weir.pkg:2:1\n"),
        "{err}"
    );
}

/// docs/tutorial.md lesson 18's dependency outputs are exact: each is what `weir` prints for the
/// lesson's packages, rebuilt here on disk (the tutorial's own harness has no file system). The
/// git repository is committed with a fixed author and date, so its commit id is the lesson's;
/// its URL is a scratch path, shown in the lesson as `https://example.com/units.git`.
#[test]
fn tutorial_dependency_outputs_are_exact() {
    let dir = Scratch::new("deps-tutorial");
    let home = dir.join("cache");
    let units = dir.join("units");
    dep_package(&units, "package units\n", ("convert.weir", DEP_CONVERT));
    let rev = commit_all(&units, "units");
    let geometry = dir.join("geometry");
    dep_package(&geometry, "package geometry\n", ("area.weir", DEP_AREA));
    let url = format!("file://{}", units.display());
    let shown_url = "https://example.com/units.git";
    let main = "use geo::area::{square};\nuse units::convert::{cm};\n\nfn main() -> Int with Panic {\n    square(cm(2))\n}\n";
    let manifest = |ceiling: &str| {
        format!(
            "package shop\ndep geo path ../geometry {ceiling}\ndep units git {url} rev {rev} with {{ Panic }}\n"
        )
    };
    let shop = dir.join("shop");
    write_tree(
        &shop,
        &[
            ("weir.pkg", &manifest("with { Panic }")),
            ("main.weir", main),
        ],
    );
    let weir = |args: &[&str]| {
        let (_, out, err) = weir_home(&shop, &home, args);
        (out + &err).replace(&url, shown_url)
    };
    let mut blocks = vec![
        manifest("with { Panic }").replace(&url, shown_url),
        main.to_string(),
        weir(&["fetch"]),
        std::fs::read_to_string(shop.join("weir.lock"))
            .expect("lock")
            .replace(&url, shown_url),
        weir(&["run", "main.weir"]),
    ];
    std::fs::write(shop.join("weir.pkg"), manifest("with {}")).expect("write");
    blocks.push(weir(&["check", "main.weir"]));
    std::fs::write(shop.join("weir.pkg"), manifest("with { Panic }")).expect("write");
    std::fs::write(geometry.join("weir.pkg"), "package geometry\nunsafe area\n").expect("write");
    blocks.push(weir(&["check", "main.weir"]));

    let doc = std::fs::read_to_string(Path::new(ROOT).join("docs/tutorial.md")).expect("tutorial");
    let start = doc.find("## 18. ").expect("lesson 18");
    let end = start + doc[start..].find("## 19. ").expect("lesson 19");
    let norm = |s: &str| {
        (s.trim_end().lines().map(str::trim_end))
            .collect::<Vec<_>>()
            .join("\n")
    };
    let lesson = norm(&doc[start..end]);
    let missing: Vec<String> = (blocks.iter())
        .map(|b| format!("```\n{}\n```", norm(b)))
        .filter(|b| !lesson.contains(b.as_str()))
        .collect();
    assert!(
        missing.is_empty(),
        "lesson 18 lacks these blocks verbatim:\n{}",
        missing.join("\n\n")
    );
}

/// `weir run --dir <path>:<name>` (R-Path clause 3, decision 4157): the program opens the host
/// directory by its name with `std::fs::preopen`, reads a file beneath it, and a name it was not
/// handed is `ENOENT`; a directory that does not exist, a path that is no directory and a name
/// given twice are the command's misuse (exit 2), before the program runs.
#[test]
fn preopened_directories_reach_the_program() {
    let dir = Scratch::new("cli-preopen");
    std::fs::create_dir(dir.join("d")).expect("mkdir d");
    std::fs::write(dir.join("d/x.txt"), "hello").expect("write x.txt");
    std::fs::write(
        dir.join("p.weir"),
        "use std::fs::{Fs, Blocking, preopen};

fn main() -> Int with Sys, Alloc, Panic {
    let name = [0u8; 4];
    name.put_str(0, \"data\");
    let other = [0u8; 4];
    other.put_str(0, \"none\");
    let path = [0u8; 5];
    path.put_str(0, \"x.txt\");
    with Blocking {
        let missing = match preopen(&other) {
            Ok(_) => 0,
            Err(e) => e.errno().unwrap_or(0),
        };
        match preopen(&name) {
            Ok(d) => {
                let n = match d.read_all(&path) {
                    Ok(b) => b.len().wrap::<Int>(),
                    Err(e) => 0 -% e.errno().unwrap_or(0),
                };
                n *% 100 +% missing
            },
            Err(e) => 0 -% e.errno().unwrap_or(0),
        }
    }
}
",
    )
    .expect("write p.weir");
    let d = dir.join("d");
    let spec = format!("{}:data", d.to_str().expect("utf-8 path"));
    let (code, out, err) = weir_in(dir.path(), &["run", "--dir", &spec, "p.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 502\ntrace: \n"),
        "{err}"
    );
    // Without the flag `data` is not handed: `ENOENT` twice.
    let (code, out, err) = weir_in(dir.path(), &["run", "p.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value -2\ntrace: \n"),
        "{err}"
    );
    // The name defaults to the path as written.
    let (code, out, err) = weir_in(dir.path(), &["run", "--dir", "d", "p.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value -2\ntrace: \n"),
        "{err}"
    );
    for bad in [
        vec!["run", "--dir", "nowhere:data", "p.weir"],
        vec!["run", "--dir", "d/x.txt:data", "p.weir"],
        vec!["run", "--dir", "d:data", "--dir", ".:data", "p.weir"],
        vec!["run", "--dir", ":data", "p.weir"],
    ] {
        let (code, out, err) = weir_in(dir.path(), &bad);
        assert_eq!((code, out.as_str()), (2, ""), "{bad:?}: {err}");
        assert!(err.contains("--dir"), "{bad:?}: {err}");
    }
}

/// The program `std::fs::named` tests run: each argument's text after its first `=`, or the whole of
/// it, opened and its bytes printed, then `/etc/passwd`, which no argument names.
const NAMED: &str = "use std::env::{args};
use std::error::{ErrorKind};
use std::fs::{Blocking, named};
use std::string::{println};

fn show(path: &[u8]) -> Result<Unit, ErrorKind> with Sys, Alloc, Stdout {
    with Blocking;
    let (dir, rest) = named(path)?;
    let b = dir.read_all(rest)?;
    Stdout.write_bytes(&b[..]);
    Ok(())
}

fn main() with Sys, Env, Alloc, Stdout {
    for a in &args() {
        let p = a.as_bytes().strip_prefix(b\"--in=\") ?? a.as_bytes();
        if let Err(e) = show(p) { println(&e) }
    };
    if show(b\"/etc/passwd\") == Err(NotFound) { println(\"not named\") }
}
";

/// A path a command line names is opened wherever it is (R-Path clause 9): beneath the working
/// directory, absolute, through `..`, after an argument's first `=`, and its parent where it ends
/// in a `/`; one no argument names stays refused. `weir run`, `weir explore` over its overlay and
/// a native binary alike.
#[test]
fn named_opens_what_the_command_line_names() {
    let dir = Scratch::new("cli-named");
    std::fs::create_dir_all(dir.join("work/sub")).expect("mkdir");
    std::fs::write(dir.join("far.txt"), "far\n").expect("write far.txt");
    std::fs::write(dir.join("work/near.txt"), "near\n").expect("write near.txt");
    std::fs::write(dir.join("work/p.weir"), NAMED).expect("write p.weir");
    let work = dir.join("work");
    let far = dir.join("far.txt");
    let far = far.to_str().expect("utf-8 path");
    let valued = format!("--in={far}");
    let args = [
        "near.txt",
        far,
        "../far.txt",
        &valued,
        "../sub/",
        "/",
        "../none/x",
    ];
    let want = "near\nfar\nfar\nfar\nNo such file or directory\nIs a directory\n\
                No such file or directory\nnot named\n";
    let run = |cmd: &str| {
        let mut all = vec![cmd, "p.weir", "--"];
        all.extend_from_slice(&args);
        weir_in(&work, &all)
    };
    let (code, out, err) = run("run");
    assert_eq!(
        (code, out.as_str()),
        (0, format!("{want}outcome: value ()\ntrace: \n").as_str()),
        "{err}"
    );
    let (code, out, err) = run("explore");
    assert!(code == 0 && out.contains("value ()"), "{out}{err}");
    let (code, _, err) = weir_in(&work, &["build", "p.weir", "-o", "p"]);
    assert_eq!(code, 0, "{err}");
    let native = (std::process::Command::new(work.join("p")).current_dir(&work))
        .args(args)
        .output()
        .expect("run p");
    assert_eq!(String::from_utf8_lossy(&native.stdout), want, "{native:?}");
}

/// What a program writes to standard error follows what it printed before it, where one file takes
/// both (decision 16219): stdout to a file is buffered, and is pushed first.
#[test]
fn stderr_follows_the_stdout_written_before_it() {
    let dir = Scratch::new("cli-stderr-order");
    let src = "use std::string::{eprintln, println};

fn main() with Stdout, Stderr {
    println(1);
    eprintln(2);
    println(3);
    Stderr.write(\"4\\n\");
    println(5);
    let _ = Stderr.try_write(b\"6\\n\");
}
";
    std::fs::write(dir.join("p.weir"), src).expect("write p.weir");
    let (code, _, err) = weir_in(dir.path(), &["build", "p.weir", "-o", "p"]);
    assert_eq!(code, 0, "{err}");
    let log = std::fs::File::create(dir.join("log")).expect("log");
    let status = (std::process::Command::new(dir.join("p")))
        .stdout(log.try_clone().expect("one more handle"))
        .stderr(log)
        .status()
        .expect("run p");
    assert!(status.success());
    let got = std::fs::read_to_string(dir.join("log")).expect("read log");
    assert_eq!(got, "1\n2\n3\n4\n5\n6\n");
}

/// `weir run` reads a 1.1 MB file with `Dir::read_all` and drops the result within the
/// default fuel: 64 KiB per `read_at`, each chunk appended in one copy (decision 4504), and the
/// `Buf<u8>`'s drop loop at one unit (decision 4541). Before, the drop alone spent 1.1 M units.
#[test]
fn run_reads_a_megabyte_file_within_default_fuel() {
    let dir = Scratch::new("cli-read-all-mb");
    std::fs::write(dir.join("big.bin"), vec![b'x'; 1_100_000]).expect("write big.bin");
    std::fs::write(
        dir.join("p.weir"),
        "use std::fs::{Fs, Blocking, cwd};

fn main() -> Int with Sys, Alloc, Panic {
    let path = [0u8; 7];
    path.put_str(0, \"big.bin\");
    with Blocking {
        match cwd() {
            Ok(d) => match d.read_all(&path) {
                Ok(b) => b.len().wrap::<Int>(),
                Err(e) => 0 -% e.errno().unwrap_or(0),
            },
            Err(e) => 0 -% e.errno().unwrap_or(0),
        }
    }
}
",
    )
    .expect("write p.weir");
    let (code, out, err) = weir_in(dir.path(), &["run", "p.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 1100000\ntrace: \n"),
        "{err}"
    );
}

/// Under `weir run`, a host file's `Metadata::dev` is the host's `st_dev` in Linux's `makedev`
/// encoding: on Linux, the host's own number.
#[cfg(target_os = "linux")]
#[test]
fn a_host_file_s_device_is_the_host_s() {
    use std::os::unix::fs::MetadataExt;
    let dir = Scratch::new("cli-host-dev");
    std::fs::write(dir.join("f"), b"x").expect("write f");
    std::fs::write(
        dir.join("p.weir"),
        "use std::fs::{Blocking, cwd};

fn main() -> Int with Sys {
    with Blocking {
        match cwd() {
            Ok(d) => match d.metadata(b\"f\") {
                Ok(m) => m.dev().wrap::<Int>(),
                Err(_) => -1,
            },
            Err(_) => -2,
        }
    }
}
",
    )
    .expect("write p.weir");
    let dev = std::fs::metadata(dir.join("f")).expect("stat f").dev();
    let (code, out, err) = weir_in(dir.path(), &["run", "p.weir"]);
    assert_eq!(
        (code, out),
        (0, format!("outcome: value {}\ntrace: \n", dev as i64)),
        "{err}"
    );
}

/// `array_repeat`'s copies pay for their slots (`pay_bytes`, a unit per 8 KiB): a million-element
/// array costs about 2 000 units, so 1 000 run out of fuel and 4 000 do not.
#[test]
fn array_repeat_pays_fuel_for_its_elements() {
    let src = "fn main() -> Int {\n    let a: Array[1048576] u32 = array_repeat(1u32, 1048576usize);\n    from<u32, Int>(array_get(&a, 1048575usize))\n}\n";
    let (code, out) = weir("big.w", src, &["run", "--max-fuel", "1000"]);
    assert_eq!(code, 4, "{out}");
    assert!(
        out.starts_with("outcome: inconclusive (fuel limit"),
        "{out}"
    );
    let (code, out) = weir("big.w", src, &["run", "--max-fuel", "4000"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 1\ntrace: \n"));
}

/// Under `weir run` `OsRandom` reads the host's entropy (`op_getrandom`, `/dev/urandom`): two
/// draws are not both 0 (a chance of 2^-126).
#[test]
fn run_reads_host_entropy() {
    let src = "use std::rand::{Random, OsRandom};\nfn main() -> Int with Sys {\n    with OsRandom([0u8; 256], 0usize) {\n        let a = Random.next();\n        let b = Random.next();\n        if a == 0 && b == 0 { 0 } else { 1 }\n    }\n}\n";
    let (code, out) = weir("rnd.weir", src, &["run"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 1\ntrace: \n"));
}

/// Preopened directories under `weir explore`'s overlay (`tests/cli/preopen_overlay.weir`): each
/// `--dir` name reaches its own directory, the second's file read as the first's is, and a file
/// the program writes into one stays in the overlay, never on the disk. Under `weir run --dir`
/// a `Loopback` op's `op_preopen` is the simulated world's, `ENOENT`, while `Sys`'s opens it
/// (`tests/cli/preopen_loopback.w`).
#[test]
fn explored_preopens_reach_their_own_directories_through_the_overlay() {
    let dir = Scratch::new("cli-preopen-overlay");
    for (d, f, text) in [("d", "x.txt", "hello"), ("e", "y.txt", "worlds!")] {
        std::fs::create_dir(dir.join(d)).expect("mkdir");
        std::fs::write(dir.join(d).join(f), text).expect("write");
    }
    std::fs::write(dir.join("x.txt"), "cwd file").expect("write");
    std::fs::write(dir.join("y.txt"), "cwd y").expect("write");
    for f in ["preopen_overlay.weir", "preopen_loopback.w"] {
        std::fs::copy(Path::new(ROOT).join("tests/cli").join(f), dir.join(f)).expect("copy");
    }
    let args = [
        "explore",
        "--dir",
        "d:data",
        "--dir",
        "e:more",
        "preopen_overlay.weir",
    ];
    let (code, out, err) = weir_in(dir.path(), &args);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 5 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 30507: 5 paths\n"
        ),
        "{err}"
    );
    assert!(
        !dir.join("d/z.txt").exists(),
        "the overlay wrote to the disk"
    );
    let (code, out, err) = weir_in(
        dir.path(),
        &["run", "--dir", "d:data", "preopen_loopback.w"],
    );
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "outcome: value 0\ntrace: sys: opened, loopback: ENOENT, cwd\n"
        ),
        "{err}"
    );
}

/// The host device walks as the simulated tree does (systems.md §27.4): A-fs-link-slash-sim run
/// by `weir run` in an empty directory, on the host's files, gives the trace the case pins on the
/// simulated tree: a slash, `.` or `..` after a file, a link to `f/`, `op_readlinkat`'s answers
/// and a creation's trailing slash.
#[cfg(unix)]
#[test]
fn run_walks_host_paths_as_the_simulated_tree() {
    let case = Path::new(ROOT).join("tests/corpus/accept/A-fs-link-slash-sim.w");
    let src = std::fs::read_to_string(&case).expect("read the case");
    let want = (src.lines())
        .find_map(|l| l.strip_prefix("//~ TRACE "))
        .expect("the case pins a trace");
    let dir = Scratch::new("cli-walk-slash");
    let (code, out, err) = weir_in(dir.path(), &["run", case.to_str().expect("a UTF-8 path")]);
    assert_eq!(
        (code, out.as_str()),
        (0, format!("outcome: value 0\ntrace: {want}\n").as_str()),
        "{err}"
    );
}

/// The host's path resolution beneath a directory (`openat2(RESOLVE_BENEATH)`, R-Path clause 2;
/// `tests/cli/beneath.w`): `d/./../f` steps back out of `d`, a chain of 40 links resolves and
/// one of 41 is `ELOOP`, as Linux counts, a final link to an absolute path is `EXDEV` though
/// its target exists, and a link inside the directory to `../f` resolves.
#[cfg(unix)]
#[test]
fn run_resolves_host_paths_beneath_their_directory() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new("cli-beneath");
    std::fs::create_dir(dir.join("d")).expect("mkdir d");
    std::fs::write(dir.join("f"), "f").expect("write f");
    for i in 0..40 {
        let to = if i < 39 {
            format!("c{}", i + 1)
        } else {
            "f".into()
        };
        symlink(to, dir.join(format!("c{i}"))).expect("link");
    }
    symlink("c0", dir.join("x")).expect("link x");
    symlink(dir.join("f"), dir.join("abs")).expect("link abs");
    symlink("../f", dir.join("d/up")).expect("link up");
    std::fs::copy(
        Path::new(ROOT).join("tests/cli/beneath.w"),
        dir.join("beneath.w"),
    )
    .expect("copy");
    let (code, out, err) = weir_in(dir.path(), &["run", "beneath.w"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "outcome: value 0\ntrace: dot: opened, 40 links: opened, 41 links: ELOOP, absolute link: EXDEV, link up: opened\n"
        ),
        "{err}"
    );
}

/// The same host files under `weir explore`'s overlay (`tests/cli/overlay_links.w`), which
/// follows links as `beneath` does: a chain of 40 links resolves, one of 41 is `ELOOP`; a
/// 100 000-byte file loaded from the snapshot counts its bytes against the run's memory once
/// (one byte read, no memory limit).
#[cfg(unix)]
#[test]
fn explore_follows_host_links_and_loads_host_files_through_the_overlay() {
    use std::os::unix::fs::symlink;
    let dir = Scratch::new("cli-overlay-links");
    std::fs::write(dir.join("f"), "f").expect("write f");
    std::fs::write(dir.join("big"), vec![0u8; 100_000]).expect("write big");
    for i in 0..40 {
        let to = if i < 39 {
            format!("c{}", i + 1)
        } else {
            "f".into()
        };
        symlink(to, dir.join(format!("c{i}"))).expect("link");
    }
    symlink("c0", dir.join("x")).expect("link x");
    std::fs::copy(
        Path::new(ROOT).join("tests/cli/overlay_links.w"),
        dir.join("overlay_links.w"),
    )
    .expect("copy");
    let (code, out, err) = weir_in(dir.path(), &["explore", "overlay_links.w"]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 1 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  value 41: 1 paths\n"
        ),
        "{err}"
    );
}

/// Every explored path reads a host file as the overlay's one snapshot holds it, whenever the
/// path loads it (`tests/cli/overlay_proc.w`): `/proc/self/io` changes with each read the
/// process makes, yet the two paths reading it whole hash it alike (the other two read one
/// byte, a short count).
#[cfg(target_os = "linux")]
#[test]
fn explored_paths_read_host_files_from_one_snapshot() {
    let dir = Scratch::new("cli-overlay-proc");
    std::fs::copy(
        Path::new(ROOT).join("tests/cli/overlay_proc.w"),
        dir.join("overlay_proc.w"),
    )
    .expect("copy");
    let args = [
        "explore",
        "--jobs",
        "1",
        "--dir",
        "/proc/self:proc",
        "overlay_proc.w",
    ];
    let (code, out, err) = weir_in(dir.path(), &args);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.starts_with("paths: 4 (all), inconclusive: 0\n"),
        "{out}{err}"
    );
    let tally: Vec<&str> = out.lines().filter(|l| l.starts_with("  value ")).collect();
    assert_eq!(tally.len(), 2, "{out}");
    assert!(tally.iter().all(|l| l.ends_with(": 2 paths")), "{out}");
}

/// A surface `+` with no `Panic` in scope is the checker-proved add: its R-OverflowFact names
/// the operator the author wrote, not the Core W built-in, and offers `Panic` as the fix
/// whether the operand is outside the fact fragment or merely unbounded (the result of a `pub`
/// function declaring no result facts).
#[test]
fn unproved_operator_names_the_operator_and_the_panic_fix() {
    for src in [
        "pub fn two() -> Int { 2 }\nfn main() -> Int { two() + 1 }\n",
        "pub fn two() -> Int { 2 }\nfn main() -> Int { let x = two(); x + 1 }\n",
    ] {
        let (code, out, err) = run("main.weir", src, &["check"]);
        let all = format!("{out}{err}");
        assert_eq!(code, 1, "{all}");
        assert!(all.contains("error[R-OverflowFact]: `+` "), "{all}");
        assert!(all.contains("put `Panic` in the row"), "{all}");
        assert!(!all.contains("_proved"), "{all}");
    }
}

/// A proved operation's R-OverflowFact names the operand clause 13 reads (decision 8780): a sum
/// reads both, so an unsettled left operand is named as the place that may change; a dividend
/// the message cannot print is "the dividend", not a quoted "the operand".
#[test]
fn proved_operation_names_the_operand_it_reads() {
    let src = "struct V: forget copy { len: u32, cap: u32 }\nfn keep(v: &mut V) -> &mut V { v }\nfn main() -> u32 {\n    let v = V { len: 3u32, cap: 10u32 };\n    let m = keep(&mut v);\n    if v.len < 10u32 { m.len = 4294967295u32; add_proved(v.len, 1u32) } else { 0u32 }\n}\n";
    let (code, out, err) = run("main.w", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("error[R-OverflowFact]: `add_proved`: `v.len` may change behind this path"),
        "{all}"
    );
    let src = "fn m() -> i32 { 0i32 -% 2147483647i32 -% 1i32 }\nfn main() -> i32 { div_proved(m(), sub_proved(0i32, 1i32)) }\n";
    let (code, out, err) = run("main.w", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("no fact rules out the dividend = `i32::MIN` divided by `-1`"),
        "{all}"
    );
}

/// Inside a body whose row its trait fixes (an impl's method of a trait with no associated row),
/// no `Panic` can be added: R-OverflowFact names the trait and offers the wrapping and `checked_`
/// forms instead (decision 4988). A closure an adapter calls is no longer such a body: its row
/// is its own (design decision 74, A-iter-map-trapping-closure). An ordinary handler's clause,
/// beside std's canonical impls, keeps the `Panic` fix.
#[test]
fn unproved_operator_in_a_trait_fixed_row_names_the_trait() {
    let src = "trait Inc {\n    fn inc(&self, x: Int) -> Int;\n}\n\nstruct S {}\n\nimpl Inc for S {\n    fn inc(&self, x: Int) -> Int {\n        x + 1\n    }\n}\n\nfn main() with Panic {\n    let s = S {};\n    let y = s.inc(3);\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("main.weir:9:9: error[R-OverflowFact]: `+` "),
        "{all}"
    );
    assert!(all.contains("implements trait `Inc`"), "{all}");
    assert!(all.contains("`+%`"), "{all}");
    assert!(!all.contains("put `Panic` in the row"), "{all}");
    let src = "effect Tick {\n    fn tick(n: Int) -> Int;\n}\nhandler Inc for Tick {\n    fn tick(n: Int) {\n        n + 1\n    }\n}\nfn main() -> Int {\n    with Inc {\n        tick(1)\n    }\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("main.weir:6:9: error[R-OverflowFact]: `+` "),
        "{all}"
    );
    assert!(all.contains("put `Panic` in the row"), "{all}");
    assert!(!all.contains("implements trait"), "{all}");
}

/// A copy of an item generic in an associated row reports at the site that instantiates it:
/// its primary span is that site's whole extent, its note names the copied item and each row
/// as written (`F::E` of a function's parameter, `Self::E` of an impl), and the handler is named
/// as the impl, never as its copy (surface.md §10 "Associated rows"; decision 5115).
#[test]
fn a_row_copy_reports_at_its_instantiating_site() {
    let src = include_str!("surface/reject/R-row-fn-copy-error-at-call.weir");
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("main.weir:8:9: note: in `apply` at `F::E` = {Panic}\n"),
        "{all}"
    );
    let (_, out, _) = run("main.weir", src, &["check", "--format", "json"]);
    assert!(
        out.contains(
            r#""primary":{"file":"main.weir","line":8,"col":9,"end_line":17,"end_col":10}"#
        ),
        "{out}"
    );
    let src = include_str!("surface/reject/R-row-impl-copy-error-at-use.weir");
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("main.weir:24:5: error[R-Canon]: canonical handler `impl Step for Pull<I>` is not within"),
        "{all}"
    );
    assert!(
        all.contains("main.weir:24:5: note: in `impl Step for Pull<I>` at `Self::E` = {}\n"),
        "{all}"
    );
}

/// A closure literal's impl, its copies and the capabilities they take for an enclosing
/// parameter's row are named as the program writes them, `impl Fn1 for {closure}` and `F::E`
/// (decision 5154); a literal naming an enclosing type parameter only in its body elaborates
/// to well-formed Core W, so only R-Canon reports it (decision 5155).
#[test]
fn a_closure_row_names_its_impl_and_row_as_written() {
    let src = include_str!("surface/reject/R-closure-row-param-fn-call.weir");
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("main.weir:9:11: error[R-Canon]: canonical handler `impl Fn1 for {closure}` is not within the trait bound of `std::fun::Fn1`: it needs `F::E: shared` of what an installation supplies (`shared`: using `F::E` borrows no state exclusively; the row's `F::E` is the installer's, which may be exclusive)\n"),
        "{all}"
    );
}

/// `weir elaborate --reached` prints what `main` reaches, a program that checks and runs as the
/// whole one does; without a `main` it is a usage error.
#[test]
fn elaborate_reached_prints_what_main_reaches() {
    let src = "struct Unread {\n    n: Int,\n}\n\nfn idle(u: Unread) -> Int {\n    u.n\n}\n\nfn used(b: Bool) -> Option<Int> {\n    if b { Some(4) } else { None }\n}\n\nfn main() -> Int {\n    used(true) ?? 0\n}\n";
    let (code, whole, err) = run("main.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        whole.contains("fn idle(") && whole.contains("struct Unread"),
        "{whole}"
    );
    let (code, out, err) = run("main.weir", src, &["elaborate", "--reached"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.contains("fn used(") && !out.contains("fn idle(") && !out.contains("Unread"),
        "{out}"
    );
    let (code, ran, err) = run("reached.w", &out, &["run"]);
    assert_eq!(code, 0, "{ran}{err}\n{out}");
    assert!(ran.contains("outcome: value 4"), "{ran}");
    // The handlers of an effect `main` takes, which no item names: the root installs one.
    let desc = "effect Desc { fn close(fd: i32) -> i32; }\nextern \"C\" fn c_close(fd: i32) -> i32 with {block} link \"close\";\nhandler DescLib: link for Desc { fn close(fd: i32) { c_close(fd) } }\nhandler DescSim: model for Desc { fn close(_fd: i32) { 7i32 } }\nfn main() -> i32 with Desc { close(3i32) }\n";
    let (code, out, err) = run("main.weir", desc, &["elaborate", "--reached"]);
    assert_eq!(code, 0, "{err}");
    let (_, ran, err) = run("reached.w", &out, &["run"]);
    assert!(ran.contains("outcome: value 7"), "{ran}{err}\n{out}");
    let (code, _, err) = run(
        "lib.weir",
        "pub fn f() -> Int {\n    1\n}\n",
        &["elaborate", "--reached"],
    );
    assert_eq!(code, 2, "{err}");
}

/// A `where X: bounds` whose `X` is no type parameter of its item says what `X` is instead: a
/// type, or the enclosing `impl`'s parameter (decision 4985).
#[test]
fn where_on_a_non_parameter_says_what_it_names() {
    let src = "use std::cmp::{Ord};\nstruct Pair<T> {\n    a: T,\n}\nfn f<T>(x: T) -> Int where Int: Ord, T: forget {\n    0\n}\nimpl<T> Pair<T> {\n    fn get(&self) -> Int where T: Ord {\n        0\n    }\n}\nfn main() -> Int {\n    0\n}\n";
    let (code, out, err) = run("main.weir", src, &["check", "--format", "short"]);
    let all = format!("{out}{err}");
    assert_eq!(code, 1, "{all}");
    assert!(
        all.contains("main.weir:5:28: error[S-Name]: `Int` is no type parameter of this item"),
        "{all}"
    );
    assert!(
        all.contains("main.weir:9:32: error[S-Name]: `T` is a parameter of the enclosing `impl`"),
        "{all}"
    );
}

/// `weir run examples/wc.weir -- <files>` (systems.md §11.13): the arguments after `--` reach the
/// program's `Env` as bytes and are its paths (`Buf<u8>::as_bytes`), which `std::fs::named` opens
/// beneath the working directory or, an absolute one, the directory it lies in. It prints what GNU `wc` prints for them: lines, words and bytes per file and
/// a total, right-aligned to the width of the files' combined size (7 with a directory among
/// them). Status 0 when every file is read; a diagnostic per file it cannot open or read and
/// status 1 otherwise; with no file, standard input's counts (empty here). `weir test` also exercises short
/// reads and partial counts on failure.
#[test]
fn wc_counts_files_and_exits_with_their_status() {
    let wc = Path::new(ROOT).join("examples/wc.weir");
    let wc = wc.to_str().expect("utf-8 path");
    let dir = Scratch::new("cli-wc");
    std::fs::write(dir.join("a.txt"), "one\ntwo\n").expect("write a.txt");
    std::fs::write(dir.join("b.txt"), "three  four\tfive\n").expect("write b.txt");
    std::fs::create_dir(dir.join("sub")).expect("mkdir sub");
    let far = Scratch::new("cli-wc-far");
    std::fs::write(far.join("c.txt"), "x\n").expect("write c.txt");
    let far_file = far.join("c.txt");
    let far_file = far_file.to_str().expect("utf-8 path");
    let out_of_dir = format!(
        " 2  2  8 a.txt\n 1  1  2 {far_file}\n 3  3 10 total\noutcome: exit 1\n\
         trace: stderr:wc: missing.txt: No such file or directory\n"
    );
    let cases: [(&[&str], i32, &str); 5] = [
        (
            &["a.txt", "b.txt"],
            0,
            " 2  2  8 a.txt\n 1  3 17 b.txt\n 3  5 25 total\noutcome: exit 0\ntrace: \n",
        ),
        (&["b.txt"], 0, " 1  3 17 b.txt\noutcome: exit 0\ntrace: \n"),
        (&["a.txt", "missing.txt", far_file], 1, &out_of_dir),
        (
            &["sub"],
            1,
            "      0       0       0 sub\noutcome: exit 1\ntrace: stderr:wc: sub: Is a directory\n",
        ),
        (
            &[],
            0,
            "      0       0       0\noutcome: exit 0\ntrace: \n",
        ),
    ];
    for (args, status, want) in cases {
        let mut all = vec!["run", wc, "--"];
        all.extend_from_slice(args);
        let (code, out, err) = weir_in(dir.path(), &all);
        assert_eq!((code, out.as_str()), (status, want), "{args:?}: {err}");
    }
    let (code, out, err) = weir_in(dir.path(), &["test", wc]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "test counts_files_made_in_memory: ok\ntest counts_short_reads_before_error: ok\n\
             2 tests: 2 passed, 0 failed\n"
        ),
        "{err}"
    );
}

/// Decision 14690: `weir run` captures the program's standard output, so its `try_write`
/// (`StdoutWrite`) answers `Ok`, and prints it with the report after the run. When that print
/// fails, a run that would exit 0 ends by SIGPIPE for a pipe nobody reads, else exits 9 naming the
/// error on stderr; a run ending `exit 3` keeps its status. `examples/wc.weir` is such a run.
#[test]
fn run_stdout_failures_fail_a_run_ending_0() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;
    let dir = Scratch::new("cli-stdout");
    let ok = "use std::io::{StdoutWrite, write_all};\n\nfn main() -> Bool with Stdout {\n    with StdoutWrite { write_all(b\"hello\\n\") }.is_ok()\n}\n";
    std::fs::write(dir.join("ok.weir"), ok).expect("write ok.weir");
    let three = "use std::string::{println};\n\nfn main() -> ExitCode with Stdout {\n    println(&\"hello\");\n    ExitCode { code: 3 }\n}\n";
    std::fs::write(dir.join("three.weir"), three).expect("write three.weir");
    let (code, out, err) = weir_in(dir.path(), &["run", "ok.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "hello\noutcome: value true\ntrace: \n"),
        "{err}"
    );
    let wc = Path::new(ROOT).join("examples/wc.weir");
    let weir = |args: &[&str]| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
        c.current_dir(dir.path()).args(args).stdin(Stdio::null());
        c
    };
    for prog in ["ok.weir", wc.to_str().expect("utf-8 path")] {
        let mut child = (weir(&["run", prog]).stdout(Stdio::piped()))
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn");
        // Gone before the run prints its report.
        drop(child.stdout.take());
        let out = child.wait_with_output().expect("wait");
        assert_eq!(
            (
                out.status.signal(),
                String::from_utf8_lossy(&out.stderr).as_ref()
            ),
            (Some(13), ""),
            "{prog}"
        );
    }
    let full = |prog: &str| {
        let full = (std::fs::File::options().write(true))
            .open("/dev/full")
            .expect("open /dev/full");
        let child = (weir(&["run", prog]).stdout(full))
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn");
        let out = child.wait_with_output().expect("wait");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    assert_eq!(
        full("ok.weir"),
        (
            Some(9),
            "weir: standard output: No space left on device (os error 28)\n".to_string()
        )
    );
    assert_eq!(full("three.weir"), (Some(3), String::new()));
    // Started with SIGPIPE ignored, `weir run` meets a pipe nobody reads as any other failure
    // (decision 14697).
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    let ignored = (Command::new("sh"))
        .args(["-c", "trap '' PIPE; exec \"$0\" run ok.weir"])
        .arg(env!("CARGO_BIN_EXE_weir"))
        .current_dir(dir.path())
        .stdin(Stdio::null())
        .stdout(writer)
        .output()
        .expect("run");
    assert_eq!(
        (
            ignored.status.code(),
            String::from_utf8_lossy(&ignored.stderr).as_ref()
        ),
        (
            Some(9),
            "weir: standard output: Broken pipe (os error 32)\n"
        )
    );
}

/// Device slice 1 against the host (systems.md §27.3–§27.5; `tests/cli/slice1_host.w`): under
/// `weir run` the wall clock is the host's, a link made in the working directory reads back and
/// leads to the host file's own record (a regular file, its size, times past 2020), and a listing
/// gives each entry's kind; under `weir explore` the clock is the simulated epoch and the overlay
/// answers alike from the host's records, writing nothing. The value counts failed checks.
#[test]
fn slice_one_ops_reach_the_host() {
    let prog = Path::new(ROOT).join("tests/cli/slice1_host.w");
    let prog = prog.to_str().expect("utf-8 path");
    let dir = Scratch::new("cli-slice1-host");
    std::fs::write(dir.join("f"), "hello").expect("write f");
    let (code, out, err) = weir_in(dir.path(), &["run", prog]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "outcome: value 0\ntrace: the host's clock, linked and read back, through it: a file \
             of 5 bytes, its times the host's, listed: a file and a link\n"
        ),
        "{err}"
    );
    let (code, out, err) = weir_in(dir.path(), &["explore", prog]);
    assert_eq!(
        (code, out.as_str()),
        (
            0,
            "paths: 1 (all), inconclusive: 0\noutcome: every path ends in an outcome\n  \
             value 0: 1 paths\n"
        ),
        "{err}"
    );
    let left: Vec<_> = std::fs::read_dir(dir.path()).expect("list").collect();
    assert_eq!(
        left.len(),
        1,
        "the link was removed, the file kept: {left:?}"
    );
}

/// `weir explore` and `weir test` reach the host's files through an overlay over their snapshot,
/// `weir run` reaches the files themselves (systems.md §11.13, decision 4179): a program that
/// appends a byte on each `coin()` arm answers the same length on every explored path and in
/// every test run, the host's file untouched, and `weir run` appends to it.
#[test]
fn explore_and_test_overlay_the_host_files_run_writes_them() {
    let append = Path::new(ROOT).join("tests/cli/append.weir");
    let append = append.to_str().expect("utf-8 path");
    let dir = Scratch::new("cli-overlay");
    let log = dir.join("log.txt");
    std::fs::write(&log, "hello").expect("write log.txt");
    let explored = "paths: 2 (all), inconclusive: 0\n\
                    outcome: every path ends in an outcome\n  \
                    value 6: 2 paths\n";
    let tested = "test appends_to_five_bytes: ok\n1 tests: 1 passed, 0 failed\n";
    let runs: [(&[&str], &str); 4] = [
        (&["explore", append], explored),
        (&["explore", append], explored),
        (&["test", append], tested),
        (
            &["test", "--explore", append],
            "test appends_to_five_bytes: ok, 2 paths\n1 tests: 1 passed, 0 failed\n",
        ),
    ];
    for (args, want) in runs {
        let (code, out, err) = weir_in(dir.path(), args);
        assert_eq!((code, out.as_str()), (0, want), "{args:?}: {err}");
    }
    let names = |d: &Path| {
        let mut n: Vec<String> = (std::fs::read_dir(d).expect("list"))
            .map(|e| e.expect("entry").file_name().into_string().expect("utf-8"))
            .collect();
        n.sort();
        n
    };
    assert_eq!(std::fs::read(&log).expect("read log.txt"), b"hello");
    assert_eq!(names(dir.path()), ["log.txt"]);
    let (code, out, err) = weir_in(dir.path(), &["run", append]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 6\ntrace: \n"),
        "{err}"
    );
    assert_eq!(std::fs::read(&log).expect("read log.txt"), b"hellob");

    // Each answer through the overlay is the host's: a link followed, `EXCL` refused, a removal
    // hidden, a renamed directory's host contents, a dangling link, a made directory, a link
    // escaping the directory, the merged listing.
    let overlay = Path::new(ROOT).join("tests/cli/overlay.weir");
    let overlay = overlay.to_str().expect("utf-8 path");
    let dir = Scratch::new("cli-overlay-ops");
    std::fs::write(dir.join("a.txt"), "hello").expect("write a.txt");
    std::fs::create_dir(dir.join("d")).expect("make d");
    std::fs::write(dir.join("d/x"), "x").expect("write d/x");
    std::os::unix::fs::symlink("d/x", dir.join("l")).expect("link l");
    std::os::unix::fs::symlink("..", dir.join("up")).expect("link up");
    let (code, out, err) = weir_in(dir.path(), &["explore", overlay]);
    let one = "paths: 1 (all), inconclusive: 0\n\
               outcome: every path ends in an outcome\n  \
               value 10: 1 paths\n";
    assert_eq!((code, out.as_str()), (0, one), "{err}");
    assert_eq!(names(dir.path()), ["a.txt", "d", "l", "up"]);
    let (code, out, err) = weir_in(dir.path(), &["run", overlay]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 10\ntrace: \n"),
        "{err}"
    );
    assert_eq!(names(dir.path()), ["e", "l", "n", "up"]);
}

/// `weir doc --out` on the package `tests/cli/doc/pkg` (surface.md §15) writes exactly the golden
/// Markdown pages `tests/cli/doc/*.md` (`WEIR_BLESS=1` rewrites them) and their HTML, whose
/// declarations link the type names they mention, and std's reference under `std/`, which its
/// links to imported std items reach (decision 4492); the search index lists the package's items
/// and std's, at their pages; a module's private type's impl is left out, a module with no
/// `.iface` cites none, and ``[`shapes`]`` links a sibling module; without `--out` it prints the
/// Markdown; a file operand documents its module alone; exit 2 without a package, 1 when a module
/// does not parse.
#[test]
fn doc_writes_a_packages_reference() {
    let pkg = Path::new(ROOT).join("tests/cli/doc/pkg");
    let golden = Path::new(ROOT).join("tests/cli/doc");
    let out = Scratch::new("doc");
    let dir = out.path().to_str().expect("utf-8 scratch path");
    let (code, stdout, stderr) = weir_in(&pkg, &["doc", "--out", dir]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert_eq!(
        stdout,
        format!("wrote 13 files to {dir}, and std's reference to {dir}/std\n")
    );
    let pages = [
        "index.md",
        "geo.checks.md",
        "geo.shapes.md",
        "geo.units.len.md",
    ];
    let bless = std::env::var_os("WEIR_BLESS").is_some();
    for name in pages {
        let got = std::fs::read_to_string(out.join(name)).expect("written page");
        let at = golden.join(name);
        if bless {
            std::fs::write(&at, &got).expect("bless page");
            continue;
        }
        let want = std::fs::read_to_string(&at).expect("golden page");
        assert_eq!(
            got, want,
            "{name} differs from tests/cli/doc/{name}; WEIR_BLESS=1 rewrites it"
        );
    }
    let html = std::fs::read_to_string(out.join("geo.shapes.html")).expect("html page");
    assert!(
        html.contains("-&gt; <a href=\"#struct.Point\">Point</a>")
            && html.contains("<section class=\"item\" id=\"handler.Count\">\n<h2><span class=\"badge k-handler\">handler</span> <a class=\"self\" href=\"#handler.Count\">Count</a></h2>"),
        "{html}"
    );
    // The menu: every module's page, and under this page's, its entries and their methods.
    for item in [
        "<li><a href=\"geo.units.len.html\"><span>geo::units::</span>len</a></li>",
        "<li class=\"here\"><a href=\"geo.shapes.html\"><span>geo::</span>shapes</a>",
        "<li><a href=\"#handler.Count\"><i class=\"k-handler\">handler</i> Count</a></li>",
        "<li><a href=\"#method.Point.origin\">origin</a></li>",
    ] {
        assert!(html.contains(item), "{item}\n{html}");
    }
    for linked in ["style.css", "logo.svg", "highlight.js", "search.js"] {
        assert!(
            html.contains(linked) && out.join(linked).exists(),
            "{linked}"
        );
    }
    let search = std::fs::read_to_string(out.join("search-index.js")).expect("search index");
    assert!(
        search.starts_with("self.weirSearchIndex = {")
            && search.contains("[\"geo::shapes\",\"geo.shapes.html\"]")
            && search.contains("[\"std::buf\",\"std/std.buf.html\"]")
            && search.contains("\"handler.Count\""),
        "{search}"
    );
    let index = std::fs::read_to_string(out.join("index.html")).expect("html index");
    assert!(index.contains("href=\"geo.shapes.html\""), "{index}");
    let shapes = std::fs::read_to_string(out.join("geo.shapes.md")).expect("page");
    assert!(
        shapes.contains("A [`Buf`](std/std.buf.md#struct.Buf) of `n` points")
            && !shapes.contains("Probe"),
        "{shapes}"
    );
    assert!(
        html.contains("<a href=\"std/std.buf.html#struct.Buf\">Buf</a>"),
        "{html}"
    );
    assert!(out.join("std/std.buf.html").exists() && out.join("std/index.md").exists());
    let len = std::fs::read_to_string(out.join("geo.units.len.md")).expect("page");
    assert!(len.contains("[`shapes`](geo.shapes.md)"), "{len}");
    let checks = std::fs::read_to_string(out.join("geo.checks.md")).expect("page");
    assert!(
        checks.contains("Source: `checks.weir`. [Index]"),
        "{checks}"
    );

    let (code, text, stderr) = weir_in(&pkg, &["doc"]);
    assert_eq!(code, 0, "{stderr}");
    let concatenated: Vec<String> = (pages.iter())
        .map(|p| std::fs::read_to_string(out.join(p)).expect("page"))
        .collect();
    let concatenated: Vec<&str> = concatenated.iter().map(|t| t.trim_end()).collect();
    assert_eq!(text, concatenated.join("\n\n") + "\n");

    let (code, text, stderr) = weir_in(&pkg, &["doc", "units/len.weir"]);
    assert_eq!(code, 0, "{stderr}");
    assert!(
        text.contains("# Module `geo::units::len`") && !text.contains("geo::shapes"),
        "{text}"
    );

    let none = Scratch::new("doc-none");
    let (code, _, stderr) = weir_in(none.path(), &["doc"]);
    assert_eq!(code, 2, "{stderr}");
    let (code, _, stderr) = run("bad.weir", "pub fn f( {\n", &["doc"]);
    assert_eq!(code, 1, "{stderr}");
}

/// Decision 16449: `weir doc` of a file whose package's `weir.pkg` does not read names its line and
/// exits 2, as `weir check` does.
#[test]
fn doc_names_the_bad_line_of_a_manifest() {
    let dir = Scratch::new("doc-bad-pkg");
    std::fs::write(dir.join("weir.pkg"), "packge x\n").expect("write");
    std::fs::write(dir.join("main.weir"), "pub fn f() -> Int { 1 }\n").expect("write");
    let (code, out, stderr) = weir_in(dir.path(), &["doc", "main.weir"]);
    assert_eq!(code, 2, "{stderr}");
    assert!(out.is_empty(), "{out}");
    assert!(stderr.contains("weir.pkg:1: "), "{stderr}");
}

/// Decision 16449: `weir doc --std` shows the committed interface of a method of a type no module
/// declares (`Option`, `char`), as of any other.
#[test]
fn doc_std_shows_the_interface_of_built_in_types_methods() {
    let dir = Scratch::new("doc-std-built-in");
    let (code, out, stderr) = weir_in(dir.path(), &["doc", "--std"]);
    assert_eq!(code, 0, "{stderr}");
    for m in ["option", "char"] {
        let of = format!("Committed interface (`std/{m}.iface`): the signature alone.");
        assert!(out.contains(&of), "std::{m}");
    }
}

/// Decision 4214: a `use` of a package beside the user's own that no `dep` line names is
/// S-Module naming the `dep` line to add, as a nested package's is; decision 4213: `weir
/// interface --check` takes no option as its file.
#[test]
fn sibling_package_names_its_dep_line() {
    let dir = Scratch::new("pkg-sibling");
    write_tree(
        dir.path(),
        &[
            ("app/weir.pkg", "package app\n"),
            (
                "app/main.weir",
                "use ring::ring::{size};\n\nfn main() -> Int {\n    size()\n}\n",
            ),
            ("ring/weir.pkg", "package ring\n"),
            ("ring/ring.weir", "pub fn size() -> Int {\n    3\n}\n"),
        ],
    );
    let app = dir.join("app");
    let (code, _, err) = weir_in(&app, &["check", "--format", "short", "main.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("main.weir:1:1: error[S-Module]: `ring::ring` names no file of package `app`, and `ring` is no dependency of it; package `ring` is at `../ring`: add `dep ring path ../ring` to `app`'s weir.pkg"),
        "{err}"
    );
    let ring = dir.join("ring");
    let (code, _, err) = weir_in(
        &ring,
        &[
            "interface",
            "--format",
            "short",
            "--check",
            "--lib",
            "ring.iface",
            "ring.weir",
        ],
    );
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`--check` needs a value, not the option `--lib`"),
        "{err}"
    );
    let (code, out, err) = weir_in(
        &ring,
        &["interface", "--format", "short", "--bless", "ring.weir"],
    );
    assert_eq!((code, out.as_str()), (0, "wrote ring.iface\n"), "{err}");
    let (code, out, err) = weir_in(
        &ring,
        &[
            "interface",
            "--format",
            "short",
            "--check",
            "ring.iface",
            "ring.weir",
        ],
    );
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
}

/// The comparison and variant messages speak surface (decisions 4294–4296): the impl, bound,
/// views or `use` to write, both operand types, `[u8]` and `[u8; N]` for Core W's byte types,
/// and the enum a variant written without its `use` belongs to.
#[test]
fn comparison_messages_speak_surface() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let cases = [
        (
            "S-type-cmp-no-eq-impl.weir",
            "S-type-cmp-no-eq-impl.weir:10:5: error[S-Type]: `==` on `Token` needs an `Eq` impl: `impl Eq for Token = DeriveEq;` in its module, with `use std::cmp::{Eq, DeriveEq};`, or an impl of its own\n\
             S-type-cmp-no-eq-impl.weir:14:5: error[S-Type]: `<` on `T` needs an `Ord` impl: bound `T: Ord`\n\
             S-type-cmp-no-eq-impl.weir:18:5: error[S-Type]: `==` on `[Int; 2]` compares views: write `&a[..] == &b[..]`\n",
        ),
        (
            "S-type-cmp-two-types.weir",
            "S-type-cmp-two-types.weir:6:5: error[S-Type]: `==` compares two values of one type: the left is `&[u8]`, the right `Int`\n",
        ),
        (
            "S-type-cmp-bool-literal.weir",
            "S-type-cmp-bool-literal.weir:8:13: error[S-Type]: `<` compares two values of one type: the left is `Bool`, the right `Int`\n\
             S-type-cmp-bool-literal.weir:9:13: error[S-Type]: `>=` compares two values of one type: the left is `Bool`, the right `f64`\n\
             S-type-cmp-bool-literal.weir:10:13: error[S-Type]: `>` compares two values of one type: the left is `Bool`, the right `char`\n",
        ),
        (
            "W-type-cmp-int-bytes.weir",
            "W-type-cmp-int-bytes.weir:4:10: error[W-Type]: expected `Int`, found `&[u8]`\n\
             W-type-cmp-int-bytes.weir:4:20: error[W-Type]: expected `Int`, found `[u8; 4]`\n",
        ),
        (
            "S-name-variant-not-imported.weir",
            "S-name-variant-not-imported.weir:6:13: error[S-Name]: `Less` is not in scope; it is a variant of `std::cmp::Order`: write `Order::Less` with `use std::cmp::{Order};`\n",
        ),
    ];
    for (file, want) in cases {
        let (code, _, err) = weir_in(&dir, &["check", "--format", "short", file]);
        assert_eq!((code, err.as_str()), (1, want));
    }
}

/// `[]` and array patterns are refused in surface terms: the expected array type, both lengths
/// or both pattern shapes, and what a `const`-length, byte or non-`copy` array needs instead
/// (decisions 8960, 8961).
#[test]
fn array_messages_speak_surface() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let cases = [
        (
            "R-array-empty-literal-sites.weir",
            "R-array-empty-literal-sites.weir:4:23: error[S-Type]: `[]` is an empty array, and a `[Int; 3]` is expected\n",
        ),
        (
            "R-array-pattern-length.weir",
            "R-array-pattern-length.weir:6:9: error[S-Type]: an array pattern of 2 elements where an array of 3 is matched\n\
             R-array-pattern-length.weir:9:9: error[S-Type]: a `[_; 2]` pattern where a `[_; 3]` is matched\n",
        ),
        (
            "R-array-pattern-refused.weir",
            "R-array-pattern-refused.weir:14:9: error[S-Match]: binding element 0 of an array by value would move it out, and `Tag` is not `copy`: match a borrow (`let [a, b] = &arr;` binds `&` borrows of the elements), or take one with `replace(&mut arr[i], x)`\n\
             R-array-pattern-refused.weir:16:9: error[S-Match]: a pattern on a `&mut` array reaches one element at most, since each element's `&mut` borrow lends the whole array (R-Loan): bind one, or match `&arr` to borrow them shared\n\
             R-array-pattern-refused.weir:18:9: error[S-Type]: an array pattern takes apart an array of literal length, and this one has the `const` length `N`: index it (`a[i]`)\n\
             R-array-pattern-refused.weir:21:5: error[S-Match]: patterns not exhaustive: `[_, _]` is not covered; the pattern of a `let`, a `for` or a closure's parameter matches every value: for one that may not, write `let … else { … }` or `if let`\n",
        ),
    ];
    for (file, want) in cases {
        let (code, _, err) = weir_in(&dir, &["check", "--format", "short", file]);
        assert_eq!((code, err.as_str()), (1, want));
    }
}

/// The S-Name of a local in a length written in place says the length is a constant read at
/// module scope (decision 9611), and the S-Cap of a capability over an unsolved type says to
/// write the type (decision 9279), the S-Type of a `??` on no `Option` names the left side's
/// type and, for a `Result`, its `ok()` (decision 14981), and a field default's S-Name, and no
/// other of its errors, says the default is read at module scope: exact text, since
/// tests/surface pins only (rule, line).
#[test]
fn hint_messages_name_their_cause() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let cases = [
        (
            "R-array-len-in-place-scope.weir",
            "R-array-len-in-place-scope.weir:3:41: error[S-Name]: `n` is not in scope; a length written in place is a constant read at module scope: it may name `const`s and the module's types, not a local or a type parameter\n",
        ),
        (
            "S-cap-infer-later-use.weir",
            "S-cap-infer-later-use.weir:6:19: error[S-Cap]: no `std::cmp::Hash<_>` capability in scope, which `HashMap::new` needs; the type `_` is not known at this call, as inference does not read a later use: write it, on the `let` (`let m: Mutex<HashMap<char, usize>> = …`) or as the call's type arguments (`HashMap::<char, usize>::new()`)\n\
             S-cap-infer-later-use.weir:6:19: error[S-Cap]: no `std::cmp::Eq<_>` capability in scope, which `HashMap::new` needs; the type `_` is not known at this call, as inference does not read a later use: write it, on the `let` (`let m: Mutex<HashMap<char, usize>> = …`) or as the call's type arguments (`HashMap::<char, usize>::new()`)\n",
        ),
        (
            "R-coalesce-not-option.weir",
            "R-coalesce-not-option.weir:14:5: error[S-Type]: `??` takes an `Option` on its left, and this is `Result<Int, Str>`: on a `Result`, write `r.ok() ?? d`, or `r.unwrap_or(d)`\n\
             R-coalesce-not-option.weir:18:5: error[S-Type]: `??` takes an `Option` on its left, and this is no `Option`: `match` on the value instead\n\
             R-coalesce-not-option.weir:22:5: error[S-Type]: `??` takes an `Option` on its left, and this is `Wrap<Bool>`: `match` on the value instead\n",
        ),
        (
            "R-field-default-not-const.weir",
            "R-field-default-not-const.weir:37:12: error[S-Type]: field `value`'s type names `Holder`'s type parameter `T`, so it takes no default: a default is a `const`, one value for every `Holder`\n\
             R-field-default-not-const.weir:42:12: error[S-Type]: field `value`'s type names `Tagged`'s type parameter `T`, so it takes no default: a default is a `const`, one value for every `Tagged`\n\
             R-field-default-not-const.weir:21:14: error[S-Cap]: no `Log` capability in scope, which `noisy` needs\n\
             R-field-default-not-const.weir:32:14: error[S-Name]: `a` is not in scope; a field's default is a `const`, read at module scope: it may name the `const`s, functions and types of the struct's module, not another field or a type parameter\n\
             R-field-default-not-const.weir:16:8: error[W-Const]: `Box::new(1)` has type `Box<Int>`, which is not frozen: a `const` is `Unit`, `Bool`, `char`, an integer, a float, `Str`, a `&[u8]` view of static bytes, or an array, or a `forget` struct or enum without a home, whose elements and fields are frozen; build the value where it is used, in a function `fn default_owned_b()` returning `Box<Int>`, or in a local\n\
             R-field-default-not-const.weir:26:8: error[R-Comptime]: evaluating `boom()` halts: \"no default\"\n\
             R-field-default-not-const.weir:12:5: note: the panic site\n",
        ),
    ];
    for (file, want) in cases {
        let (code, _, err) = weir_in(&dir, &["check", "--format", "short", file]);
        assert_eq!((code, errors_only(&err).as_str()), (1, want));
    }
}

/// A length written in place is a generated `const`, which a message shows as written
/// (`Records::len_const`): `[Int; N + 1]`, never the Core W name `len__0`.
#[test]
fn in_place_length_is_shown_as_written() {
    let src =
        "const N: usize = 2;\n\nfn main() -> Int {\n    let _a: [Int; N + 1] = [1, 2];\n    0\n}\n";
    let (code, _, err) = run("len.weir", src, &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (
            1,
            "len.weir:4:28: error[W-Type]: expected `[Int; N + 1]`, found `[Int; 2]`\n",
        )
    );
}

/// A quoted type crosses into surface terms whatever it is the type of (decision 4856): a `fn`
/// type with its row, the ambient region unwritten; a table nothing has typed yet; a value with
/// no name; and R-ShapeStable's schematic `Ref<T>`.
#[test]
fn quoted_types_speak_surface() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let cases = [
        (
            "W-type-fn-rows-differ.weir",
            "W-type-fn-rows-differ.weir:4:65: error[W-Type]: expected `fn(Int) -> Int with Alloc`, found `fn(Int) -> Int with Panic`\n",
        ),
        (
            "R-fresh-slots-not-int.weir",
            "R-fresh-slots-not-int.weir:4:18: error[W-Type]: expected `Int`, found `Slots<_, _>`\n",
        ),
        (
            "R-shape-ref-argument-non-unique.weir",
            "R-shape-ref-argument-non-unique.weir:16:7: error[W-Type]: this `&mut` points into storage a `Ref` or `Rc` reaches, which every copy of the handle reaches: write it in place by assignment or a built-in, or hand the handle instead\n\
             R-shape-ref-argument-non-unique.weir:16:7: error[R-ShapeStable]: argument 1 borrows into an enum through a non-unique path (a `Ref<T>`, or `shared` handler state): code given it could borrow into a payload that another alias replaces\n\
             R-shape-ref-argument-non-unique.weir:16:5: error[R-Spawn]: `f` writes the storage of its region `r`, and an argument hands it region `a` at a position whose type does not name that storage: the callee sees them as distinct, and may share one with a cross-thread child while writing the other\n",
        ),
        // A shadowed region keeps its identity and the message says what it is; a destroyed
        // value's type is quoted as a type (round r9800).
        (
            "R-region-shadowed-owner.weir",
            "R-region-shadowed-owner.weir:10:69: error[R-Home]: field `to: Ref<P> in a#2` is in region `a#2`, but the value's home is `a`; `a#2` is the region of an inner `a`, which shadows an outer `a`\n",
        ),
    ];
    for (file, want) in cases {
        let (code, _, err) = weir_in(&dir, &["check", "--format", "short", file]);
        assert_eq!((code, err.as_str()), (1, want));
    }
}

/// Messages name what the author writes (round r9800): an integer literal's method, two types
/// alike but for their region, a range of a non-byte array, a type parameter's missing `owned`
/// at a loop iteration's end, a held task by its capture.
#[test]
fn messages_name_what_the_author_writes() {
    let cases = [
        (
            "lit.weir",
            "fn main() {\n    let n = 3;\n    n.nope();\n}\n",
            "lit.weir:3:7: error[S-Name]: unknown method `nope` on an integer literal\n",
        ),
        (
            "float.weir",
            "fn main() {\n    let x = 1.5;\n    x.nope();\n}\n",
            "float.weir:3:7: error[S-Name]: unknown method `nope` on a float literal\n",
        ),
        (
            "region.weir",
            "fn main() with Alloc {\n    let a = arena();\n    let b = arena();\n    let c = a;\n    c = b;\n}\n",
            "region.weir:5:9: error[W-Type]: expected `Arena in a`, found `Arena in b`; the two types differ only in region\n",
        ),
        (
            "range.weir",
            "struct R { keys: [u64; 8] }\nfn g(r: &mut R) {\n    let a = r.keys[..4];\n    r.keys[..2] = a;\n}\nfn main() {}\n",
            "range.weir:3:13: error[S-Type]: a range of `u64` elements is a view: write `&b[lo..hi]` or `&mut b[lo..hi]`, or call a slice method on it (`b[lo..hi].copy_from_slice(&src)`)\n\
             range.weir:4:5: error[S-Type]: a range of `u64` elements is a view, not a place: assign to one element `b[i]`, or copy into the range with `b[lo..hi].copy_from_slice(&src)`\n",
        ),
    ];
    for (file, src, want) in cases {
        let (code, _, err) = run(file, src, &["check", "--format", "short"]);
        assert_eq!((code, err.as_str()), (1, want));
    }
    let owned = "use std::buf::{Buf};\n\nfn fill<T>(n: usize, mk: fn(&usize) -> T) -> Buf<T> with Alloc {\n    \
                 let out: Buf<T> = Buf::new();\n    \
                 for i in 0..n { let b: Buf<usize> = Buf::new(); b.push(i); out.push(mk(&b[0usize])); destroy b };\n    \
                 out\n}\n\nfn main() {}\n";
    let (_, _, err) = run("owned.weir", owned, &["check", "--format", "short"]);
    let want = "owned.weir:5:64: error[R-Escape]: `out` holds a borrow of `b`, which ends with this block; a value of type parameter `T` counts as holding a borrow unless its bound says `owned`: declare `T: owned` (no borrow inside it, as Rust's `T: 'static`)\n\
                owned.weir:5:100: note: `b` ends here\n\
                owned.weir:3:9: note: 3 of the errors reported have this cause: `owned` on `T`, declared here, removes each\n\
                owned.weir:3:10: help: declare `T: owned`: no value of `T` holds a borrow\n";
    assert!(err.contains(want), "{err}");
    let held = "use std::task::{Pool};\n\n\
                fn count(xs: &[Int]) -> Int { let t = 0; for x in xs { t +%= *x }; t }\n\n\
                fn main() -> Int with Alloc, Lock, Reactor, Sys, Threads {\n    \
                let total = mutex(0);\n    \
                with Pool(slots(), 2, atomic(false)) {\n        \
                for k in 0..2usize {\n            \
                let lo = k *% 2;\n            \
                let hi = lo +% 2;\n            \
                if lo < hi && hi <= 4 {\n                \
                let input: [Int; 4] = [1, 2, 3, 4];\n                \
                let chunk = &input[lo..hi];\n                \
                let shared = &total;\n                \
                spawn(|| {\n                    \
                let part = count(chunk);\n                    \
                shared.with_lock(|t| { *t +%= part });\n                \
                })\n            }\n        }\n    };\n    \
                let r = total.with_lock(|t| *t);\n    destroy total;\n    r\n}\n";
    let (code, _, err) = run("held.weir", held, &["check", "--format", "short"]);
    let want = "held.weir:15:23: error[R-Escape]: `<held task capturing chunk>` holds a borrow of `input`, which ends with this block\n\
                held.weir:19:13: note: `input` ends here\n";
    assert_eq!((code, err.as_str()), (1, want));
}

/// An index of a base no index form takes (no array, `Buf`, slice or bytes) is one `S-Type` at
/// the index naming the base's type, not a byte read whose `u8` misleads what follows (issue
/// #10); a `Mutex` names the lock that reaches its payload, in a form that checks.
#[test]
fn index_of_an_unindexable_base_names_its_type() {
    let src = "fn main() with Lock {\n    let array = [0.0];\n    let mutex = mutex(array);\n    let _val = mutex[0].sqrt();\n}\n";
    let (code, _, err) = run("main.weir", src, &["check", "--format", "short"]);
    let want = "main.weir:4:16: error[S-Type]: cannot index a value of type `Mutex<[f64; 1]>`: lock it first, `mutex.with_lock(|a| a[0])`\n";
    assert_eq!((code, err.as_str()), (1, want));
    let fixed = src.replace("mutex[0].sqrt()", "mutex.with_lock(|a| a[0]).sqrt()");
    let (code, _, err) = run("main.weir", &fixed, &["check", "--format", "short"]);
    assert_eq!((code, err.as_str()), (0, ""));
    let src = "struct P { x: Int }\nfn main() {\n    let n: Int = 5;\n    let a = n[0];\n    let p = P { x: 1 };\n    let b = p[0];\n}\n";
    let (code, _, err) = run("other.weir", src, &["check", "--format", "short"]);
    let want = "other.weir:4:13: error[S-Type]: cannot index a value of type `Int`\n\
                other.weir:6:13: error[S-Type]: cannot index a value of type `P`\n";
    assert_eq!((code, err.as_str()), (1, want));
    // The lock's hint writes the index a name gives, and an `Atomic` names its load.
    let src = "fn main() with Lock, Panic {\n    let m = mutex([0, 1]);\n    let k = 1;\n    let v = m[k];\n    let at = atomic(5u64);\n    let b = at[0];\n}\n";
    let (code, _, err) = run("hint.weir", src, &["check", "--format", "short"]);
    let want = "hint.weir:4:13: error[S-Type]: cannot index a value of type `Mutex<[Int; 2]>`: lock it first, `m.with_lock(|a| a[k])`\n\
                hint.weir:6:13: error[S-Type]: cannot index a value of type `Atomic<u64>`: read its value first, `at.load(SeqCst)`\n";
    assert_eq!((code, err.as_str()), (1, want));
}

/// `new[c] V(…)` names a variant the file reaches, never one of a module it does not see:
/// a variant of `main.weir` is no variant in `m.weir` (decision 10069's `lower_new`).
#[test]
fn new_of_a_variant_out_of_scope_is_not_a_variant() {
    let scratch = Scratch::new("new-variant-out-of-scope");
    let m =
        "pub fn mk() -> Int with Alloc {\n    let b = new[alloc] V(3);\n    destroy b;\n    0\n}\n";
    let main = "use m;\nenum E: forget { V(Int), W }\nfn main() -> Int with Alloc { m::mk() }\n";
    write_tree(scratch.path(), &[("m.weir", m), ("main.weir", main)]);
    let (code, _, err) = weir_in(scratch.path(), &["check", "--format", "short", "main.weir"]);
    let want = "m.weir:2:24: error[S-Name]: `V` is not a variant\n";
    assert_eq!((code, err.as_str()), (1, want));
}

/// `a[i].f = x` on an array a `Ref` or `Rc` reaches, which W-Type clause 20 rejects as an `&mut`
/// of the element, names what to write instead: for a `copy` element, copy it out, write it and
/// store it back; for another, store a whole element (decision 7730).
#[test]
fn array_field_store_in_a_handle_names_the_whole_element_store() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "R-ref-array-elem-field-assign.weir",
        ],
    );
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "R-ref-array-elem-field-assign.weir:8:5: error[S-Type]: `a[i].f = x` writes through an \
         `&mut` of the element, and none is made into an array a `Ref` or `Rc` reaches: copy the \
         element out, write it and store it back, `let e = a[i]; e.f = x; a[i] = e`\n\
         R-ref-array-elem-field-assign.weir:10:5: error[S-Type]: `a[i].f = x` writes through an \
         `&mut` of the element, and none is made into an array a `Ref` or `Rc` reaches: store a \
         whole element, `a[i] = x`\n"
    );
}

/// A refutable `let` names the forms that take one (decision 4825).
#[test]
fn a_refutable_let_names_let_else_and_if_let() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let (code, _, err) = weir_in(
        &dir,
        &["check", "--format", "short", "R-let-pattern-refutable.weir"],
    );
    let first = err.lines().next().unwrap_or_default();
    let want = "R-let-pattern-refutable.weir:6:5: error[S-Match]: patterns not exhaustive: `None` is not covered; the pattern of a `let`, a `for` or a closure's parameter matches every value: for one that may not, write `let … else { … }` or `if let`";
    assert_eq!((code, first), (1, want));
}

/// The `char` diagnostics say what they found (decision 4893): S-Match's witness is the least
/// scalar value no arm tests, a parse error names the token it met (a character literal's text),
/// and an inherent `impl` of a built-in type is one S-Coherence, its place, never its type.
#[test]
fn char_diagnostics_name_what_they_found() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let cases = [
        (
            "S-match-char-not-exhaustive.weir",
            "S-match-char-not-exhaustive.weir:5:5: error[S-Match]: patterns not exhaustive: `'\\x02'` is not covered\n\
             S-match-char-not-exhaustive.weir:12:5: error[S-Match]: patterns not exhaustive: `Some('\\x01')` is not covered\n",
        ),
        (
            "S-parse-builtin-type.weir",
            "S-parse-builtin-type.weir:5:13: error[S-Parse]: expected `)`, found `<`\n\
             S-parse-builtin-type.weir:6:12: error[S-Parse]: expected `)`, found `::`\n\
             S-parse-builtin-type.weir:7:9: error[S-Parse]: expected type, found character 'a'\n",
        ),
        (
            "S-coherence-builtin-inherent-impl.weir",
            "S-coherence-builtin-inherent-impl.weir:5:1: error[S-Coherence]: inherent `impl` must be written in the module of its type\n\
             S-coherence-builtin-inherent-impl.weir:9:1: error[S-Coherence]: inherent `impl` must be written in the module of its type\n\
             S-coherence-builtin-inherent-impl.weir:15:1: error[S-Coherence]: inherent `impl` must be written in the module of its type\n",
        ),
    ];
    for (file, want) in cases {
        let (code, _, err) = weir_in(&dir, &["check", "--format", "short", file]);
        assert_eq!((code, err.as_str()), (1, want), "{file}");
    }
}

/// String literal patterns' diagnostics (decision 12500): S-Match's witness is `_` for the
/// strings no arm names and the literal as written where another position is left uncovered,
/// a tuple shown as one; S-Type names the type a literal of either kind met, and a scrutinee
/// already in error adds none.
#[test]
fn string_pattern_diagnostics_name_what_they_found() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let cases = [
        (
            "S-match-str-not-exhaustive.weir",
            "S-match-str-not-exhaustive.weir:6:5: error[S-Match]: patterns not exhaustive: `_` is not covered\n\
             S-match-str-not-exhaustive.weir:13:5: error[S-Match]: patterns not exhaustive: `Some(_)` is not covered\n\
             S-match-str-not-exhaustive.weir:20:5: error[S-Match]: patterns not exhaustive: `(\"a\\n\", false)` is not covered\n",
        ),
        (
            "S-type-match-str-pattern.weir",
            "S-type-match-str-pattern.weir:13:9: error[S-Type]: a byte string pattern where `Str` is matched\n\
             S-type-match-str-pattern.weir:20:9: error[S-Type]: a string pattern where `&[u8]` is matched\n\
             S-type-match-str-pattern.weir:27:15: error[S-Type]: a byte string pattern where a string is matched\n\
             S-type-match-str-pattern.weir:34:9: error[S-Type]: a string pattern where `&Str` is matched: write `*` before it, for what it points to\n\
             S-type-match-str-pattern.weir:33:11: help: match what it points to\n\
             S-type-match-str-pattern.weir:41:9: error[S-Type]: a string pattern where `Int` is matched\n\
             S-type-match-str-pattern.weir:48:9: error[S-Type]: a byte string pattern where `Buf<u8>` is matched\n\
             S-type-match-str-pattern.weir:54:11: error[S-Name]: `nope` is not in scope\n",
        ),
    ];
    for (file, want) in cases {
        let (code, _, err) = weir_in(&dir, &["check", "--format", "short", file]);
        assert_eq!((code, err.as_str()), (1, want), "{file}");
    }
}

/// One position tests at most 1000 distinct string literals (`MAX_NESTING`), the nesting a
/// written `else if` chain may have, since its `else if`s nest one a literal (decision 12502):
/// a `match` of 1000 checks, one of 1001 byte strings is S-Match, too large, at its first
/// literal, naming the count and the remedy; reported once for a position a guard's fall-through
/// tests again, and once for each of two positions.
#[test]
fn one_position_tests_at_most_a_thousand_string_literals() {
    let program = |n: usize, bytes: bool| {
        let (b, ty) = if bytes { ("b", "&[u8]") } else { ("", "Str") };
        let arms: String = (0..n)
            .map(|i| format!("        {b}\"w{i}\" => {i},\n"))
            .collect();
        format!(
            "fn f(s: {ty}) -> Int {{\n    match s {{\n{arms}        _ => -1,\n    }}\n}}\n\n\
             fn main() -> Int {{\n    f({b}\"w7\")\n}}\n"
        )
    };
    let (code, _, err) = run("words.weir", &program(1000, false), &["check"]);
    assert_eq!((code, err.as_str()), (0, ""));
    let (code, _, err) = run(
        "words.weir",
        &program(1001, true),
        &["check", "--format", "short"],
    );
    let want = "words.weir:3:9: error[S-Match]: `match` too large: one position tests 1001 \
                distinct byte-string literals, one nested `else if` each, more than the 1000 a \
                chain may nest; split it into nested `match`es, or test the length or a prefix \
                first\n";
    assert_eq!((code, err.as_str()), (1, want));
    let too_large = |n: usize| {
        format!(
            "error[S-Match]: `match` too large: one position tests {n} distinct string literals, \
             one nested `else if` each, more than the 1000 a chain may nest; split it into nested \
             `match`es, or test the length or a prefix first\n"
        )
    };
    let arms = |row: &dyn Fn(usize) -> String| -> String { (0..1001).map(row).collect() };
    // The literals after a guarded arm: tested under its leaf and in the other branch.
    let again = arms(&|i| format!("        (_, \"w{i}\") => {i},\n"));
    let again = format!(
        "fn f(t: (Bool, Str), g: Bool) -> Int {{\n    match t {{\n        (true, _) if g => -2,\n\
         {again}        _ => -1,\n    }}\n}}\n\nfn main() -> Int {{\n    f((true, \"w7\"), false)\n}}\n"
    );
    let (code, _, err) = run("again.weir", &again, &["check", "--format", "short"]);
    let want = format!("again.weir:4:13: {}", too_large(1001));
    assert_eq!((code, err), (1, want));
    // Two positions, one under each branch of a `Bool`.
    let two = arms(&|i| format!("        (true, \"w{i}\", _) => {i},\n"))
        + &arms(&|i| format!("        (false, _, \"w{i}\") => {i},\n"));
    let two = format!(
        "fn f(t: (Bool, Str, Str)) -> Int {{\n    match t {{\n{two}        _ => -1,\n    }}\n}}\n\n\
         fn main() -> Int {{\n    f((true, \"w7\", \"\"))\n}}\n"
    );
    let (code, _, err) = run("two.weir", &two, &["check", "--format", "short"]);
    let want = format!(
        "two.weir:3:16: {}two.weir:1004:20: {}",
        too_large(1001),
        too_large(1001)
    );
    assert_eq!((code, err), (1, want));
}

/// Interval coverage's witness is the least value no arm covers, a bound of its type by name
/// (decision 5410): `128` mid-`u8`, `i8::MIN`, `u8::MAX`, `Int::MIN` and `Int::MAX`, `u64::MAX`,
/// `0` and `-1` between open ranges.
#[test]
fn int_coverage_names_the_least_uncovered_value() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let (code, _, err) = weir_in(
        &dir,
        &["check", "--format", "short", "S-match-range-gap.weir"],
    );
    let gap = "S-match-range-gap.weir:7:5: error[S-Match]: patterns not exhaustive: `128` is not covered\n\
               S-match-range-gap.weir:14:5: error[S-Match]: patterns not exhaustive: `i8::MIN` is not covered\n\
               S-match-range-gap.weir:21:5: error[S-Match]: patterns not exhaustive: `'['` is not covered\n\
               S-match-range-gap.weir:29:5: error[S-Match]: patterns not exhaustive: `Some(10)` is not covered\n";
    assert_eq!((code, err.as_str()), (1, gap));
    let (code, _, err) = weir_in(
        &dir,
        &["check", "--format", "short", "S-match-int-edges.weir"],
    );
    let ints: Vec<&str> = err.lines().take(6).collect();
    let want = [
        "S-match-int-edges.weir:12:5: error[S-Match]: patterns not exhaustive: `u8::MAX` is not covered",
        "S-match-int-edges.weir:18:5: error[S-Match]: patterns not exhaustive: `Int::MIN` is not covered",
        "S-match-int-edges.weir:24:5: error[S-Match]: patterns not exhaustive: `Int::MAX` is not covered",
        "S-match-int-edges.weir:31:5: error[S-Match]: patterns not exhaustive: `0` is not covered",
        "S-match-int-edges.weir:38:5: error[S-Match]: patterns not exhaustive: `-1` is not covered",
        "S-match-int-edges.weir:45:5: error[S-Match]: patterns not exhaustive: `u64::MAX` is not covered",
    ];
    assert_eq!((code, ints), (1, want.to_vec()));
}

/// What a `match` elaborates to (decision 5410): a field local tested before its arm binds it
/// is named after the binder of that field, the first row's that has one (`x__p1`, `y__p2`);
/// adjacent values one arm takes are one interval test. A negative literal pattern's span
/// covers its sign and its digits.
#[test]
fn match_elaboration_names_fields_and_merges_intervals() {
    let src = "enum T {\n    A(Int, Int),\n    B,\n}\n\n\
               fn f(t: T) -> Int {\n    match t {\n        A(0, y) => y,\n        A(x, 1) => x,\n        _ => 0,\n    }\n}\n\n\
               fn g(n: Int) -> Int {\n    match n {\n        1 | 2 => 1,\n        _ => 0,\n    }\n}\n\n\
               fn main() -> Int {\n    f(B) +% g(1)\n}\n";
    let (code, out) = weir("e.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{out}");
    let f = "    match t {\n        A(x__p1, y__p2) => if x__p1 == 0 {\n";
    let g = "        if if __p1 >= 1 { __p1 <= 2 } else { false } { 1 } else { 0 }\n";
    assert!(out.contains(f) && out.contains(g), "{out}");

    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "S-type-negative-literal-range.weir";
    let (code, out, err) = weir_in(&dir, &["check", "--format", "json", f]);
    assert_eq!(code, 1, "{err}");
    let span = r#""primary":{"file":"S-type-negative-literal-range.weir","line":9,"col":9,"end_line":9,"end_col":11}"#;
    assert!(out.contains(span), "{out}");
}

/// A qualified name's `S-Name` says why it names nothing (decision 4901): its module is out of
/// scope, lacks the item or holds another kind; a bare atom gets the declared-name hint only
/// when it is an effect's lowercase form; a path with no module in scope names its leading
/// lowercase segments; an effect or function before `::` names no type. Its span runs from the
/// first segment to the name (`--format json`'s `end_col`). A local `enum Order` in scope is
/// the `Order` of `Order::Less`, whatever std's has; an `impl` head's path needs an identifier
/// after each `::`.
#[test]
fn qualified_name_diagnostics_name_what_failed() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "S-name-qualified-messages.weir";
    let want = "\
        S-name-qualified-messages.weir:4:20: error[S-Name]: unknown effect or limit `cmp::Nope`: module `std::cmp` has no item `Nope`\n\
        S-name-qualified-messages.weir:5:20: error[S-Name]: unknown effect or limit `cmp::Order`: `cmp::Order` is another kind of item\n\
        S-name-qualified-messages.weir:6:20: error[S-Name]: unknown effect or limit `fs::Fs`: no module `fs` is in scope here (`use std::fs;` brings it in, or write `std::fs::…`)\n\
        S-name-qualified-messages.weir:7:20: error[S-Name]: unknown effect or limit `log` (a row names an effect as declared: `Log`)\n\
        S-name-qualified-messages.weir:8:20: error[S-Name]: unknown effect or limit `Nope`\n\
        S-name-qualified-messages.weir:9:20: error[S-Name]: unknown effect or limit `cmp::Log`: module `std::cmp` has no item `Log`\n\
        S-name-qualified-messages.weir:14:20: error[S-Name]: unknown effect or limit `nope`\n\
        S-name-qualified-messages.weir:12:5: error[S-Name]: no module `foo::bar` is in scope here (`use foo::bar;` brings it in)\n\
        S-name-qualified-messages.weir:12:24: error[S-Name]: unknown enum, type, or module `Log`\n\
        S-name-qualified-messages.weir:12:36: error[S-Name]: no module `one` is in scope here (`use one;` brings it in)\n";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!((code, err.as_str()), (1, want));
    let (code, out, err) = weir_in(&dir, &["check", "--format", "json", f]);
    assert_eq!(code, 1, "{err}");
    let span = r#""primary":{"file":"S-name-qualified-messages.weir","line":4,"col":20,"end_line":4,"end_col":29}"#;
    assert!(out.contains(span), "{out}");

    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "S-name-variant-of-namesake-enum.weir",
        ],
    );
    assert_eq!(code, 1, "{err}");
    let local = "S-name-variant-of-namesake-enum.weir:5:20: error[S-Name]: enum `Order` has no variant `Less`\n";
    assert!(
        err.contains(local) && !err.contains("is not in scope"),
        "{err}"
    );

    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "S-parse-impl-path-turbofish.weir",
        ],
    );
    let want =
        "S-parse-impl-path-turbofish.weir:3:9: error[S-Parse]: expected identifier, found `<`\n";
    assert_eq!((code, err.as_str()), (1, want));
}

/// `Self::x` names nothing outside an `impl` or trait, and its `S-Name` says where `Self` means
/// something (issue #5); in a trait's provided method and in an `impl` it reads as the type
/// written out would, so an item it lacks is named as missing from `Self`.
#[test]
fn self_path_diagnostics_name_where_self_is_meaningful() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let want = "\
        S-name-self-path.weir:33:13: error[S-Name]: `Self` names the type of the enclosing `impl` or trait, and is meaningful only inside one\n\
        S-name-self-path.weir:23:13: error[S-Name]: unknown variant `Self::Left`\n\
        S-name-self-path.weir:28:15: error[S-Name]: enum `Self` has no variant `Right`\n\
        S-name-self-path.weir:10:15: error[S-Name]: type `Self` has no method or const `nope`\n";
    let (code, _, err) = weir_in(
        &dir,
        &["check", "--format", "short", "S-name-self-path.weir"],
    );
    assert_eq!((code, err.as_str()), (1, want));
}

/// A bare unknown trait name that a loaded std module declares as a public trait names its
/// import (decision 9253); one that std declares as another kind of item (`Buf`, a struct)
/// names none, since the import would not make it a trait (decision 9255).
#[test]
fn unknown_bare_trait_names_a_std_trait_import_only() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "S-name-unimported-std-trait.weir",
        ],
    );
    let hint = "S-name-unimported-std-trait.weir:5:13: error[S-Name]: unknown trait `Iterator`: `std::iter` declares it (`use std::iter::{Iterator};`)\n";
    assert!(code == 1 && err.contains(hint), "{err}");
    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "S-name-std-struct-as-bound.weir",
        ],
    );
    let want = "S-name-std-struct-as-bound.weir:3:13: error[S-Name]: unknown trait `Buf`\n";
    assert_eq!((code, errors_only(&err).as_str()), (1, want));
}

/// std's `use` hint follows one rule at every use that reports an unknown name (`Env::unresolved`,
/// defect D3): given only when nothing of that name is in the file's scope in any namespace. A
/// type (`Duration`, two enums' variant), a call (`Reverse`, the program's enum; `log`, an
/// imported module; `Buf`, an imported struct, is the S-Type of a braced struct called), a value (`Log`, its effect) and a path's prefix
/// (`Parser`, its function; `Debug`, an imported enum's variant) naming another kind of thing
/// get none, since the `use` would collide; `String`, `max`, `Instant` and `Date`, which nothing
/// in scope binds, each get std's. A name std has no item of (`nope`) is reported at each call.
#[test]
fn std_use_hint_only_for_names_nothing_in_scope_binds() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "S-name-std-hint-in-scope.weir";
    let want = "\
        S-name-std-hint-in-scope.weir:10:9: error[S-Name]: `Duration` names a variant of `A` and of `B`: write `A::Duration` or `B::Duration`\n\
        S-name-std-hint-in-scope.weir:10:9: error[S-Name]: unknown type `Duration`\n\
        S-name-std-hint-in-scope.weir:10:22: error[S-Name]: unknown type `String`; it is `std::string::String`: add `use std::string::{String};`\n\
        S-name-std-hint-in-scope.weir:12:13: error[S-Name]: unknown function `Reverse`\n\
        S-name-std-hint-in-scope.weir:13:13: error[S-Name]: unknown function `max`; it is `std::cmp::max`: add `use std::cmp::{max};`\n\
        S-name-std-hint-in-scope.weir:14:13: error[S-Name]: `Log` is not in scope\n\
        S-name-std-hint-in-scope.weir:15:13: error[S-Name]: `Instant` is not in scope; it is `std::time::Instant`: add `use std::time::{Instant};`\n\
        S-name-std-hint-in-scope.weir:16:13: error[S-Name]: unknown enum, type, or module `Parser`\n\
        S-name-std-hint-in-scope.weir:17:13: error[S-Name]: unknown enum, type, or module `Date`; it is `std::calendar::Date`: add `use std::calendar::{Date};`\n\
        S-name-std-hint-in-scope.weir:19:13: error[S-Name]: unknown function `log`\n\
        S-name-std-hint-in-scope.weir:20:13: error[S-Name]: unknown enum, type, or module `Debug`\n\
        S-name-std-hint-in-scope.weir:18:13: error[S-Type]: struct `Buf` names its fields, so `Buf(…)` builds none: build it with what its module offers\n\
        S-name-std-hint-in-scope.weir:21:13: error[S-Name]: unknown function `nope`\n\
        S-name-std-hint-in-scope.weir:22:13: error[S-Name]: unknown function `nope`\n";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!((code, errors_only(&err).as_str()), (1, want));
}

/// The hint for an unknown trait in a bound names std's module of that name whichever modules
/// the program loaded: rule L leaves this program without `std::debug`, `std::string` and
/// `std::codec`, as `--format json` does.
#[test]
fn std_trait_hint_does_not_depend_on_loaded_modules() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "S-name-std-trait-hint-unloaded.weir";
    let want = "\
        S-name-std-trait-hint-unloaded.weir:5:9: error[S-Name]: unknown trait `Debug`: `std::debug` declares it (`use std::debug::{Debug};`)\n\
        S-name-std-trait-hint-unloaded.weir:6:9: error[S-Name]: unknown trait `Display`: `std::string` declares it (`use std::string::{Display};`)\n\
        S-name-std-trait-hint-unloaded.weir:7:9: error[S-Name]: unknown trait `Encode`: `std::codec` declares it (`use std::codec::{Encode};`)\n";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!((code, errors_only(&err).as_str()), (1, want));
    let (code, out, _) = weir_in(&dir, &["check", "--format", "json", f]);
    assert_eq!(code, 1);
    for m in ["std::debug", "std::string", "std::codec"] {
        assert!(out.contains(&format!("`{m}` declares it")), "{out}");
    }
}

/// An effect-generic handler's diagnostics (surface.md §3, decision 4910) name what failed: each
/// op parameter restriction its own (a borrow, `keep`, `held`, a seventh parameter), the trait
/// bound's type alone when the trait takes no other argument, and an instance by its template
/// and effect with the effect's type arguments (`Traced::<Log<Int>>`, not its Core W name).
/// The span of a `with H::<X>` runs from the path's first segment to the `>` (`--format
/// json`'s `end_col`; `m::Traced::<Risky>` from `m`). A second instance of one template and
/// effect, at other type arguments, is named `H__X__2` (`weir elaborate`).
#[test]
fn effect_generic_diagnostics_name_what_failed() {
    let dir = Path::new(ROOT).join("tests/surface/reject");
    let f = "S-effectgeneric-op-params.weir";
    let want = "\
        S-effectgeneric-op-params.weir:31:10: error[S-EffectGeneric]: `Traced::<Peek>` cannot handle op `peek`: its parameter `b` is a borrow, and the generic clause takes owned arguments\n\
        S-effectgeneric-op-params.weir:32:10: error[S-EffectGeneric]: `Traced::<Stash>` cannot handle op `stash`: its parameter `b` is `keep`, and the generic clause takes owned arguments\n\
        S-effectgeneric-op-params.weir:33:10: error[S-EffectGeneric]: `Traced::<Later>` cannot handle op `later`: its parameter `f` is `held`, and the generic clause takes owned arguments\n\
        S-effectgeneric-op-params.weir:34:10: error[S-EffectGeneric]: `Traced::<Seven>` cannot handle op `seven`: it has 7 parameters, and its arguments reach the clause as one tuple of at most 6\n";
    let (code, _, err) = weir_in(&dir, &["check", "--format", "short", f]);
    assert_eq!((code, errors_only(&err).as_str()), (1, want));
    let (code, out, err) = weir_in(&dir, &["check", "--format", "json", f]);
    assert_eq!(code, 1, "{err}");
    let span = r#""primary":{"file":"S-effectgeneric-op-params.weir","line":31,"col":10,"end_line":31,"end_col":23}"#;
    assert!(out.contains(span), "{out}");

    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "S-effectgeneric-op-bound.weir",
        ],
    );
    let want = "S-effectgeneric-op-bound.weir:38:14: error[S-EffectGeneric]: `Weighed::<Log>` cannot handle op `name`: the generic clause bounds `A` by `Weight`, and `Str` has no impl of it\n";
    assert_eq!((code, errors_only(&err).as_str()), (1, want));

    let (code, _, err) = weir_in(
        &dir,
        &[
            "check",
            "--format",
            "short",
            "R-generic-handler-instance-bound.weir",
        ],
    );
    let want = "R-generic-handler-instance-bound.weir:23:9: error[R-Bound]: the `Log<Int>` capability supplied for `E` does not satisfy handler `Traced::<Log<Int>>`'s bound: `E: portable`, as declared: declare `Quiet` `shared`\n";
    assert_eq!((code, errors_only(&err).as_str()), (1, want));

    let scratch = Scratch::new("effect-generic-qualified");
    let m = "use std::effect::{Op};\n\npub handler Traced<E: effect>: shared for E with E {\n    fn _<A, R>(op: Op, args: A) -> R {\n        forward(args)\n    }\n}\n";
    let main = "use m;\neffect Risky { raise fn fail(n: Int) -> !; }\nfn main() -> Int {\n    with m::Traced::<Risky> { 0 }\n}\n";
    write_tree(scratch.path(), &[("m.weir", m), ("main.weir", main)]);
    let (code, _, err) = weir_in(scratch.path(), &["check", "--format", "short", "main.weir"]);
    let want = "main.weir:4:10: error[S-EffectGeneric]: `Traced::<Risky>` cannot handle op `fail`: it is `raise`, which never answers, so the generic clause has no result to give\n";
    assert_eq!((code, errors_only(&err).as_str()), (1, want));

    let accept = Path::new(ROOT).join("tests/surface/accept");
    let f = "A-generic-handler-effect-args.weir";
    let (code, out, err) = weir_in(&accept, &["elaborate", "--format", "short", f]);
    assert_eq!(code, 0, "{err}");
    for h in [
        "handler Traced__Store[E: Store<Int>] for Store<Int> shared {",
        "handler Traced__Store__2[E: Store<Bool>] for Store<Bool> shared {",
        "handler Traced__Store__2__put[E: Store<Bool>] for Forward__std__effect<Bool, Unit> shared {",
    ] {
        assert!(out.lines().any(|l| l == h), "{h}\n{out}");
    }
}

/// A path through a module of three segments (`use a::b::c;`) names that module's struct's
/// function (`a::b::c::T::make()`) and its enum's variants, as a pattern and a value, and a
/// type of it through the `use`'s last segment (`c::E`): `resolve_item_path` and
/// `resolve_variant_path` take the module prefix of a five-segment path (decision 4901).
#[test]
fn a_three_segment_module_path_names_its_types_members() {
    let dir = Scratch::new("three-segment-path");
    std::fs::create_dir_all(dir.join("a/b")).expect("mkdir a/b");
    let c = "pub struct T: copy { x: Int }\nimpl T { pub fn make() -> Int { 40 } }\npub enum E: copy { V, W }\n";
    std::fs::write(dir.join("a/b/c.weir"), c).expect("write a/b/c");
    let main = "use a::b::c;\n\
        fn pick(e: c::E) -> Int { match e { a::b::c::E::V => 1, a::b::c::E::W => 2 } }\n\
        fn main() -> Int { a::b::c::T::make() +% pick(a::b::c::E::W) }\n";
    std::fs::write(dir.join("main.weir"), main).expect("write entry");
    let (code, out, err) = weir_in(dir.path(), &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 42\ntrace: \n"),
        "{err}"
    );
}

/// `use dep;` naming a dependency alone is `S-Module` saying it is a package and how to `use`
/// one of its modules.
#[test]
fn use_of_a_dependency_alone_names_its_modules() {
    let dir = Scratch::new("dep-alone");
    dep_package(
        &dir.join("geometry"),
        "package geometry\n",
        ("area.weir", DEP_AREA),
    );
    let shop = dir.join("shop");
    let manifest = "package shop\ndep geometry path ../geometry with { Panic }\n";
    let main = "use geometry;\nfn main() -> Int { 0 }\n";
    write_tree(&shop, &[("weir.pkg", manifest), ("main.weir", main)]);
    let (code, _, err) = weir_home(
        &shop,
        &dir.join("cache"),
        &["check", "--format", "short", "main.weir"],
    );
    assert_eq!(code, 1, "{err}");
    let want = "main.weir:1:1: error[S-Module]: `geometry` is a dependency, a package: `use` one of its modules, `geometry::<module>`";
    assert!(err.contains(want), "{err}");
}

/// `weir <args>` in the repository root.
fn weir_root(args: &[&str]) -> (i32, String, String) {
    weir_in(Path::new(ROOT), args)
}

/// The commands `weir --help` lists.
fn commands() -> Vec<String> {
    let (code, out, err) = weir_root(&["--help"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    let rows = out.split_once("commands:\n").expect("a command list").1;
    let names = rows.lines().take_while(|l| !l.is_empty());
    let names: Vec<String> = names
        .map(|l| l.split_whitespace().next().expect("a name").to_string())
        .filter(|n| n != "help")
        .collect();
    assert!(names.len() >= 13, "{out}");
    names
}

/// `weir <cmd> --help`'s usage lines.
fn usage_of(cmd: &str) -> String {
    let (code, out, err) = weir_root(&[cmd, "--help"]);
    assert_eq!((code, err.as_str()), (0, ""), "{cmd}: {out}");
    let from = out.find("usage: ").expect("a usage");
    let usage = out[from..].split("\n\n").next().expect("usage lines");
    usage.trim_end().to_string()
}

#[test]
fn help_names_every_command_on_stdout() {
    let (_, top, _) = weir_root(&["--help"]);
    let first = top.lines().next().expect("a first line");
    assert!(first.starts_with("weir: "), "{top}");
    assert!(
        top.ends_with("`weir <command> --help` describes a command and its options.\n"),
        "{top}"
    );
    for alias in ["-h", "help"] {
        assert_eq!(weir_root(&[alias]), (0, top.clone(), String::new()));
    }
    for cmd in commands() {
        let (code, out, err) = weir_root(&[&cmd, "--help"]);
        assert_eq!((code, err.as_str()), (0, ""), "{cmd}");
        assert!(out.starts_with(&format!("weir {cmd}: ")), "{out}");
        assert!(out.contains(&format!("\nusage: weir {cmd}")), "{out}");
        assert_eq!(weir_root(&[&cmd, "-h"]).1, out, "{cmd}");
        assert_eq!(weir_root(&["help", &cmd]).1, out, "{cmd}");
        // Every option the usage names has a line, and every line an option of the usage.
        let usage = usage_of(&cmd);
        let rows = out.split_once("\noptions:\n").map_or("", |(_, rows)| rows);
        let described: Vec<&str> = rows
            .lines()
            .map(|l| l.split_whitespace().next().expect("an option"))
            .map(|o| o.split('[').next().expect("a flag"))
            .collect();
        for word in usage.split(|c: char| c.is_whitespace() || "[]|=".contains(c)) {
            if word.starts_with('-') && word.len() > 1 && !word.starts_with("-<") {
                assert!(described.contains(&word), "{cmd}: no line for {word}");
            }
        }
        for flag in described {
            assert!(usage.contains(flag), "{cmd}: usage lacks {flag}");
        }
    }
    // After `--` the arguments are the program's.
    let dir = Scratch::new("cli-help");
    std::fs::write(dir.join("zero.weir"), "fn main() -> Int { 0 }\n").expect("write");
    let (code, out, _) = weir_in(dir.path(), &["run", "zero.weir", "--", "--help"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 0\ntrace: \n"));
}

/// Decision 5398 (gap 92): the program's arguments reach it in the simulated world as on the
/// host, as a native binary's do under `WEIR_DEVICE=sim`; the environment's variables do not.
#[test]
fn sim_world_passes_program_arguments() {
    let dir = Scratch::new("cli-sim-args");
    let src = "use std::env::{args_len, var};\n\nfn main() -> Int with Env, Alloc {\n    let v = match var(b\"WEIR_TEST_VAR\") { Some(b) => b.len().wrap::<Int>(), None => -1 };\n    args_len().wrap::<Int>() *% 10 +% v\n}\n";
    std::fs::write(dir.join("args.weir"), src).expect("write");
    for (device, want) in [(None, "value 25"), (Some("sim"), "value 19")] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_weir"));
        cmd.current_dir(dir.path()).env("WEIR_TEST_VAR", "hello");
        cmd.env_remove("WEIR_DEVICE");
        if let Some(d) = device {
            cmd.env("WEIR_DEVICE", d);
        }
        let out = (cmd.args(["run", "args.weir", "--", "5", "3"]))
            .output_within(common::RUN_LIMIT)
            .expect("run weir");
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(text, format!("outcome: {want}\ntrace: \n"), "{device:?}");
    }
}

/// Decision 9462 (systems.md §18.4): `WEIR_CPU` names the features the interpreter's root `Cpu`
/// answers present, every one when unset, in `weir run`, `explore` and `test` alike, so a test
/// reaches both branches of a feature test; a feature handler installed where the set lacks its
/// feature halts, and a name that is no feature is refused before the run.
#[test]
fn weir_cpu_sets_the_interpreters_features() {
    let dispatch = Path::new(ROOT).join("tests/corpus/accept/A-cpu-feature-dispatch.w");
    let src = "fn main[cpu: Cpu]() -> Int { if cpu.avx2() { 1 } else { 0 } +% if cpu.sse42() { 10 } else { 0 } +% if cpu.avx512() { 100 } else { 0 } +% if cpu.bmi2() { 1000 } else { 0 } }\n";
    let dir = Scratch::new("cli-cpu");
    std::fs::write(dir.join("ask.w"), src).expect("write");
    let wide = "fn main[cpu: Cpu]() -> Int { with t = HasAvx512[cpu]() { 1 } }\n";
    std::fs::write(dir.join("wide.w"), wide).expect("write");
    // The interpreter's one level, `Isa.level()`'s answer for every capability: the widest of
    // `Widest`'s that the set names (systems.md §18.4 "A kernel chosen by level").
    let level = "fn rank[i: Isa]() -> Int { match i.level() { Baseline => 0, X86V2 => 2, X86V3 => 3, X86V4 => 4 } }\nfn main() -> Int { with i = Widest() { rank[i]() } }\n";
    std::fs::write(dir.join("level.w"), level).expect("write");
    let (ask, wide, level) = (dir.join("ask.w"), dir.join("wide.w"), dir.join("level.w"));
    let cases: [(Option<&str>, &Path, &str, &str); 13] = [
        (None, &ask, "run", "outcome: value 1111"),
        (Some("all"), &ask, "run", "outcome: value 1111"),
        (Some("none"), &ask, "run", "outcome: value 0"),
        (Some("avx2"), &ask, "run", "outcome: value 11"),
        (
            Some("avx512, bmi2"),
            &ask,
            "explore",
            "  value 1111: 1 paths",
        ),
        (Some("none"), &dispatch, "run", "outcome: value 24"),
        (Some("avx512"), &wide, "run", "outcome: value 1"),
        (
            Some("avx2,bmi2"),
            &wide,
            "run",
            "outcome: halt \"the CPU lacks `Avx512`\"",
        ),
        (None, &level, "run", "outcome: value 3"),
        (Some("none"), &level, "run", "outcome: value 0"),
        (Some("avx2"), &level, "run", "outcome: value 2"),
        (Some("sse42,bmi2"), &level, "run", "outcome: value 2"),
        (Some("avx512,bmi2"), &level, "run", "outcome: value 3"),
    ];
    for (set, file, cmd, want) in cases {
        let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
        c.env_remove("WEIR_CPU");
        if let Some(s) = set {
            c.env("WEIR_CPU", s);
        }
        let out = (c.arg(cmd).arg(file))
            .output_within(common::RUN_LIMIT)
            .expect("run weir");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.lines().any(|l| l == want), "{set:?} {cmd}: {text}");
    }
    let mut c = Command::new(env!("CARGO_BIN_EXE_weir"));
    let out = (c.env("WEIR_CPU", "avx3").arg("run").arg(&ask))
        .output_within(common::RUN_LIMIT)
        .expect("run weir");
    let err = String::from_utf8_lossy(&out.stderr);
    assert_ne!(out.status.code(), Some(0));
    assert!(
        err.contains("`WEIR_CPU` names `avx3`, which is no feature"),
        "{err}"
    );
}

/// docs/commands.md gives each command's synopsis as `weir <command> --help` prints it.
#[test]
fn docs_repeat_each_usage() {
    let docs = std::fs::read_to_string(Path::new(ROOT).join("docs/commands.md")).expect("docs");
    for cmd in commands() {
        let usage = usage_of(&cmd);
        assert!(
            docs.contains(&format!("```text\n{usage}\n```")),
            "docs/commands.md lacks `weir {cmd}`'s usage:\n{usage}"
        );
    }
}

/// `weir check`'s default layout: the header, the position, the source line with carets under
/// the span, then the fix with its line as the fix leaves it, `+` under what it inserts.
#[test]
fn check_human_format_shows_an_excerpt_a_caret_and_the_fix() {
    let src = "fn f() -> Int { let b = Box::new(1); *b }\nfn main() -> Int with Alloc { f() }\n";
    let (code, out, err) = run("fix.weir", src, &["check"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!(
        err,
        "error[S-Cap]: no `Alloc` capability in scope
 --> fix.weir:1:25
  |
1 | fn f() -> Int { let b = Box::new(1); *b }
  |                         ^^^^^^^^^^^
help: add `Alloc` to the row of `f`
  |
1 | fn f() -> Int with Alloc { let b = Box::new(1); *b }
  |               +++++++++++

"
    );
}

/// A span over three lines shows them all, carets under its first and last; one over more shows
/// its first and last line and `...` for the rest.
#[test]
fn check_human_format_marks_a_span_over_several_lines() {
    let three = "trait T { fn f(self); }\nstruct S {}\nimpl T for S { fn f(self) {} }\nimpl T for S {\n    fn f(self) {}\n}\nfn main() {}\n";
    let (code, _, err) = run("three.weir", three, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "error[S-Coherence]: duplicate `impl` of `T` for `S`
 --> three.weir:4:1
  |
4 | impl T for S {
  | ^^^^^^^^^^^^^^
5 |     fn f(self) {}
6 | }
  | ^
note: the other `impl` is here
 --> three.weir:3:1
  |
3 | impl T for S { fn f(self) {} }
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

"
    );
    let more = three.replace("fn f(self) {}\n}", "fn f(self) {\n        ()\n    }\n}");
    let (_, _, err) = run("more.weir", &more, &["check"]);
    assert_eq!(
        err,
        "error[S-Coherence]: duplicate `impl` of `T` for `S`
 --> more.weir:4:1
  |
4 | impl T for S {
  | ^^^^^^^^^^^^^^
...
8 | }
  | ^
note: the other `impl` is here
 --> more.weir:3:1
  |
3 | impl T for S { fn f(self) {} }
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

"
    );
}

/// A note in a file other than the diagnostic's, here a std module, shows that file's line: the
/// renderer reads every file the program loaded. No reject case puts a note in std, so the note
/// is added to a real diagnostic.
#[test]
fn check_human_format_shows_a_note_in_another_file() {
    use weir::diagnostics::{Layout, Location, Note, Scope};
    let src = "use std::buf::{Buf};\nfn main() { let b: Buf<Int> = 1; }\n";
    let opts = weir::cli::Command::Check { explain: None }.load_options(false);
    let an = Analysis::load("main.weir", src, &weir::surface::NoFiles, opts);
    let sm = an.sources();
    let buf = (sm.files())
        .find(|&f| sm.name(f).ends_with("/buf.weir"))
        .expect("std::buf is loaded");
    let text = sm.text(buf).expect("std::buf's text");
    let (k, line) = (text.lines().enumerate())
        .find(|(_, l)| l.starts_with("pub struct Buf<"))
        .expect("`Buf`'s declaration");
    let at = |col: u32, end_col: u32| Location {
        file_id: buf,
        file: sm.name(buf).to_string(),
        line: k as u32 + 1,
        col,
        end_line: k as u32 + 1,
        end_col,
    };
    let mut ds = weir::diagnostics::collect(&an, Scope::Check);
    ds.retain(weir::diagnostics::Diagnostic::is_error);
    ds.truncate(1);
    ds[0].notes.push(Note {
        location: at(12, 15),
        message: "`Buf` is declared here".into(),
    });
    let shown = weir::diagnostics::render(&ds, Layout::Human, sm);
    let note = format!(
        "note: `Buf` is declared here\n  --> {}:{}:12\n   |\n{:>2} | {line}\n   |            ^^^\n\n",
        sm.name(buf),
        k + 1,
        k + 1
    );
    assert!(shown.ends_with(&note), "{shown}");
}

/// Carets count display columns: a tab is four, each of two wide characters two.
#[test]
fn check_human_format_aligns_carets_under_wide_characters_and_tabs() {
    let src = "fn main() -> Int {\n\tlet s = \"漢字\"; s + 1\n}\n";
    let (_, _, err) = run("wide.weir", src, &["check"]);
    assert_eq!(
        err,
        "error[W-Type]: expected `Int`, found `Str`
 --> wide.weir:2:16
  |
2 |     let s = \"漢字\"; s + 1
  |                     ^

"
    );
}

/// A span at the end of a file with no last newline puts its caret after the line's text; one on
/// the empty line a last newline ends the file with, under the line's start.
#[test]
fn check_human_format_at_end_of_file_and_on_an_empty_line() {
    let (_, _, err) = run("eof.weir", "fn main() {", &["check"]);
    assert_eq!(
        err,
        "error[S-Parse]: expected `}`, found end of input
 --> eof.weir:1:12
  |
1 | fn main() {
  |            ^

"
    );
    let (_, _, err) = run("eol.weir", "fn main() {\n", &["check"]);
    assert_eq!(
        err,
        "error[S-Parse]: expected `}`, found end of input
 --> eol.weir:2:1
  |
2 |
  | ^

"
    );
}

/// R-OverflowFact's fix adds `Panic` to the row as S-Cap's does; in a function with no row whose
/// result type a `requires` follows, the row goes after the result type, before the clause; with
/// a clause and no result type, no position is known and no fix is offered.
#[test]
fn a_row_fix_goes_before_a_requires_clause() {
    let src = "fn f(x: Int) -> Int requires 0 <= x, x <= 100 {\n    100 / (x - 20)\n}\nfn main() -> Int { f(25) }\n";
    let (code, _, err) = run("req.weir", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    let help = format!(
        "help: add `Panic` to the row of `f`\n  |\n1 | fn f(x: Int) -> Int with Panic requires 0 <= x, x <= 100 {{\n  | {}{}\n",
        " ".repeat(19),
        "+".repeat(11)
    );
    assert!(err.contains(&help), "{err}");
    let src = "fn g(x: Int) requires 0 <= x, x <= 100 {\n    let _y = 100 / (x - 20);\n}\nfn main() { g(25) }\n";
    let (code, _, err) = run("unit.weir", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with("error[R-OverflowFact]") && !err.contains("help:"),
        "{err}"
    );
}

/// `--format short` prints a line per diagnostic, note and fix, each at its position, with no
/// blank line between diagnostics: the layout scripts read.
#[test]
fn check_short_format_is_one_line_per_diagnostic() {
    let src = "struct Flusher: destruct {} drop with t: Throw { t.throw(\"io\") }\nfn main() with Throw, Panic { let _x = Flusher {}; () }\n";
    let (code, _, err) = run("short.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "short.weir:2:55: error[R-Bound]: the `Throw<Str>` capability supplied for `t` does not satisfy the drop glue of `Flusher`'s bound: it supplies `throw: raise`; `t.throw: terminal` required: R-DropRow: drop glue of `Flusher` may abort
short.weir:1:50: note: `t.throw: terminal` required here
short.weir:2:23: error[R-UnusedCap]: `main` declares `Panic` and never uses it: nothing in its code performs on it, supplies it or captures it, and its signature does not need it
short.weir:2:21: help: delete the unused `Panic`
"
    );
}

#[test]
fn unknown_command_and_usage_error_exit_2() {
    let hint = "run `weir --help` for the commands\n";
    let unknown = format!("weir: unknown command `frobnicate`\n{hint}");
    for args in [
        &["frobnicate"][..],
        &["frobnicate", "x.weir"],
        &["frobnicate", "--help"],
        &["help", "frobnicate"],
    ] {
        assert_eq!(weir_root(args), (2, String::new(), unknown.clone()));
    }
    let missing = format!("weir: missing command\n{hint}");
    assert_eq!(weir_root(&[]), (2, String::new(), missing));
    // One error line, then the usage of the command it was given to and no other's.
    let cases: [(&[&str], &str); 5] = [
        (
            &["check", "--bogus", "x.weir"],
            "`weir check` has no option `--bogus`",
        ),
        (&["run"], "missing <file>"),
        (&["run", "--max-fuel"], "`--max-fuel` needs a value"),
        (
            &["fmt", "x.weir", "--", "a"],
            "`weir fmt` takes no program arguments",
        ),
        (&["fetch", "--bogus"], "unknown option `--bogus`"),
    ];
    for (args, error) in cases {
        let want = format!("weir: {error}\n{}\n", usage_of(args[0]));
        assert_eq!(weir_root(args), (2, String::new(), want));
    }
}

#[test]
fn version_names_the_commit_of_a_build_that_has_one() {
    let version = env!("CARGO_PKG_VERSION");
    let want = match option_env!("WEIR_COMMIT") {
        Some(c) if !c.is_empty() => format!("weir {version} ({})\n", &c[..c.len().min(12)]),
        _ => format!("weir {version}\n"),
    };
    for flag in ["--version", "-V"] {
        assert_eq!(weir_root(&[flag]), (0, want.clone(), String::new()));
    }
}

/// `weir explain` prints a rule as the specification states it, from the binary alone: a core
/// rule through its `Sources:` line, a named clause with the rule it belongs to, a surface
/// rule's row, and nothing after the statement of a rule with no example; `--list` names each
/// of them once, and a name no rule has is a usage error.
#[test]
fn explain_prints_a_rule_statement() {
    // A package rule: no single file is rejected with it, so it has no example.
    let (code, out, err) = weir_root(&["explain", "R-DepCycle"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.starts_with("R-DepCycle. "), "{out}");
    assert_eq!(out.matches("\n\n").count(), 2, "{out}");
    assert!(out.ends_with("\n\nStated in docs/core.md §3.\n"), "{out}");

    let (code, out, err) = weir_root(&["explain", "R-AllocNoSuspend"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.starts_with("R-AllocNoSuspend. "), "{out}");
    let (out, _) = out.split_once(EXAMPLE).expect("an example");
    let (clauses, tail) = out.split_once("\nSources: ").expect("a `Sources:` line");
    assert!(
        clauses.contains("\n1. ") && !clauses.contains("**R-"),
        "{out}"
    );
    assert!(tail.ends_with("\n\nStated in docs/core.md §3."), "{out}");
    assert_eq!(tail.lines().count(), 3, "nothing of the next rule: {out}");

    let (code, out, _) = weir_root(&["explain", "R-Envelope-Decl"]);
    assert_eq!(code, 0, "{out}");
    let (out, _) = out.split_once(EXAMPLE).expect("an example");
    assert!(
        out.starts_with("R-Envelope-Decl. ")
            && out.ends_with("as a clause of R-Envelope: weir explain R-Envelope"),
        "{out}"
    );
    let (code, out, _) = weir_root(&["explain", "S-Cap"]);
    assert_eq!(code, 0, "{out}");
    let (out, _) = out.split_once(EXAMPLE).expect("an example");
    assert!(
        out.starts_with("S-Cap. Reported for: ")
            && out.ends_with("\n\nStated in docs/surface.md §12."),
        "{out}"
    );

    let (code, list, _) = weir_root(&["explain", "--list"]);
    assert_eq!(code, 0, "{list}");
    let mut names: Vec<&str> = (list.lines())
        .map(|l| l.split_whitespace().next().expect("a name"))
        .collect();
    for rule in [
        "R-Loan",
        "W-Move",
        "R-Envelope-Decl",
        "R-Interface",
        "S-Module",
    ] {
        assert!(names.contains(&rule), "{rule}: {list}");
    }
    let listed = names.len();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), listed, "{list}");

    let (code, out, err) = weir_root(&["explain", "R-Nope"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert!(
        err.contains("no rule `R-Nope`") && err.contains("weir explain --list"),
        "{err}"
    );
    let (code, _, err) = weir_root(&["explain"]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("missing <rule>\nusage: weir explain <rule> | --list"),
        "{err}"
    );
}

/// What follows a statement that has an example, to the first line of its program.
const EXAMPLE: &str = "\n\nExample, saved as `example.weir`:\n\n```weir\n";

/// After its statement `weir explain` prints the rule's example (a core rule's, a surface
/// rule's, a well-formedness rule's): a whole program in a ```` ```weir ```` block, then what
/// `weir check` prints for it in a ```` ```text ```` block that ends the output. The program
/// saved as `example.weir` is rejected with exactly those lines, each error the rule's.
#[test]
fn explain_shows_a_program_the_rule_rejects() {
    for rule in ["R-Loan", "S-Cap", "W-Move"] {
        let (code, out, err) = weir_root(&["explain", rule]);
        assert_eq!((code, err.as_str()), (0, ""), "{out}");
        let (statement, example) = out.split_once(EXAMPLE).expect("an example");
        let stated = statement.lines().last().expect("a last line");
        assert!(stated.starts_with("Stated in docs/"), "{out}");
        let (program, printed) = example
            .split_once("\n```\n\n`weir check example.weir` prints:\n\n```text\n")
            .expect("the program, then what the check prints");
        let diagnostics = printed.strip_suffix("\n```\n").expect("a closed block");
        assert!(!program.contains("//~"), "{program}");
        let errors: Vec<&str> = (diagnostics.lines())
            .filter(|l| l.starts_with("error["))
            .collect();
        let own = format!("error[{rule}]: ");
        assert!(
            !errors.is_empty()
                && (errors.iter()).all(|l| l.starts_with(&own))
                && diagnostics.contains("--> example.weir:"),
            "{diagnostics}"
        );
        let (code, out, err) = run("example.weir", &format!("{program}\n"), &["check"]);
        assert_eq!(
            (code, out.as_str(), err),
            (1, "", format!("{diagnostics}\n\n")),
            "{rule}"
        );
    }
}

#[test]
fn check_names_lib_for_a_library_without_main() {
    let lib = "pub fn two() -> Int {\n    2\n}\n";
    let hint = "error[W-Name]: no `main` function (a library module: weir check --lib)";
    let (code, _, err) = run("lib.weir", lib, &["check", "--format", "short"]);
    assert_eq!((code, err), (1, format!("lib.weir:1:1: {hint}\n")));
    let (code, out) = weir("lib.weir", lib, &["check", "--format", "json"]);
    assert_eq!(code, 1);
    assert!(
        out.contains("no `main` function (a library module: weir check --lib)"),
        "{out}"
    );
    let (code, out) = weir("lib.weir", lib, &["check", "--format", "short", "--lib"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"));
    // A file with no `pub` item is a program missing its `main`.
    let (code, _, err) = run(
        "prog.weir",
        "fn two() -> Int {\n    2\n}\n",
        &["check", "--format", "short"],
    );
    let plain = "prog.weir:1:1: error[W-Name]: no `main` function\n";
    assert_eq!((code, err.as_str()), (1, plain));
}

// ---- launch: check and diagnostics (appended block) ----

/// A dependency whose committed `.iface` is stale is refused by `weir check` exactly as by
/// `weir run`, `weir test` and `weir build`: every command loads the dependency's bodies, so
/// the call is elaborated against its signature as written (S-Cap), and once the caller
/// supplies the capability the packages' check reports the stale entry (R-Interface) and the
/// effect outside the `dep` line's ceiling (R-Ceiling). A check reading the committed entry as
/// a header instead answered `ok` for a program no other command would run.
#[test]
fn check_reports_a_stale_dependency_interface_as_run_does() {
    let dir = Scratch::new("pkg-stale");
    let area = |row: &str, body: &str| {
        format!("struct P {{ v: Int }}\n\npub fn square(x: Int) -> Int with {row} {{\n{body}}}\n")
    };
    let main = |row: &str| {
        format!("use geo::area::{{square}};\nfn main() -> Int with {row} {{ square(4) }}\n")
    };
    write_tree(
        dir.path(),
        &[
            ("geometry/weir.pkg", "package geometry\n"),
            ("geometry/area.weir", &area("Panic", "    x * x\n")),
            (
                "shop/weir.pkg",
                "package shop\ndep geo path ../geometry with { Panic }\n",
            ),
            ("shop/main.weir", &main("Panic")),
        ],
    );
    let (geometry, shop) = (dir.join("geometry"), dir.join("shop"));
    let (code, _, err) = weir_in(
        &geometry,
        &["interface", "--format", "short", "--bless", "area.weir"],
    );
    assert_eq!(code, 0, "{err}");
    let (code, out, err) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
    assert_eq!((code, out.as_str()), (0, "ok\n"), "{err}");
    // The dependency gains `Alloc`; its `.iface` is not blessed again.
    let boxed = "    let b = new P { v: x };\n    b.v * b.v\n";
    std::fs::write(geometry.join("area.weir"), area("Panic, Alloc", boxed)).expect("write");
    let out_path = dir.join("a.out");
    let out_path = out_path.to_string_lossy();
    let same_everywhere = |wants: &[&str]| {
        let (code, _, checked) = weir_in(&shop, &["check", "--format", "short", "main.weir"]);
        assert_eq!(code, 1, "{checked}");
        assert_eq!(checked.matches("error[").count(), wants.len(), "{checked}");
        for want in wants {
            assert!(checked.contains(want), "{want}\nin\n{checked}");
        }
        for args in [
            &["run", "--format", "short", "main.weir"][..],
            &["test", "--format", "short", "main.weir"],
            &["build", "--format", "short", "-o", &out_path, "main.weir"],
        ] {
            let (code, _, err) = weir_in(&shop, args);
            assert_eq!((code, err.as_str()), (1, checked.as_str()), "{args:?}");
        }
        let (code, json, _) = weir_in(&shop, &["check", "--format", "json", "main.weir"]);
        assert_eq!(code, 1, "{json}");
        assert_eq!(json.matches("\"severity\"").count(), wants.len(), "{json}");
    };
    same_everywhere(&[
        "main.weir:2:31: error[S-Cap]: no `Alloc` capability in scope, which `square` needs",
    ]);
    std::fs::write(shop.join("main.weir"), main("Panic, Alloc")).expect("write");
    let stale = [
        "../geometry/area.weir:3:1: error[R-Interface]: `geometry::area::square`'s signature \
         differs from its entry in `../geometry/area.iface`",
        "../geometry/area.weir:3:1: error[R-Ceiling]: `geometry::area::square` takes `Alloc`, \
         outside the ceiling `with { Panic }` that `weir.pkg` gives dependency `geo`",
    ];
    same_everywhere(&stale);
    std::fs::remove_file(geometry.join("area.iface")).expect("remove iface");
    same_everywhere(&[
        "../geometry/area.weir:1:1: error[R-Interface]: `../geometry/area.iface` is missing",
        stale[1],
    ]);
}

/// An item named like a built-in shadows the built-in's call form in its own module and in a
/// module importing it, and nowhere else: the root's `coin` is its function, `m::q`'s bare
/// `coin()` is still the choice point (two paths), and the imported `push` is `m::q`'s. Messages
/// and `weir interface` name the root's items as written, not by their Core W names.
#[test]
fn item_named_like_a_builtin_shadows_it_in_its_module_only() {
    let dir = Scratch::new("builtin-shadow");
    write_tree(
        dir.path(),
        &[
            (
                "m/q.weir",
                "pub fn push(a: Int) -> Int { a +% 1000 }\n\
                 pub fn flip() -> Int {\n    if coin() { 50 } else { 0 }\n}\n",
            ),
            (
                "main.weir",
                "use m::q::{push, flip};\n\
                 fn arena() -> Int { 7 }\n\
                 fn coin() -> Bool { true }\n\
                 fn main() -> Int with Panic {\n    \
                 let add = 3;\n    \
                 let k = if coin() { 1 } else { 0 };\n    \
                 push(add) + arena() + k + flip()\n}\n",
            ),
            (
                "bad.weir",
                "fn add(a: Int, b: Int) -> Int with Alloc { a +% b }\n\
                 fn main() -> Int { add(1, 2) }\n",
            ),
        ],
    );
    let (code, out, err) = weir_in(dir.path(), &["explore", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("paths: 2 (all)"), "{out}");
    assert!(out.contains("value 1011: 1 paths"), "{out}");
    assert!(out.contains("value 1061: 1 paths"), "{out}");
    let (code, out, err) = weir_in(dir.path(), &["interface", "main.weir"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("fn arena() -> Int\n"), "{out}");
    assert!(out.contains("fn coin() -> Bool\n"), "{out}");
    let (code, _, err) = weir_in(dir.path(), &["check", "bad.weir"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("error[S-Cap]: no `Alloc` capability in scope, which `add` needs"),
        "{err}"
    );
    assert!(!err.contains("__"), "{err}");
}

/// The launch's diagnostics, each as `weir check` prints it: no `main` at line 1 of the user's
/// file (never in std), a cast named with the conversions to write, a reserved identifier
/// quoted as written, a prelude name's one error, the field that is not bitcopy, and the
/// article a kind takes.
#[test]
fn launch_diagnostics_say_where_and_what() {
    let cases = [
        ("", "t.weir:1:1: error[W-Name]: no `main` function\n"),
        (
            "// only a comment\n",
            "t.weir:1:1: error[W-Name]: no `main` function\n",
        ),
        (
            "// a comment\n\nfn helper() -> Int { 1 }\n",
            "t.weir:3:1: error[W-Name]: no `main` function\n",
        ),
        (
            "fn main() -> Int {\n    let x = 3u8;\n    x as Int\n}\n",
            "t.weir:3:7: error[S-Parse]: Weir has no `as`: use `T::from(x)`, `T::try_from(x)`, \
             `x.wrap::<T>()` or `x.sat::<T>()`\n",
        ),
        (
            "fn main() -> Int {\n    let __b0 = 1;\n    2\n}\n",
            "t.weir:2:9: error[S-Name]: identifier `__b0` may not contain `__` (reserved for \
             generated names)\n",
        ),
        (
            "struct Option { v: Int }\nfn main() -> Int { 1 }\n",
            "t.weir:1:8: error[S-Name]: `Option` is declared by the prelude; it cannot name a \
             struct\n",
        ),
        (
            "limit Panic = names only {Sys};\nfn main() -> Int { 1 }\n",
            "t.weir:1:7: error[S-Name]: `Panic` is declared by the prelude; it cannot name a \
             limit\n",
        ),
        (
            "struct S: copy { a: Int, b: Box<Int> }\nfn main() -> Int { 1 }\n",
            "t.weir:1:1: error[R-Kinds]: bitcopy `S` requires every field to be bitcopy, and \
             its field `b: Box<Int> in home` is not\n",
        ),
        (
            "effect u8 { fn f(); }\nfn main() -> Int { 1 }\n",
            "t.weir:1:8: error[S-Parse]: `u8` is a built-in type name; it cannot name an effect\n",
        ),
    ];
    for (src, want) in cases {
        let (code, _, err) = run("t.weir", src, &["check", "--format", "short"]);
        assert_eq!((code, err.as_str()), (1, want), "{src}");
    }
    let (code, _, err) = run("t.w", "", &["check", "--format", "short"]);
    assert_eq!(
        (code, err.as_str()),
        (1, "t.w:1:1: error[W-Name]: no `main` function\n")
    );
}

/// S-Cap prints its fix as a `help:` line where the row atom goes and quotes no doc comment of
/// the callee; in `main`, an effect the root does not supply gets no row atom (it would be
/// W-Root) but the handlers in scope to install.
#[test]
fn s_cap_prints_its_fix_and_names_handlers_for_main() {
    let src = "use std::test::{assert_eq};\n\
               struct P { v: Int }\n\
               fn helper() -> Int with Alloc { let b = new P { v: 3 }; b.v }\n\
               fn f() -> Int { helper() }\n\
               fn main() -> Int { assert_eq(1, 1); f() }\n";
    let (code, _, err) = run("t.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "t.weir:4:17: error[S-Cap]: no `Alloc` capability in scope, which `helper` needs\n\
         t.weir:4:15: help: add `Alloc` to the row of `f`\n\
         t.weir:5:20: error[S-Cap]: no `Panic` capability in scope, which `assert_eq` needs\n\
         t.weir:5:18: help: add `Panic` to the row of `main`\n\
         t.weir:5:20: error[S-Cap]: no `Free` capability in scope, which `assert_eq` needs\n\
         t.weir:5:18: help: add `Free` to the row of `main`\n"
    );
    let src = "effect Config { fn get() -> Int; }\n\
               handler Fixed for Config { fn get() { 7 } }\n\
               handler Other(n: Int) for Config { fn get() { self.n } }\n\
               fn read() -> Int with Config { get() }\n\
               fn main() -> Int { read() +% get() }\n";
    let (code, out, err) = run("t.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert_eq!(
        err,
        "t.weir:5:20: error[S-Cap]: no `Config` capability in scope, which `read` needs; 1 \
         other use in `main` needs `Config` too; the root supplies `main` no `Config`; install \
         a handler: `with <H> { … }` (in scope: `Fixed`, `Other`)\n\
         t.weir:5:30: note: `get` needs `Config` here too\n"
    );
    let (_, json, _) = run("t.weir", src, &["check", "--format", "json"]);
    assert!(json.contains("\"fixes\":[]"), "{json}");
    assert!(!json.contains("to the row of"), "{json}");
}

/// S-Cap's row fix spells the effect's type arguments as the file writes them: `?` on a
/// `Result<Int, Bad>` asks for `Throw<Bad>` (`surface_ty`).
#[test]
fn s_cap_row_fix_spells_the_effects_type_arguments() {
    let src = "enum Bad: copy {\n    Oops,\n}\n\
               fn f(r: Result<Int, Bad>) -> Int {\n    r?\n}\n\
               fn main() -> Int {\n    0\n}\n";
    let (code, _, err) = run("t.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "t.weir:5:5: error[S-Cap]: no `Throw<Bad>` capability in scope\n\
         t.weir:4:34: help: add `Throw<Bad>` to the row of `f`\n"
    );
}

/// A use of a moved value is one W-Move, with the move's site as a note; the R-Escape the check
/// also reports for what reads through the value at that use is not shown, in text or JSON.
#[test]
fn use_after_move_is_one_error_naming_the_move() {
    let src = "use std::string::{String};\n\
               fn consume(_s: String) -> Int with Free { 1 }\n\
               fn peek(_s: &String) -> Int { 2 }\n\
               fn main() -> Int with Alloc, Panic {\n    \
               let s = String::new();\n    \
               let a = consume(s);\n    \
               s.push_str(\"x\");\n    \
               let n = peek(&s);\n    \
               a + n\n}\n";
    let (code, _, err) = run("t.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "t.weir:7:5: error[W-Move]: use of moved value `s`\n\
         t.weir:6:21: note: `s` was moved here\n\
         t.weir:8:19: error[W-Move]: use of moved value `s`\n\
         t.weir:6:21: note: `s` was moved here\n"
    );
    let (code, json, _) = run("t.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{json}");
    assert!(!json.contains("R-Escape"), "{json}");
    assert_eq!(json.matches("was moved here").count(), 2, "{json}");
}

/// `/=` and `%=` assign as `+=` does, and `weir fmt` keeps them.
#[test]
fn div_and_rem_assign() {
    let src =
        "fn main() -> Int with Panic {\n    let v = 17;\n    v /= 2;\n    v %= 5;\n    v\n}\n";
    let (code, out, err) = run("t.weir", src, &["run"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 3\ntrace: \n"),
        "{err}"
    );
    let (code, out, err) = run("t.weir", src, &["fmt"]);
    assert_eq!((code, out.as_str()), (0, src), "{err}");
}

/// A module of `#[test]`s has no `main`: `weir run` and `weir check` refuse it and name the
/// command that runs it.
#[test]
fn a_test_module_without_main_is_pointed_at_weir_test() {
    let src = "#[test]\nfn adds() with Panic {\n    if 1 + 1 != 2 { Panic.panic(\"no\") }\n}\n";
    let want = "t.weir:1:1: error[W-Name]: no `main` function \
                (this file has `#[test]` functions: weir test)\n";
    for cmd in ["run", "check"] {
        let (code, _, err) = run("t.weir", src, &[cmd, "--format", "short"]);
        assert_eq!((code, err.as_str()), (1, want), "{cmd}");
    }
    let (code, out, _) = run("t.weir", src, &["test", "--format", "short"]);
    assert_eq!((code, out.contains("1 passed")), (0, true), "{out}");
}

/// Variants live in their enum's namespace (surface.md §11 "Variant names", decision 8800).
/// An enum imported by its type name brings its variants, below the module's own (step 5): a
/// bare `Ident` of the imported `Tok` resolves, and the module's own `Guard` beside an imported
/// enum with a `Guard` is its own, with no diagnostic. Two modules each declare an `enum E`.
/// A bare name two imported enums share, `use m::{V}` and `m::V` of a name two enums of `m`
/// share are each one `S-Name` naming every `E::V`; a variant shares its name with a type
/// another module exports (spikes/flagship/gaps/10-variant-type-clash).
#[test]
fn variant_names_through_imports() {
    let dir = Scratch::new("variant-names");
    let main = "use token::{Tok};\nuse other::{Guarded};\nuse a;\nuse b;\n\n\
                enum Local { Guard, Open }\n\n\
                fn kind(t: Tok) -> Int {\n    match t {\n        Ident(n) => n,\n        ByteStr => 2,\n        Tok::Eof => 3,\n    }\n}\n\n\
                fn g(l: Local) -> Int {\n    match l {\n        Guard => 1,\n        Open => 2,\n    }\n}\n\n\
                fn h(x: Guarded) -> Int {\n    match x {\n        Loose => 1,\n        _ => 0,\n    }\n}\n\n\
                fn two() -> Int {\n    let x = match b::E::B {\n        b::E::A => 1,\n        _ => 2,\n    };\n    x +% match a::E::A {\n        a::E::A => 10,\n    }\n}\n\n\
                fn main() -> Int with Panic {\n    kind(Ident(4)) * 1000 + g(Guard) * 100 + h(Loose) * 10 + two()\n}\n";
    let clash = "use other::{Command};\n\npub enum Parsed {\n    Command(Int),\n}\n\n\
                 pub fn set(x: Int) -> Command {\n    Command::Set(x)\n}\n\n\
                 pub fn parsed(x: Int) -> Parsed {\n    Parsed::Command(x)\n}\n";
    let ambiguous = "use token::{Tok};\nuse other::{Guarded};\nuse b::{B};\nuse b;\n\n\
                     fn main() -> Int {\n    let t = Eof;\n    let x = b::B;\n    0\n}\n";
    write_tree(
        dir.path(),
        &[
            ("token.weir", "pub enum Tok { Ident(Int), ByteStr, Eof }\n"),
            (
                "other.weir",
                "pub enum Guarded { Guard, Loose, Eof }\n\npub enum Command { Set(Int) }\n",
            ),
            ("a.weir", "pub enum E { A }\n"),
            ("b.weir", "pub enum E { A, B }\n\npub enum F { B }\n"),
            ("main.weir", main),
            ("clash.weir", clash),
            ("ambiguous.weir", ambiguous),
        ],
    );
    let (code, out, err) = weir_in(dir.path(), &["run", "--format", "short", "main.weir"]);
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (0, "outcome: value 4122\ntrace: \n", "")
    );
    let (code, _, err) = weir_in(
        dir.path(),
        &["check", "--format", "short", "--lib", "clash.weir"],
    );
    assert_eq!((code, err.as_str()), (0, ""));
    let (code, _, err) = weir_in(
        dir.path(),
        &["check", "--format", "short", "ambiguous.weir"],
    );
    let want = "ambiguous.weir:3:9: error[S-Name]: `B` names a variant of `b::E` and of `b::F`: write `b::E::B` or `b::F::B`\n\
                ambiguous.weir:7:13: error[S-Name]: `Eof` names a variant of `Guarded` and of `Tok`: write `Guarded::Eof` or `Tok::Eof`\n\
                ambiguous.weir:8:16: error[S-Name]: `B` names a variant of `b::E` and of `b::F`: write `b::E::B` or `b::F::B`\n";
    assert_eq!((code, err.as_str()), (1, want));
}

/// Messages write a variant as the surface does (surface.md §11 "Variant names", decision
/// 8800): a missing variant whose name two enums share as `Ty::Unit` (`Env::variant_shown`,
/// `variant_is_shared`), and a bare prelude or built-in name where an enum with its own variant
/// of that name is expected as what it is, the call form included: the prelude's variant
/// `Result::Err`, the prelude's item `Option`, the built-in type `Unit` (`Env::shadowed_variant`).
#[test]
fn variant_messages_spell_the_surface() {
    let src = "enum Ty { Unit, Named(Int) }\nenum Expr { Unit, Lit(Int) }\n\
               enum Reply { Ok, Err(Int), Option }\n\n\
               fn f(t: Ty) -> Int {\n    match t {\n        Named(n) => n,\n    }\n}\n\n\
               fn main() -> Int {\n    let e: Reply = Err(3);\n    let o: Reply = Option;\n    \
               let u: Ty = Unit;\n    f(Ty::Unit)\n}\n";
    let (code, _, err) = run("shown.weir", src, &["check", "--format", "short"]);
    let want = "shown.weir:6:5: error[S-Match]: patterns not exhaustive: `Ty::Unit` is not covered\n\
                shown.weir:12:20: error[S-Type]: `Err` here is the prelude's `Result::Err`, but a `Reply` is expected, whose own variant `Err` is written `Reply::Err`\n\
                shown.weir:12:20: help: write `Reply::Err`\n\
                shown.weir:13:20: error[S-Type]: `Option` here is the prelude's `Option`, but a `Reply` is expected, whose own variant `Option` is written `Reply::Option`\n\
                shown.weir:13:20: help: write `Reply::Option`\n\
                shown.weir:14:17: error[S-Type]: `Unit` here is the built-in type `Unit`, but a `Ty` is expected, whose own variant `Unit` is written `Ty::Unit`\n\
                shown.weir:14:17: help: write `Ty::Unit`\n";
    assert_eq!((code, err.as_str()), (1, want));
}

/// A variant beside its enum's inherent method of its name (decision 3879), with the other enum
/// that has a variant of that name in another module, imported by its type name (decision
/// 8800): `Shape::Sq(2)` is the variant, not the method, as for an unshared variant; a bare
/// `Sq(3)` is this module's (step 4 over step 5) and `Other::Sq` the import's, so the method,
/// which nothing calls, is warned of (`S-UnusedItem`).
#[test]
fn shared_variant_beside_a_method_of_its_name_across_modules() {
    let dir = Scratch::new("variant-method-modules");
    let main = "use o::{Other};\n\n\
                enum Shape { Sq(Int), Ci(Int) }\n\n\
                impl Shape {\n    fn Sq(x: Int) -> Shape {\n        Shape::Ci(x)\n    }\n}\n\n\
                fn area(s: Shape) -> Int {\n    match s {\n        Shape::Ci(n) => n,\n        Sq(n) => n *% 10,\n    }\n}\n\n\
                fn other(x: Other) -> Int {\n    match x {\n        Other::Sq => 1,\n        Other::Pt => 0,\n    }\n}\n\n\
                fn main() -> Int {\n    area(Shape::Sq(2)) +% area(Sq(3)) +% other(Other::Sq)\n}\n";
    write_tree(
        dir.path(),
        &[
            ("o.weir", "pub enum Other { Sq, Pt }\n"),
            ("main.weir", main),
        ],
    );
    let (code, out, err) = weir_in(dir.path(), &["run", "main.weir"]);
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (
            0,
            "outcome: value 51\ntrace: \n",
            "warning[S-UnusedItem]: method `Sq` is never used\n --> main.weir:6:8\n  |\n6 |     fn Sq(x: Int) -> Shape {\n  |        ^^\n  = no `pub` item, `main`, test, `const _` or `canon` declaration reaches it\n\n"
        )
    );
}

/// `weir doc` shows no inline hint, which is no part of an interface (surface.md §15), and keeps
/// a doc comment written on either side of an attribute: `weir fmt` moves one written after it
/// before it, and one a plain comment holds after it is still the item's.
#[test]
fn doc_shows_no_hint_and_keeps_a_doc_after_an_attribute() {
    let src = "//! Hints.\n\n#[inline(always)]\n/// Doubles.\npub fn double(x: Int) -> Int {\n    x *% 2\n}\n\n\
               #[inline(never)]\n// Kept out of line.\n/// Halves.\npub fn half(x: Int) -> Int {\n    x / 2\n}\n\n\
               /// Itself.\n#[inline]\npub fn same(x: Int) -> Int {\n    x\n}\n\n\
               /// Levels.\npub trait Tr {\n    fn g(&self) -> Int;\n    #[inline(never)]\n    fn p(&self) -> Int {\n        self.g()\n    }\n}\n";
    let (code, out, err) = run("lib.weir", src, &["doc"]);
    assert_eq!(code, 0, "{err}");
    assert!(!out.contains("inline"), "{out}");
    for want in [
        "pub fn double(x: Int) -> Int\n",
        "Doubles.",
        "pub fn half(x: Int) -> Int\n",
        "Halves.",
        "pub fn same(x: Int) -> Int\n",
        "Itself.",
        "pub trait Tr {\n    fn g(&self) -> Int;\n    fn p(&self) -> Int {\n",
    ] {
        assert!(out.contains(want), "{want} in {out}");
    }
}

/// `weir doc` lists the variants two enums share a name of under each enum, each with its own
/// anchor and doc comment (decision 8800).
#[test]
fn doc_shows_variants_two_enums_share_a_name_of() {
    let src = "//! Types.\n\n/// A type.\npub enum Ty {\n    /// The unit type.\n    Unit,\n    Named(Int),\n}\n\n\
               /// An expression.\npub enum Expr {\n    /// The unit value.\n    Unit,\n    Lit(Int),\n}\n";
    let (code, out, err) = run("lib.weir", src, &["doc"]);
    assert_eq!(code, 0, "{err}");
    for want in [
        "- <a id=\"variant.Ty.Unit\"></a>`Unit`: The unit type.\n",
        "- <a id=\"variant.Expr.Unit\"></a>`Unit`: The unit value.\n",
    ] {
        assert!(out.contains(want), "{want} in {out}");
    }
}

/// `weir doc` lists a variant whose fields have names on one line, however long its declaration
/// runs, and under it each field that has a doc comment.
#[test]
fn doc_lists_a_variants_documented_fields_under_it() {
    let src = "//! Shapes.\n\n/// A shape.\npub enum Shape {\n    /// A box.\n    Rect {\n        /// Across.\n        w: Int,\n        h: Int = 2,\n    },\n    P(Int),\n}\n";
    let (code, out, err) = run("lib.weir", src, &["doc"]);
    assert_eq!(code, 0, "{err}");
    let want = "- <a id=\"variant.Shape.Rect\"></a>`Rect { w: Int, h: Int = 2 }`: A box.\n  - <a id=\"field.Shape.Rect.w\"></a>`w: Int`: Across.\n- <a id=\"variant.Shape.P\"></a>`P(Int)`\n";
    assert!(out.contains(want), "{want} in {out}");
}

/// An item imported by an alias is unbound by its own name, and the message says what the file
/// imports it as; a second binding of one name notes where the first is (reference.md §8.1).
#[test]
fn use_alias_messages_name_the_alias_and_the_other_binding() {
    let unbound = "use std::buf::{Buf as B};\n\nfn main() -> usize with Alloc {\n    let v: Buf<u8> = B::new();\n    v.len()\n}\n";
    let twice = "use std::cmp::{max, min as max};\n\nfn main() -> Int {\n    max(1, 2)\n}\n";
    for (src, want) in [
        (
            unbound,
            "alias.weir:4:12: error[S-Name]: unknown type `Buf`; this file imports it as `B`: write `B`\n",
        ),
        (
            twice,
            "alias.weir:1:28: error[S-Name]: `max` is already in scope\nalias.weir:1:16: note: `max` is imported here\n",
        ),
    ] {
        let (code, out, err) = run("alias.weir", src, &["check", "--format", "short"]);
        assert_ne!(code, 0, "{out}{err}");
        let all = format!("{out}{err}");
        assert!(all.contains(want), "{want}\nin\n{all}");
    }
}

/// Decision 11797: `weir run`'s default path ends a burst of timers at the first that readies
/// the thread that blocked, as the native simulator's serialised runs do (tests/native.rs
/// `sim_sleeps_wait_their_turn`): before, it fired every later timer first (review p15: B read
/// 60, not 50).
#[test]
fn timers_stop_at_the_thread_they_ready() {
    for (name, src, want) in [
        (
            "readied.w",
            include_str!("native/sleeper_readied_stops.w"),
            "outcome: value 100050\n",
        ),
        (
            "sixteen.w",
            include_str!("native/sleepers_sixteen.w"),
            "outcome: value 1251032\n",
        ),
        (
            "forty.w",
            include_str!("native/sleepers_forty.w"),
            "outcome: value 8782080\n",
        ),
        (
            "first.w",
            include_str!("native/timers_before_sleeper.w"),
            "outcome: value 0\ntrace: C, B, A\n",
        ),
    ] {
        let (code, out) = weir(name, src, &["run"]);
        assert_eq!(code, 0, "{name}: {out}");
        assert!(out.starts_with(want), "{name}: {out}");
    }
}

/// A limit written where none is taken is `S-Name` with the site's sentence (round r12553's
/// owner rulings), at the limit's name in a row or at `within`: each refusing site's case
/// reports it on each of its lines.
#[test]
fn a_limit_where_none_is_taken_names_the_site() {
    for (name, src, sentence, lines) in [
        (
            "dyn.weir",
            include_str!("surface/reject/S-name-limit-dyn.weir"),
            "a boxed closure's type takes no limit: its row is all a call of it may do (R-Dyn); \
             limit the code that calls it, `within calm { … }`",
            &[4][..],
        ),
        (
            "closure.weir",
            include_str!("surface/reject/S-name-limit-closure.weir"),
            "a closure literal takes no limit: write its body `within calm { … }`, or limit the \
             `fn` type it is passed as, `fn(…) within calm`",
            &[5],
        ),
        (
            "handler.weir",
            include_str!("surface/reject/S-name-limit-handler.weir"),
            "a handler takes no limit: its clauses",
            &[5, 8],
        ),
        (
            "impl.weir",
            include_str!("surface/reject/S-name-limit-trait-impl.weir"),
            "a handler takes no limit: its clauses",
            &[8, 9],
        ),
        (
            "drop.weir",
            include_str!("surface/reject/S-name-limit-drop.weir"),
            "drop glue takes no limit: it",
            &[5, 6],
        ),
        (
            "trait.weir",
            include_str!("surface/reject/S-name-limit-trait-method.weir"),
            "a trait method takes no limit: limit the functions that call it",
            &[6, 7],
        ),
        (
            "extern.weir",
            include_str!("surface/reject/S-name-limit-extern.weir"),
            "an extern's row names effects and takes no limit: limit its callers",
            &[4],
        ),
        (
            "within.weir",
            "limit calm = ground { halt };\n\
             extern \"C\" fn poke(a: Int) -> Int within calm { a }\n\
             fn main() -> Int { 0 }\n",
            "an extern's row names effects and takes no limit: limit its callers",
            &[2],
        ),
    ] {
        let (code, _, err) = run(name, src, &["check", "--format", "short"]);
        assert_eq!(code, 1, "{name}: {err}");
        for line in lines {
            let head = format!("{name}:{line}:");
            assert!(
                err.lines().any(|l| l.starts_with(&head)
                    && l.contains("error[S-Name]")
                    && l.contains(sentence)),
                "{name}:{line}: {err}"
            );
        }
    }
}

/// A function's limit left in its row is `S-Name` with the fix that moves it before the row,
/// `within`, parenthesising a result type ending in a `fn` type (which would take it): the
/// fix's text is the new form, not a second error.
#[test]
fn a_limit_in_a_functions_row_is_moved_before_it() {
    let src = "effect Tick { fn tick() -> Int; }\n\
               limit a = names only {Tick};\n\
               fn one() -> Int with a, Tick { tick() }\n\
               fn six() -> fn() -> Int with Tick with a { || 1 }\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("row.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        out.contains("`a` is a limit: write `within a` before `with`"),
        "{out}"
    );
    // `one`: the atom and its comma out, `within a ` before `with`.
    for edit in [
        r#""line":3,"col":22,"end_line":3,"end_col":25},"new_text":""}"#,
        r#""line":3,"col":17,"end_line":3,"end_col":17},"new_text":"within a "}"#,
        // `six`: the emptied row is the `within`, after the result type in parentheses.
        r#""line":4,"col":35,"end_line":4,"end_col":39},"new_text":"within a"}"#,
        r#""line":4,"col":13,"end_line":4,"end_col":13},"new_text":"("}"#,
        r#""line":4,"col":34,"end_line":4,"end_col":34},"new_text":")"}"#,
    ] {
        assert!(out.contains(edit), "{edit}: {out}");
    }
}

/// A closure literal's result type ending in a `fn` type takes no `within`: one after it is the
/// body's `within` block, and when a row follows it the parse error names the parenthesised
/// form that limits the returned type.
#[test]
fn a_closures_fn_result_takes_its_limit_in_parentheses() {
    let src = "fn run(_f: fn(Int) -> fn() -> Int) -> Int { 0 }\n\
               fn main() -> Int { run(|_x| -> fn() -> Int within realtime with Alloc { || 1 }) }\n";
    let (code, _, err) = run("ret.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("error[S-Parse]"), "{err}");
    assert!(
        err.contains("write it in parentheses, `-> (fn(…) -> T within B with E)`"),
        "{err}"
    );
}

/// A `fn` type's own `portable` is written before its row; after the row's last atom it is
/// that atom's attribute, as it always was: the two elaborate apart.
#[test]
fn a_fn_types_portable_comes_before_its_row() {
    let src = "effect Tick { fn tick() -> Int; }\n\
               fn a(_f: fn() -> Int with Tick portable) -> Int { 0 }\n\
               fn b(_f: fn() -> Int portable with Tick) -> Int { 0 }\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("port.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.contains("fn a(_f: fn[Tick: Tick portable]() -> Int) -> Int"),
        "{out}"
    );
    assert!(
        out.contains("fn b(_f: fn[Tick: Tick]() -> Int portable) -> Int"),
        "{out}"
    );
}

/// The surface's old forms are `S-Parse` with fixes that write the new ones: `bound` becomes
/// `limit`, a `fn` type's `env B portable` after its row moves before it, and a `within` left
/// over after a result type ending in a `fn` type parenthesises that type; and limits taken out
/// of the middle and the end of a row leave the atom between them.
#[test]
fn old_limit_forms_carry_the_fixes_that_write_the_new_ones() {
    let src = "bound q = ground {halt};\n\
               fn run(_f: fn() -> Int with Panic env q portable) -> Int { 0 }\n\
               fn mk() -> fn() -> Int within q within realtime { || 1 }\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("old.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    assert!(out.contains("`bound` is its old keyword"), "{out}");
    for edit in [
        r#""line":1,"col":1,"end_line":1,"end_col":6},"new_text":"limit"}"#,
        r#""line":2,"col":24,"end_line":2,"end_col":24},"new_text":"within q portable "}"#,
        r#""line":2,"col":34,"end_line":2,"end_col":49},"new_text":""}"#,
        r#""line":3,"col":12,"end_line":3,"end_col":12},"new_text":"("}"#,
        r#""line":3,"col":32,"end_line":3,"end_col":32},"new_text":")"}"#,
    ] {
        assert!(out.contains(edit), "{edit}: {out}");
    }
    let src = "effect Tick { fn tick() -> Int; }\n\
               limit a = names only {Tick};\n\
               limit b = ground {halt, diverge};\n\
               fn three() -> Int with a, Tick, b { tick() }\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("row.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    for edit in [
        r#""line":4,"col":24,"end_line":4,"end_col":27},"new_text":""}"#,
        r#""line":4,"col":31,"end_line":4,"end_col":34},"new_text":""}"#,
        r#""line":4,"col":19,"end_line":4,"end_col":19},"new_text":"within a + b "}"#,
    ] {
        assert!(out.contains(edit), "{edit}: {out}");
    }
}

/// The `env` fix moves what follows `env` as written and leaves what precedes it: a comment
/// before `env` stays (the deletion starts at `env`), a line break before it stays and the fix
/// stays machine-applicable, a comment after `env` moves with `B`, and a line break after it
/// makes the fix a suggestion. Before an enclosing row it parenthesises the type, and the
/// limit fix parenthesises a closure literal's `fn` return type, borrowed or not, whose slot is
/// closed.
#[test]
fn limit_fixes_keep_comments_lines_and_enclosing_rows() {
    let src = "effect Tick { fn tick() -> Int; }\n\
               fn a(_f: fn() -> Int with Tick /* c */ env ground {halt}) -> Int { 0 }\n\
               fn b(_f: fn() -> Int with Tick\n    env ground {halt}) -> Int { 0 }\n\
               fn c(_f: fn() -> Int with Tick env /* c */ ground {halt}) -> Int { 0 }\n\
               fn d(_f: fn() -> Int with Tick env // c\n    ground {halt}) -> Int { 0 }\n\
               fn e(_f: fn() -> fn() -> Int env ground {halt} with Tick) -> Int { 0 }\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("envfx.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    // The fix whose first edit is on `line`: its class, title and edits.
    let fix = |line: u32| {
        let at = format!(r#""edits":[{{"location":{{"file":"envfx.weir","line":{line},"#);
        let i = out.find(&at).unwrap_or_else(|| panic!("{line}: {out}"));
        let start = out[..i].rfind(r#"{"class":"#).expect("a fix");
        let end = out[i..].find("]}").map_or(out.len(), |e| i + e);
        out[start..end].to_string()
    };
    for (line, class, edit) in [
        (
            2,
            "machine-applicable",
            r#""line":2,"col":40,"end_line":2,"end_col":57},"new_text":"""#,
        ),
        (
            3,
            "machine-applicable",
            r#""line":4,"col":5,"end_line":4,"end_col":22},"new_text":"""#,
        ),
        (
            5,
            "machine-applicable",
            r#""new_text":"within /* c */ ground {halt} ""#,
        ),
        (
            6,
            "suggestion",
            r#""new_text":"within // c\n    ground {halt} ""#,
        ),
        (
            8,
            "machine-applicable",
            r#""line":8,"col":18,"end_line":8,"end_col":18},"new_text":"(""#,
        ),
    ] {
        let f = fix(line);
        assert!(f.contains(&format!(r#""class":"{class}""#)), "{line}: {f}");
        assert!(f.contains(edit), "{line}: {edit}: {f}");
    }
    let src = "limit nodiv = ground { halt };\n\
               fn run(_f: fn(Int) -> fn() -> Int) -> Int { 0 }\n\
               fn main() -> Int { run(|_x| -> fn() -> Int with nodiv { || -> Int { 1 } }) }\n\
               fn r2() -> Int { let _g = |_x: Int| -> &fn() -> Int with nodiv { loop { } }; 0 }\n";
    let (code, out, err) = run("clfx.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    for edit in [
        r#""line":3,"col":32,"end_line":3,"end_col":32},"new_text":"("}"#,
        r#""line":4,"col":41,"end_line":4,"end_col":41},"new_text":"("}"#,
    ] {
        assert!(out.contains(edit), "{edit}: {out}");
    }
}

/// The parenthesised form is named only after a closure's result ending in a `fn` type, and an
/// extern naming an unknown effect is told so, not that it takes no limit.
#[test]
fn limit_messages_stay_with_their_cases() {
    let src = "fn run(_f: fn(Int) -> Int) -> Int { 0 }\n\
               fn main() -> Int { run(|x| -> Int within realtime with Alloc { x }) }\n";
    let (code, _, err) = run("int.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("int.weir:2:51: error[S-Parse]: expected `{`, found `with`\n"),
        "{err}"
    );
    let src = "extern \"C\" fn poke(a: Int) -> Int with {Nope} { a }\nfn main() -> Int { 0 }\n";
    let (code, _, err) = run("x.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("x.weir:1:41: error[S-Name]: extern `poke` names unknown effect `Nope`"),
        "{err}"
    );
}

/// A refused `within` is reported at `within`, a limit's name taken out of a row broken over
/// lines leaves each line's breaks, and a handler's row takes no effect's `default` (it is
/// inferred where the handler is installed) where a function's does.
#[test]
fn limit_sites_keep_their_positions_and_defaults() {
    let src = "limit s = names only {};\n\
               fn d() -> Int { 0 }\n\
               struct T { n: Int }   drop   within s { }\n\
               fn main() -> Int { 0 }\n";
    let (code, _, err) = run("dr.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with("dr.weir:3:30: error[S-Name]: drop glue takes no limit"),
        "{err}"
    );
    let src = "effect Tick { fn tick() -> Int; }\n\
               limit a = names only {Tick};\n\
               fn eight() -> Int with\n    Tick,\n    a\n{\n    tick()\n}\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("ml.weir", src, &["check", "--format", "json"]);
    assert_eq!(code, 1, "{err}");
    for edit in [
        r#""line":4,"col":9,"end_line":4,"end_col":10},"new_text":""}"#,
        r#""line":5,"col":5,"end_line":5,"end_col":6},"new_text":""}"#,
        r#""line":3,"col":19,"end_line":3,"end_col":19},"new_text":"within a "}"#,
    ] {
        assert!(out.contains(edit), "{edit}: {out}");
    }
    let src = "use std::fs::{Fs};\n\
               effect Tick { fn tick() -> Int; }\n\
               handler T for Tick with Fs { fn tick() { 1 } }\n\
               fn f() with Fs { }\n\
               fn main() -> Int { 0 }\n";
    let (code, out, err) = run("h.weir", src, &["elaborate"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.contains("handler T[Fs: Fs__std__fs] for Tick {"),
        "{out}"
    );
    assert!(
        out.contains("fn f[Fs: Fs__std__fs portable migrates cross]() -> Unit {}"),
        "{out}"
    );
}

/// A call whose result a `canon` bound alone ties to an argument's elements is noted at the
/// loss, naming the bound that lends out of the parameter the argument's declared type names:
/// `J` lending `U` for `ys: &Buf<U>`, not `K`, the first lender (decision 13050).
#[test]
fn canon_lent_tie_note_names_the_arguments_lender() {
    let src = include_str!("corpus/reject/R-shape-canon-other-param-second-lender.w");
    let (code, _, err) = run("lender.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "lender.w:24:47: note: `kid`'s result may borrow inside a `U` of this argument: `J`'s `canon` bound has `k_ref` lend its argument `a`, which names `U` (R-ShapeStable clause 12); use the result before that storage changes, or call `kid` again after"
        ),
        "{err}"
    );
}

/// A write the unit makes that retires a borrow only because another parameter's `canon` bound
/// opens a type parameter is noted at the loss, at the bound (decision 13050).
#[test]
fn canon_lent_write_note_names_the_bound() {
    let src = include_str!("corpus/reject/R-shape-canon-other-param-in-unit.w");
    let (code, _, err) = run("in_unit.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "in_unit.w:15:50: note: `K`'s `canon` bound has `k_ref` lend its argument `a`, which names `U`, so a borrow may lie inside a `U` this write moves (R-ShapeStable clause 12); use it before the write"
        ),
        "{err}"
    );
}

/// A tie a call took before a `loop` keeps its note through the loop's passes, which drop the
/// facts of their own nodes only (`NodeFacts::retain_below`), and a tie the call takes whatever
/// the bounds say (an element holding an `Int` beside its `T`) gets none (decision 13050).
#[test]
fn canon_lent_tie_note_only_for_the_lent_tie() {
    let src = include_str!("corpus/reject/R-shape-canon-other-param-loop.w");
    let (code, _, err) = run("loop.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("loop.w:19:34: note: `kid`'s result may borrow inside a `T` of this argument"),
        "{err}"
    );
    let src = include_str!("corpus/reject/R-shape-canon-other-param-tied-anyway.w");
    let (code, _, err) = run("anyway.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("anyway.w:24:10: error[R-Escape]"), "{err}");
    assert!(!err.contains("note:"), "{err}");
}

/// What drop glue leaves behind its fields is judged at its exit (R-Store clause 13, decisions
/// 13031, 13035), and every field shares `*self`: the report names the field whose referent
/// holds the stored elements' type (`xs`, not `ys`, whose `keep` perform alone is accepted),
/// at that field, and offers no `T: owned`, which `ys`'s type alone would suggest and which
/// would not clear it (review of r13000-keep, W2).
#[test]
fn glue_self_store_names_the_field_stored_through() {
    let src = "use std::buf::{Buf};\n\
               struct W { i: Int, m: Mutex<Option<&W>> }\n\
               fn mk(i: Int) -> W { W { i, m: mutex(None) } }\n\
               fn put_w(a: &W, b: &W) with Lock { b.m.with_lock(|p| { *p = Some(a) }) }\n\
               effect Visit<T> { fn visit(a: keep &T); }\n\
               handler VI: shared for Visit<Int> { fn visit(_a: &Int) { () } }\n\
               struct D<T>: destruct { ys: &Buf<T>, xs: &Buf<W> } drop with Visit<T> shared, Lock, Panic { visit(&self.ys[0]); put_w(&self.xs[0], &self.xs[1]) }\n\
               fn main() -> Int with Alloc, Panic, Lock {\n    \
                   let xs: Buf<W> = Buf::new();\n    \
                   xs.push(mk(4));\n    \
                   xs.push(mk(5));\n    \
                   let ys: Buf<Int> = Buf::new();\n    \
                   ys.push(1);\n    \
                   with VI { let d = D { ys: &ys, xs: &xs }; destroy d; };\n    \
                   let k = 0;\n    \
                   while k < 40 { xs.push(mk(k)); k += 1; }\n    \
                   xs[1].m.with_lock(|p| match *p { Some(r) => r.i, None => 0 })\n\
               }\n";
    let (code, _, err) = run("h04.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "h04.weir:7:38: error[R-ShapeStable]: what the drop glue of `D` stores behind field `xs` \
         borrows into an enum payload of `*self`: no write outside this code would end it when \
         the variant changes\n"
    );
}

/// `T: owned` failing at a concrete argument says what to hand instead; at a type parameter of
/// the caller it does not, since there the fix is the caller's own `owned` (decision 13032;
/// R-typebound-owned-borrow).
#[test]
fn owned_bound_failure_says_what_to_hand() {
    let src = std::fs::read_to_string(format!(
        "{ROOT}/tests/surface/reject/R-typebound-owned-borrow.weir"
    ))
    .expect("case");
    let (code, _, err) = run("main.weir", &src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    let hint = "does not admit: hand it a value that holds none (a copy of what the borrow \
                reaches, an index into its storage, or an owned box)";
    assert!(
        err.contains(&format!(
            "error[R-TypeBound]: `&Int` may hold a borrow, which `T: owned` of `keep` {hint}"
        )),
        "{err}"
    );
    assert!(
        err.contains(
            "error[R-TypeBound]: `U` may hold a borrow, which `T: owned` of `keep` does not admit\n"
        ),
        "{err}"
    );
}

/// A local handed on while it holds a borrow taken through its own `&mut` is refused with a note
/// at the store that built the pair, saying what to write (decision 13430); a self-loan with no
/// `&mut` (decision 10790) gets no such note. The corpus pins only the (rule, line) sets.
#[test]
fn self_reborrow_refusal_notes_the_store_and_what_to_write() {
    let note = "this stores into `s` a borrow taken through `s`'s own `&mut`";
    let src = include_str!("corpus/reject/R-escape-self-reborrow-call-result.w");
    let (code, _, err) = run("call_result.w", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    let at = err.find(note).unwrap_or_else(|| panic!("{err}"));
    assert!(err[at..].contains("call_result.w:13:5"), "{err}");
    let src = include_str!("corpus/reject/R-escape-self-loan-move-arg.w");
    let (code, _, err) = run("self_loan.w", src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(!err.contains("own `&mut`"), "{err}");
}

/// A module whose doc comment holds a ` ```weir ` block, an untagged one and a ` ```text ` one
/// (surface.md §15): the first two are doc tests, the third is never compiled.
const DOC_GEO: &str = r#"//! Shapes.

/// Twice `x`.
///
/// ```weir
/// use geo::{double};
///
/// fn main() -> Int with Panic {
///     double(21)
/// }
///
/// //> outcome: value 42
/// //> trace:
/// ```
///
/// ```
/// use geo::{double};
///
/// fn main() -> Int with Panic {
///     double(2)
/// }
/// ```
///
/// ```text
/// double(21) is 42, and this is no program
/// ```
pub fn double(x: Int) -> Int with Panic {
    x * 2
}
"#;

/// `weir test` runs each doc test after the `#[test]`s, as a program of its own named by its
/// item and its fence's line, and counts them in its summary (surface.md §15); a ` ```text `
/// block is left alone.
#[test]
fn doc_test_passes_and_text_blocks_are_untouched() {
    let (code, out, err) = run("geo.weir", DOC_GEO, &["test"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "doc geo::double (geo.weir:5): ok\n\
         doc geo::double (geo.weir:16): ok\n\
         2 tests (2 doc): 2 passed, 0 failed\n"
    );
}

/// A doc test whose `//> ` lines are not what `weir run` prints for it fails at its fence's
/// line, showing both, and `weir test` exits 9.
#[test]
fn doc_test_whose_output_differs_shows_both() {
    let src = "/// Twice `x`.\n\
               ///\n\
               /// ```weir\n\
               /// use bad::{double};\n\
               ///\n\
               /// fn main() -> Int with Panic {\n\
               ///     double(2)\n\
               /// }\n\
               ///\n\
               /// //> outcome: value 5\n\
               /// ```\n\
               pub fn double(x: Int) -> Int with Panic {\n    x * 2\n}\n";
    let (code, out, err) = run("bad.weir", src, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    assert_eq!(
        out,
        "doc bad::double (bad.weir:3): FAILED\n  \
         its `//> ` lines differ from what `weir run` prints:\n  \
         expected:\n  outcome: value 5\n  got:\n  outcome: value 4\n  trace:\n\
         1 tests (1 doc): 0 passed, 1 failed\n"
    );
}

/// A doc test that does not check fails with its diagnostics at the documented file's own lines
/// and columns, and `weir test` exits 1.
#[test]
fn doc_test_that_does_not_check_reports_at_the_files_line() {
    let src = "/// Twice `x`.\n\
               /// ```weir\n\
               /// use refused::{double};\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     double(2)\n\
               /// }\n\
               /// ```\n\
               pub fn double(x: Int) -> Int with Panic {\n    x * 2\n}\n";
    let (code, out, err) = run("refused.weir", src, &["test"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc refused::double (refused.weir:2): FAILED\n  \
             error[S-Cap]: no `Panic` capability in scope, which `double` needs\n   \
             --> refused.weir:6:9\n"
        ),
        "{out}"
    );
    assert!(
        out.ends_with("1 tests (1 doc): 0 passed, 1 failed\n"),
        "{out}"
    );
    // `--format short` holds for a doc test's diagnostics too.
    let (code, out, err) = run("refused.weir", src, &["test", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc refused::double (refused.weir:2): FAILED\n  \
             refused.weir:6:9: error[S-Cap]: no `Panic` capability in scope, which `double` needs"
        ),
        "{out}"
    );
}

/// ` ```weir no_run ` is checked and never run: a block whose run would halt passes; one with
/// `//> ` lines fails, since it has no output to compare.
#[test]
fn doc_test_no_run_is_checked_and_not_run() {
    let src = "/// Unwraps nothing.\n\
               ///\n\
               /// ```weir no_run\n\
               /// fn main() -> Int with Panic {\n\
               ///     let v: Option<Int> = None;\n\
               ///     v.unwrap()\n\
               /// }\n\
               /// ```\n\
               ///\n\
               /// ```weir no_run\n\
               /// fn main() {}\n\
               ///\n\
               /// //> outcome: value ()\n\
               /// ```\n\
               pub fn note() {}\n";
    let (code, out, err) = run("notes.weir", src, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    assert_eq!(
        out,
        "doc notes::note (notes.weir:3): ok\n\
         doc notes::note (notes.weir:10): FAILED\n  \
         a `no_run` block has no output to compare: delete its `//> ` lines\n\
         2 tests (2 doc): 1 passed, 1 failed\n"
    );
}

/// ` ```weir error R-X … ` must be refused by exactly the rules it names: the right rule passes,
/// another or none fails, and a name that is no rule, or any other word after `weir`, fails the
/// block instead of skipping it.
#[test]
fn doc_test_error_names_exactly_its_rules() {
    let lend = "/// fn main() -> Int {\n\
                ///     let o: Option<Int> = Some(1);\n\
                ///     let r = o.as_mut();\n\
                ///     o = None;\n\
                ///     match r {\n\
                ///         Some(x) => *x,\n\
                ///         None => 0,\n\
                ///     }\n\
                /// }\n";
    let src = format!(
        "/// Lends.\n\
         /// ```weir error R-Loan\n{lend}/// ```\n\
         /// ```weir error R-Escape\n{lend}/// ```\n\
         /// ```weir error R-Loan\n/// fn main() {{}}\n/// ```\n\
         /// ```weir error R-Nope\n/// fn main() {{}}\n/// ```\n\
         /// ```weir ignore\n/// fn main() {{}}\n/// ```\n\
         pub fn lend() {{}}\n"
    );
    let (code, out, err) = run("lend.weir", &src, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    // R-Loan's message is its rule's to change: the rule and the file's line are what is pinned.
    assert!(
        out.starts_with(
            "doc lend::lend (lend.weir:2): ok\n\
             doc lend::lend (lend.weir:13): FAILED\n  \
             expected errors of R-Escape, got R-Loan:\n  \
             error[R-Loan]: "
        ),
        "{out}"
    );
    assert!(out.contains("\n    --> lend.weir:18:15\n"), "{out}");
    assert!(
        out.ends_with(
            "doc lend::lend (lend.weir:24): FAILED\n  \
             expected an error of R-Loan; the block checks\n\
             doc lend::lend (lend.weir:27): FAILED\n  \
             `R-Nope` names no rule (`weir explain --list` lists them)\n\
             doc lend::lend (lend.weir:30): FAILED\n  \
             `weir ignore` is no doc test: write `weir`, `weir no_run` or `weir error <rule>…`\n\
             5 tests (5 doc): 1 passed, 4 failed\n"
        ),
        "{out}"
    );
}

/// The summary counts doc tests beside `#[test]`s, `--filter` selects them by their printed
/// name, a program with errors runs none, and under `--native`, `--explore` and `--coins`,
/// whose runs are not `weir run`'s, none runs and the summary says so.
#[test]
fn test_summary_counts_doc_tests_and_says_when_none_ran() {
    let src =
        format!("{DOC_GEO}\n#[test]\nfn doubles() with Panic {{\n    let _ = double(1);\n}}\n");
    let (code, out, err) = run("geo.weir", &src, &["test"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        out.ends_with("3 tests (2 doc): 3 passed, 0 failed\n"),
        "{out}"
    );
    // `--filter` is a substring of the printed name: `geo.weir:1` selects the block at line 16,
    // and the closing parenthesis makes a file and line exact.
    let (code, out, err) = run("geo.weir", &src, &["test", "--filter", "geo.weir:1"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "doc geo::double (geo.weir:16): ok\n\
         1 tests (1 doc): 1 passed, 0 failed, 2 filtered out\n"
    );
    let (code, out, err) = run("geo.weir", &src, &["test", "--filter", "geo.weir:1)"]);
    assert_eq!(
        (code, err.as_str()),
        (2, "weir: `--filter` matches no test of the program\n"),
        "{out}"
    );
    for flag in ["--native", "--explore"] {
        let (code, out, err) = run("geo.weir", DOC_GEO, &["test", flag]);
        assert_eq!(code, 0, "{out}{err}");
        assert_eq!(
            out,
            format!("0 tests: 0 passed, 0 failed, 2 doc tests not run under {flag}\n")
        );
    }
    let (code, out, err) = run("geo.weir", &src, &["test", "--coins", "doubles=0"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "test doubles: ok\n\
         1 tests: 1 passed, 0 failed, 2 doc tests not run under --coins\n"
    );
    let broken = src.replace("x * 2", "x * true");
    let (code, out, _) = run("geo.weir", &broken, &["test"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.ends_with(
            "doc geo::double (geo.weir:5): not run: the program has errors\n\
             doc geo::double (geo.weir:16): not run: the program has errors\n\
             3 tests (2 doc): 0 passed, 0 failed, 3 not run\n"
        ),
        "{out}"
    );
}

/// A doc test is named by the member its comment documents, never by an identifier of that
/// member's attributes (`#[on_abort = abandon]` on `Tok` names `Tok`).
#[test]
fn doc_test_is_named_by_its_member_not_its_attribute() {
    let src = "/// A token.\n\
               ///\n\
               /// ```weir\n\
               /// fn main() -> Int {\n\
               ///     1\n\
               /// }\n\
               /// ```\n\
               #[on_abort = abandon]\n\
               pub struct Tok: linear {\n    v: Int,\n}\n\n\
               fn abandon(t: Tok) {\n    discard t\n}\n";
    let (code, out, err) = run("tok.weir", src, &["test"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "doc tok::Tok (tok.weir:3): ok\n1 tests (1 doc): 1 passed, 0 failed\n"
    );
}

/// `weir test std/<m>.weir` in a tree, or `weir test <m>.weir` inside its `std/`, judges the
/// module's doc tests as `cargo test --test std` does: their programs load from beside the
/// tree's `std/`, outside that package, so their `use std::…` lines name the embedded std alone,
/// not a second copy of it.
#[test]
fn doc_tests_of_a_std_file_run_from_its_tree() {
    let std_dir = Path::new(ROOT).join("std");
    for (cwd, file) in [
        (Path::new(ROOT), "std/fs.weir"),
        (std_dir.as_path(), "fs.weir"),
    ] {
        let (code, out, err) = weir_in(cwd, &["test", file]);
        assert_eq!(code, 0, "{file}: {out}{err}");
        let docs = out.lines().filter(|l| l.starts_with("doc std::fs")).count();
        assert!(docs >= 2, "{file}: {out}");
        assert!(
            out.lines()
                .filter(|l| l.starts_with("doc "))
                .all(|l| l.ends_with(": ok")),
            "{file}: {out}"
        );
    }
}

/// An `error` block names the rules of the errors in the block itself: one raised in a file it
/// imports fails it, shown where it is, rather than standing for the block's refusal.
#[test]
fn doc_test_error_counts_only_the_blocks_own_errors() {
    let dir = Scratch::new("doc-error-elsewhere");
    let helper = "pub fn fine() -> Int {\n    1\n}\n\n\
                  pub fn lend() -> Int {\n    \
                  let o: Option<Int> = Some(1);\n    \
                  let r = o.as_mut();\n    \
                  o = None;\n    \
                  match r {\n        Some(x) => *x,\n        None => 0,\n    }\n}\n";
    let src = "/// Calls `fine`.\n\
               ///\n\
               /// ```weir error R-Loan\n\
               /// use helper::{fine};\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     fine()\n\
               /// }\n\
               /// ```\n\
               pub fn f() {}\n";
    std::fs::write(dir.join("helper.weir"), helper).expect("write helper");
    std::fs::write(dir.join("r.weir"), src).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "r.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc r::f (r.weir:3): FAILED\n  \
             a file it imports has errors:\n  error[R-Loan]: "
        ),
        "{out}"
    );
    assert!(out.contains("helper.weir:9:11\n"), "{out}");
    assert!(
        out.ends_with("1 tests (1 doc): 0 passed, 1 failed\n"),
        "{out}"
    );
}

/// Fences as CommonMark counts them, read by the doc tests and `weir doc` alike: a block opened
/// by four backticks is a doc test, closed by four and not by the line of three inside it; a
/// run followed by a backtick is inline code, no fence; an info string another tool reads as
/// Weir (`weir,no_run`, `Weir`, `{.weir}`, `weir-lang`) fails, saying so; and `weir doc` shows
/// every tested block, `weir no_run` and `weir error …` among them, as Weir code.
const DOC_FENCES: &str = "/// Four backticks, around a line of three:\n\
                          ///\n\
                          /// ````weir\n\
                          /// fn main() -> usize {\n\
                          ///     let s = \"a\n\
                          /// ```\n\
                          /// b\";\n\
                          ///     s.len()\n\
                          /// }\n\
                          ///\n\
                          /// //> outcome: value 7\n\
                          /// //> trace:\n\
                          /// ````\n\
                          ///\n\
                          /// ```weir,no_run\n\
                          /// fn main() {}\n\
                          /// ```\n\
                          ///\n\
                          /// ```Weir\n\
                          /// fn main() {}\n\
                          /// ```\n\
                          ///\n\
                          /// ```{.weir}\n\
                          /// fn main() {}\n\
                          /// ```\n\
                          ///\n\
                          /// ```weir-lang\n\
                          /// fn main() {}\n\
                          /// ```\n\
                          ///\n\
                          /// ```weir``` names the language, inline, at a line's start.\n\
                          ///\n\
                          /// ```weir no_run\n\
                          /// fn main() {}\n\
                          /// ```\n\
                          ///\n\
                          /// ```weir error R-Loan\n\
                          /// fn main() {}\n\
                          /// ```\n\
                          pub fn f() {}\n";

#[test]
fn doc_test_fences_are_counted_and_weir_like_info_strings_fail() {
    let (code, out, err) = run("fences.weir", DOC_FENCES, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    let invalid = "is no doc test: write `weir`, `weir no_run` or `weir error <rule>…`";
    assert_eq!(
        out,
        format!(
            "doc fences::f (fences.weir:3): ok\n\
             doc fences::f (fences.weir:15): FAILED\n  `weir,no_run` {invalid}\n\
             doc fences::f (fences.weir:19): FAILED\n  `Weir` {invalid}\n\
             doc fences::f (fences.weir:23): FAILED\n  `{{.weir}}` {invalid}\n\
             doc fences::f (fences.weir:27): FAILED\n  `weir-lang` {invalid}\n\
             doc fences::f (fences.weir:33): ok\n\
             doc fences::f (fences.weir:37): FAILED\n  \
             expected an error of R-Loan; the block checks\n\
             7 tests (7 doc): 2 passed, 5 failed\n"
        )
    );
}

/// `weir doc` renders a tested block as Weir code, a four-backtick one and the `no_run` and
/// `error` forms included, and the forms that fail as the language they name.
#[test]
fn doc_renders_tested_blocks_as_weir() {
    let dir = Scratch::new("doc-fences");
    std::fs::write(dir.join("fences.weir"), DOC_FENCES).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["doc", "--out", "d", "fences.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    let html = std::fs::read_to_string(dir.join("d/fences.html")).expect("the page");
    assert_eq!(
        html.matches("<pre><code class=\"language-weir\">").count(),
        3,
        "{html}"
    );
    for other in ["weir,no_run", "Weir", "{.weir}", "weir-lang"] {
        assert!(
            html.contains(&format!("<code class=\"language-{other}\">")),
            "{other}: {html}"
        );
    }
    assert!(!html.contains("language-`"), "{html}");
}

/// A doc test's program is a root, never a module of its package: a block declaring a `pub fn`
/// owes no `.iface`, and no manifest line grants a block `unsafe`, which S-Unsafe says without
/// naming the invented module the block is loaded as.
#[test]
fn doc_test_in_a_package_owes_no_interface_and_gets_no_unsafe() {
    let dir = Scratch::new("doc-pkg-pub");
    std::fs::write(dir.join("weir.pkg"), "package demo\n").expect("write manifest");
    let src = "/// Helps.\n\
               ///\n\
               /// ```weir\n\
               /// pub fn helper() -> Int {\n\
               ///     1\n\
               /// }\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     helper()\n\
               /// }\n\
               ///\n\
               /// //> outcome: value 1\n\
               /// //> trace:\n\
               /// ```\n\
               pub fn p() {}\n";
    std::fs::write(dir.join("lib.weir"), src).expect("write module");
    let (code, out, err) = weir_in(dir.path(), &["interface", "--bless", "lib.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, out, err) = weir_in(dir.path(), &["test", "lib.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "doc demo::lib::p (lib.weir:3): ok\n1 tests (1 doc): 1 passed, 0 failed\n"
    );
    let raw = "/// Writes raw.\n\
               ///\n\
               /// ```weir\n\
               /// use std::raw::{alloc_raw, free_raw, ptr_write};\n\
               /// fn main() -> u64 with Alloc {\n\
               ///     let p = alloc_raw::<u64>(4, 8);\n\
               ///     unsafe { ptr_write(p, 7) };\n\
               ///     unsafe { free_raw(p, 4) };\n\
               ///     7\n\
               /// }\n\
               /// ```\n\
               pub fn p() {}\n";
    std::fs::write(dir.join("lib.weir"), raw).expect("write module");
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "lib.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc demo::lib::p (lib.weir:3): FAILED\n  \
             lib.weir:7:9: error[S-Unsafe]: a doc test's block, its package's `main`, may not \
             contain an `unsafe` block: no manifest line grants a block `unsafe`"
        ),
        "{out}"
    );
    assert!(!out.contains("main_"), "{out}");
}

/// A block with no `//> ` lines that ends otherwise than in an outcome value fails with that
/// run, at the documented file's own lines: a halt is a failure (exit 9), an inconclusive run
/// exit 4, and a violation (an `unsafe` block's obligation, design decision 65) exit 3.
#[test]
fn doc_test_without_footer_fails_with_its_run_at_the_files_lines() {
    let block = |body: &str| {
        format!(
            "/// Runs.\n\
             ///\n\
             /// ```weir\n\
             {body}\
             /// ```\n\
             pub fn f() {{}}\n"
        )
    };
    let halt = block(
        "/// fn main() -> Int with Panic {\n\
         ///     let v: Option<Int> = None;\n\
         ///     v.unwrap()\n\
         /// }\n",
    );
    let (code, out, err) = run("halt.weir", &halt, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    assert!(
        out.starts_with("doc halt::f (halt.weir:3): FAILED\n  outcome: halt "),
        "{out}"
    );
    assert!(out.contains(" at 6:9\n"), "{out}");
    let fuel = block(
        "/// fn main() -> Int {\n\
         ///     let n = 0;\n\
         ///     for i in 0..1000000 {\n\
         ///         n +%= i\n\
         ///     };\n\
         ///     n\n\
         /// }\n",
    );
    let (code, out, err) = run("fuel.weir", &fuel, &["test", "--max-fuel", "1000"]);
    assert_eq!(code, 4, "{out}{err}");
    assert!(
        out.starts_with("doc fuel::f (fuel.weir:3): FAILED\n  outcome: inconclusive"),
        "{out}"
    );
    let raw = block(
        "/// use std::raw::{alloc_raw, free_raw, ptr_read};\n\
         /// fn main() -> u64 with Alloc {\n\
         ///     let p = alloc_raw::<u64>(4, 8);\n\
         ///     let v = unsafe { ptr_read(p) };\n\
         ///     unsafe { free_raw(p, 4) };\n\
         ///     v\n\
         /// }\n",
    );
    let (code, out, err) = run("raw.weir", &raw, &["test"]);
    assert_eq!(code, 3, "{out}{err}");
    assert!(
        out.starts_with(
            "doc raw::f (raw.weir:3): FAILED\n  \
             violation[raw]: `ptr_read` of an uninitialised slot at 7:35\n"
        ),
        "{out}"
    );
}

/// `ptr_offset(p, 0 -% d)` steps `d` slots back, as native code's `getelementptr` does
/// (decision 12691): an interposing allocator stepping back inside its own block runs under
/// `weir run` as its binary does, where the interpreter used to saturate the offset and report
/// a `raw` violation at slot `usize::MAX`. A step back past the block's start is still met by
/// the access that uses it.
#[test]
fn ptr_offset_steps_back_by_a_wrapped_offset() {
    let shift = "use std::raw::{layout_new, mem_from_ptr, mem_into_ptr, ptr_offset};
struct V: forget { x: Int }
handler Shift for Alloc in up with up: Alloc {
    fn alloc(l: Layout) {
        let m = up.alloc(unsafe { layout_new(l.size +% 16, 16) });
        let p = unsafe { mem_into_ptr(m) };
        unsafe { mem_from_ptr(ptr_offset(p, 16), l.size) }
    }
    fn free(m: Mem) {
        let q = unsafe { mem_into_ptr(m) };
        up.free(unsafe { mem_from_ptr(ptr_offset(q, 0 -% 16), 0) })
    }
    fn resize(_m: &mut Mem, _l: Layout) {}
}
fn main() -> Int with Alloc {
    with a = Shift {
        let b = new[a] V { x: 7 };
        let n = b.x;
        destroy b;
        n
    }
}
";
    let (code, out) = weir("shift.weir", shift, &["run"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 7\ntrace: \n"));
    let before = "use std::raw::{alloc_raw, free_raw, ptr_offset, ptr_read, ptr_write};
fn main() -> u64 with Alloc {
    let p = alloc_raw::<u64>(4, 8);
    unsafe { ptr_write(p, 5u64) };
    let v = unsafe { ptr_read(ptr_offset(p, 0 -% 1)) };
    unsafe { free_raw(p, 4) };
    v
}
";
    let (code, out) = weir("before.weir", before, &["run"]);
    assert_eq!(code, 3, "{out}");
    assert!(
        out.starts_with("violation[raw]: `ptr_read` at slot "),
        "{out}"
    );
}

/// `ptr_offset` steps as Rust's `wrapping_add` under `weir run` as natively (decision 15355):
/// a null pointer stepped one slot of `u64` is address 8, not null, and stepped back is null;
/// `ptr_from_addr(16)` stepped one slot is address 24; a step out of a block and back, by one
/// slot or a thousand, reads the block (the interpreter kept a stepped null null and stepped an
/// address by bytes).
#[test]
fn ptr_offset_steps_addresses_by_slots() {
    let src = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/ptr_offset_wraps.weir"),
    )
    .unwrap();
    let (code, out) = weir("steps.weir", &src, &["run"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 5531\ntrace: \n"));
}

/// A `u64` pointer stepped one slot from null is address 8 in a checked run, a foreign pointer
/// whose free mark bits are those below its pointee's alignment its address leaves zero, as
/// natively: a mark of 4 fits and one of 8 is a `raw` violation. A run with no checker knows no
/// pointee for `ptr_offset` and keeps the stepped pointer the null of its own type (decision
/// 15355), whose bits below 8 are free, so both marks are judged alike there. A `u64` pointer
/// made from address 12 leaves only bits below 4 free, so a mark of 4 is a violation.
#[test]
fn ptr_offset_of_null_unchecked_keeps_its_alignment() {
    let tagged = |base: &str, t: u8| {
        format!(
            "use std::raw::{{ptr_from_addr, ptr_null, ptr_offset, ptr_tag, ptr_tag_of}};
fn main() -> usize {{
    let p = unsafe {{ ptr_tag({base}, {t}) }};
    ptr_tag_of(p)
}}
"
        )
    };
    let stepped = "ptr_offset(ptr_null::<u64>(), 1)";
    for args in [&["run"][..], &["run", "--unchecked"]] {
        let (code, out) = weir("tag.weir", &tagged(stepped, 4), args);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 4\ntrace: \n"),
            "{args:?}"
        );
        let (code, out) = weir("tag.weir", &tagged(stepped, 8), args);
        assert_eq!(code, 3, "{args:?}: {out}");
        assert!(
            out.starts_with("violation[raw]: `ptr_tag` of mark bits 8 on a pointer"),
            "{args:?}: {out}"
        );
    }
    let (code, out) = weir("tag.weir", &tagged("ptr_from_addr::<u64>(12)", 4), &["run"]);
    assert_eq!(code, 3, "{out}");
    assert!(
        out.starts_with(
            "violation[raw]: `ptr_tag` of mark bits 4 on a pointer whose pointee is 4-aligned"
        ),
        "{out}"
    );
}

/// A handler that is not canonical keeps `INSTANCE_DEPTH` (decision 15351): `Down`'s clause
/// installs `Drop0`, a suspending handler, and a `Down` over it around its own `go`, so each
/// level is a new `Down` instance and a new clause instance, which `weir build` refuses at 128
/// (a canonical handler's clauses nest up to R-Canon clause 13's limit instead).
#[test]
fn non_canonical_clause_instances_refused_at_128() {
    let src = "use std::sched::{drop_empty, pop, push, queue};

effect Push {
    linear fn yield(x: Int);
}
effect Rec {
    linear fn go(n: Int) -> Int;
}
handler Sum(mut t: Int) for Push {
    fn yield(x) cont k {
        self.t +%= x;
        resume k(())
    }
}
handler Drop0(mut q: Queue<Unit, linear>) for Push {
    fn yield(_x) cont k {
        push(self.q, k);
        let j = pop(self.q);
        resume j(())
    }
    finally {
        drop_empty(self.q)
    }
}
handler Down : shared for Rec with Push, Alloc {
    fn go(n) cont k {
        yield(n);
        let r = if n == 0 { 0 } else { with Drop0(queue()) { with Down { go(n -% 1) } } };
        resume k(r)
    }
}
fn main() -> Int with Alloc {
    with Sum(0) { with Down { go(10) } }
}
";
    let (code, out) = weir("down.weir", src, &["run"]);
    assert_eq!((code, out.as_str()), (0, "outcome: value 0\ntrace: \n"));
    let (code, _, err) = run("down.weir", src, &["build", "--emit-llvm"]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("`Down.go` is instantiated inside 128 of its own instances"),
        "{err}"
    );
}

/// W-Type clause 13's capability sentence (decision 15353): a recursion handing on a forwarding
/// handler it installs over its own capability is refused at the call, naming the function and
/// the instance it would make, as `weir build` named it.
#[test]
fn forward_recursion_names_its_growing_instance() {
    let src = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/corpus/reject/R-forward-recursion-grows.w"),
    )
    .unwrap();
    let (code, _, err) = run("grows.w", &src, &["check"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "`lvl` is instantiated inside its own instances, each a new one (`lvl[Fwd[…]]`)"
        ),
        "{err}"
    );
}

/// Blocks in list items, with a non-ASCII name: each diagnostic is at the documented file's own
/// line and column, in characters. A fence is one at any indentation, so a block indented four
/// spaces under `- item:`, under `10. item:` and under a nested item, which CommonMark reads as
/// Weir code, is a doc test too.
#[test]
fn doc_test_indented_block_reports_at_the_files_columns() {
    let src = "/// A list:\n\
               ///\n\
               /// - first, an example:\n\
               ///\n\
               ///   ```weir\n\
               ///   fn main() -> Int {\n\
               ///       let é = 1;\n\
               ///       é + true\n\
               ///   }\n\
               ///   ```\n\
               ///\n\
               ///     ```weir\n\
               ///     fn main() -> Int {\n\
               ///         \"ü\" + 3\n\
               ///     }\n\
               ///     ```\n\
               ///\n\
               /// 10. item:\n\
               ///\n\
               ///     ```weir\n\
               ///     fn main() -> Int { undefined_f() }\n\
               ///     ```\n\
               ///\n\
               /// - outer\n\
               ///   - inner:\n\
               ///\n\
               ///     ```weir\n\
               ///     fn main() -> Int { undefined_g() }\n\
               ///     ```\n\
               pub fn f() {}\n";
    let (code, out, err) = run("ind.weir", src, &["test", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with("doc ind::f (ind.weir:5): FAILED\n  ind.weir:7:15: error["),
        "{out}"
    );
    for at in [
        "ind.weir:8:11: error[",
        "doc ind::f (ind.weir:12): FAILED\n  ind.weir:14:13: error[",
        "doc ind::f (ind.weir:20): FAILED\n  ind.weir:21:28: error[S-Name]",
        "doc ind::f (ind.weir:27): FAILED\n  ind.weir:28:28: error[S-Name]",
    ] {
        assert!(out.contains(at), "{at}: {out}");
    }
    assert!(
        out.ends_with("4 tests (4 doc): 0 passed, 4 failed\n"),
        "{out}"
    );
}

/// A footer is `weir run`'s output, human whatever `--format` says: a block whose footer holds
/// the diagnostic that refuses it passes both ways.
#[test]
fn doc_test_footer_is_compared_in_the_human_layout() {
    let src = "/// Refused:\n\
               ///\n\
               /// ```weir error W-Type\n\
               /// fn main() -> Int with Panic {\n\
               ///     1 + true\n\
               /// }\n\
               ///\n\
               /// //> error[W-Type]: expected `Int`, found `Bool`\n\
               /// //>  --> main.weir:2:9\n\
               /// //>   |\n\
               /// //> 2 |     1 + true\n\
               /// //>   |         ^^^^\n\
               /// //>\n\
               /// ```\n\
               pub fn g() {}\n";
    for args in [&["test"][..], &["test", "--format", "short"]] {
        let (code, out, err) = run("eb.weir", src, args);
        assert_eq!(code, 0, "{args:?}: {out}{err}");
        assert_eq!(
            out, "doc eb::g (eb.weir:3): ok\n1 tests (1 doc): 1 passed, 0 failed\n",
            "{args:?}"
        );
    }
}

/// An `error` block whose refusal is reported at the file it collides with, a duplicate `impl`
/// of an imported trait for an imported type, is the block's own: the diagnostic's note is at
/// the block's `impl`. An imported module's own duplicate notes its own other `impl`, never the
/// block's, so it fails the block as an imported error.
#[test]
fn doc_test_error_counts_a_collision_noted_in_the_block() {
    let dir = Scratch::new("doc-dup-impl");
    let shape = "/// A point.\npub struct P {\n    pub x: Int,\n}\n\n\
                 /// Its label.\npub trait Label {\n    fn label(&self) -> Int;\n}\n\n\
                 impl Label for P {\n    fn label(&self) -> Int {\n        self.x\n    }\n}\n";
    let src = "/// Labels again.\n\
               ///\n\
               /// ```weir error S-Coherence\n\
               /// use shape::{Label, P};\n\
               ///\n\
               /// impl Label for P {\n\
               ///     fn label(&self) -> Int {\n\
               ///         0\n\
               ///     }\n\
               /// }\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     P { x: 1 }.label()\n\
               /// }\n\
               /// ```\n\
               pub fn f() {}\n";
    std::fs::write(dir.join("shape.weir"), shape).expect("write shape");
    std::fs::write(dir.join("dup.weir"), src).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "dup.weir"]);
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(
        out,
        "doc dup::f (dup.weir:3): ok\n1 tests (1 doc): 1 passed, 0 failed\n"
    );
    let shape = "pub struct P {\n    pub x: Int,\n}\n\n\
                 pub trait Label {\n    fn label(&self) -> Int;\n}\n\n\
                 impl Label for P {\n    fn label(&self) -> Int {\n        self.x\n    }\n}\n\n\
                 impl<T> Label for T {\n    fn label(&self) -> Int {\n        7\n    }\n}\n";
    let src = "/// A label of one's own type.\n\
               ///\n\
               /// ```weir error S-Coherence\n\
               /// use shape::{Label};\n\
               ///\n\
               /// struct Q {}\n\
               ///\n\
               /// impl Label for Q {\n\
               ///     fn label(&self) -> Int {\n\
               ///         1\n\
               ///     }\n\
               /// }\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     Q {}.label()\n\
               /// }\n\
               /// ```\n\
               pub fn f() {}\n";
    std::fs::write(dir.join("shape.weir"), shape).expect("write shape");
    std::fs::write(dir.join("d.weir"), src).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "d.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc d::f (d.weir:3): FAILED\n  a file it imports has errors:\n  \
             shape.weir:15:1: error[S-Coherence]: duplicate `impl` of `Label` for `T`\n  \
             shape.weir:9:1: note: the other `impl` is here\n"
        ),
        "{out}"
    );
}

/// A `no_run` block importing a file with an error fails, saying so first; a block with an
/// error of its own shows it first, and the imported one after the line that says so.
#[test]
fn doc_test_no_run_fails_on_an_imported_error() {
    let dir = Scratch::new("doc-no-run-import");
    let helper = "pub fn fine() -> Int {\n    1\n}\n\nfn bad() -> Int {\n    1 + true\n}\n";
    let src = "/// Calls `fine`.\n\
               ///\n\
               /// ```weir no_run\n\
               /// use helper::{fine};\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     fine()\n\
               /// }\n\
               /// ```\n\
               pub fn f() {}\n";
    std::fs::write(dir.join("helper.weir"), helper).expect("write helper");
    std::fs::write(dir.join("nr.weir"), src).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "nr.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc nr::f (nr.weir:3): FAILED\n  a file it imports has errors:\n  \
             helper.weir:6:9: error[W-Type]"
        ),
        "{out}"
    );
    let both = "/// Calls `fine` wrongly.\n\
                ///\n\
                /// ```weir no_run\n\
                /// use helper::{fine};\n\
                ///\n\
                /// fn main() -> Int {\n\
                ///     fine() + true\n\
                /// }\n\
                /// ```\n\
                pub fn g() {}\n";
    std::fs::write(dir.join("nb.weir"), both).expect("write program");
    let (code, out, err) = weir_in(dir.path(), &["test", "--format", "short", "nb.weir"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(
            "doc nb::g (nb.weir:3): FAILED\n  nb.weir:7:18: error[W-Type]: expected `Int`, \
             found `Bool`\n"
        ),
        "{out}"
    );
    assert!(
        out.contains("\n  a file it imports has errors:\n  helper.weir:6:9: error[W-Type]"),
        "{out}"
    );
}

/// A string literal over several lines takes their indentation once placed at the file's
/// lines, so the placed copy may check or run otherwise than the block: unless it ends with the
/// same outcome, positions aside, or reports the same diagnostics, the failure shows the
/// block's own run or diagnostics, saying so, never an empty report nor the copy's.
#[test]
fn doc_test_whose_placed_copy_differs_shows_its_own_failure() {
    let ran = "/// A string across lines:\n\
               ///\n\
               /// ```weir\n\
               /// fn main() -> usize with Panic {\n\
               ///     let s = \"a\n\
               /// b\";\n\
               ///     if s.len() == 3 {\n\
               ///         let v: Option<usize> = None;\n\
               ///         v.unwrap()\n\
               ///     } else {\n\
               ///         s.len()\n\
               ///     }\n\
               /// }\n\
               /// ```\n\
               pub fn f() {}\n";
    let own = "(in the block's own lines, as `main.weir`: placed at the file's lines it runs \
               otherwise)";
    let (code, out, err) = run("ml.weir", ran, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    assert!(
        out.starts_with(&format!(
            "doc ml::f (ml.weir:3): FAILED\n  {own}\n  outcome: halt "
        )),
        "{out}"
    );
    assert!(out.contains(" at 6:9\n"), "{out}");
    let checked = "/// A length across lines:\n\
                   ///\n\
                   /// ```weir no_run\n\
                   /// const L: usize = \"a\n\
                   /// b\".len();\n\
                   ///\n\
                   /// fn main() -> Int {\n\
                   ///     let _x: [u8; L] = [0u8; 7];\n\
                   ///     1\n\
                   /// }\n\
                   /// ```\n\
                   pub fn h() {}\n";
    let (code, out, err) = run("mlc.weir", checked, &["test", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(
        out.starts_with(&format!(
            "doc mlc::h (mlc.weir:3): FAILED\n  {own}\n  main.weir:5:23: error[W-Type]"
        )),
        "{out}"
    );
    let halts = "/// A length over two lines.\n\
                 ///\n\
                 /// ```weir\n\
                 /// fn main() -> Int with Panic {\n\
                 ///     let n = \"a\n\
                 /// b\".len();\n\
                 ///     let v: Option<Int> = None;\n\
                 ///     if n == 3 {\n\
                 ///         v.expect(\"in the block\")\n\
                 ///     } else {\n\
                 ///         v.expect(\"placed\")\n\
                 ///     }\n\
                 /// }\n\
                 /// ```\n\
                 pub fn f() {}\n";
    let (code, out, err) = run("r.weir", halts, &["test"]);
    assert_eq!(code, 9, "{out}{err}");
    assert!(
        out.starts_with(&format!(
            "doc r::f (r.weir:3): FAILED\n  {own}\n  outcome: halt \"in the block\" at 6:9\n"
        )),
        "{out}"
    );
    let typed = "/// A length over two lines.\n\
                 ///\n\
                 /// ```weir\n\
                 /// const L: usize = \"a\n\
                 /// b\".len();\n\
                 ///\n\
                 /// fn main() -> Int {\n\
                 ///     let _a: [u8; L] = [0u8; 7];\n\
                 ///     let _b: [u8; L] = [0u8; 3];\n\
                 ///     0\n\
                 /// }\n\
                 /// ```\n\
                 pub fn f() {}\n";
    let (code, out, err) = run("m.weir", typed, &["test", "--format", "short"]);
    assert_eq!(code, 1, "{out}{err}");
    assert_eq!(
        out,
        format!(
            "doc m::f (m.weir:3): FAILED\n  {own}\n  main.weir:5:23: error[W-Type]: expected \
             `[u8; L]`, found `[u8; 7]`\n1 tests (1 doc): 0 passed, 1 failed\n"
        )
    );
}

/// A doc test shows the files its block imports by their paths from the block's entry, as
/// `weir run main.weir` there does, so a footer holding an imported file's diagnostic passes
/// from the file's directory, from its parent and by an absolute path alike.
#[test]
fn doc_test_footer_naming_an_import_is_the_same_from_any_directory() {
    let dir = Scratch::new("doc-footer-cwd");
    let warn = "pub fn fine() -> Int {\n    let unused = 3;\n    1\n}\n";
    let src = "/// Calls `fine`, whose module warns:\n\
               ///\n\
               /// ```weir\n\
               /// use warn::{fine};\n\
               ///\n\
               /// fn main() -> Int {\n\
               ///     fine()\n\
               /// }\n\
               ///\n\
               /// //> warning[S-UnusedVar]: unused variable `unused`; if that is meant, write `_unused`\n\
               /// //>  --> warn.weir:2:9\n\
               /// //>   |\n\
               /// //> 2 |     let unused = 3;\n\
               /// //>   |         ^^^^^^\n\
               /// //> help: write `_unused`\n\
               /// //>   |\n\
               /// //> 2 |     let _unused = 3;\n\
               /// //>   |         +\n\
               /// //>\n\
               /// //> outcome: value 1\n\
               /// //> trace:\n\
               /// ```\n\
               pub fn g() {}\n";
    let sub = dir.join("pkgless");
    std::fs::create_dir_all(&sub).expect("make the directory");
    std::fs::write(sub.join("warn.weir"), warn).expect("write warn");
    std::fs::write(sub.join("fw.weir"), src).expect("write program");
    let absolute = sub.join("fw.weir").to_string_lossy().into_owned();
    for (cwd, file) in [
        (sub.clone(), "fw.weir"),
        (dir.path().to_path_buf(), "pkgless/fw.weir"),
        (dir.path().to_path_buf(), absolute.as_str()),
    ] {
        let (code, out, err) = weir_in(&cwd, &["test", file]);
        assert_eq!(code, 0, "{file}: {out}{err}");
        assert!(
            out.ends_with("1 tests (1 doc): 1 passed, 0 failed\n"),
            "{file}: {out}"
        );
    }
}

/// A closure handed for a generic `F: Fn`, writing through its capture `w` and reading a capture
/// borrowed through `w`, is refused naming the `&mut w` its literal takes and saying what to
/// write, with a note at the literal (decision 13710). The corpus pins only (rule, line).
#[test]
fn closure_capture_pair_refusal_says_what_to_write() {
    let src = include_str!("surface/reject/R-surface-closure-capture-pair.weir");
    let (code, _, err) = run("pair.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("taken through the `&mut` that `w` holds, which `&mut w` ended"),
        "{err}"
    );
    assert!(err.contains("inside the closure's body"), "{err}");
    assert!(
        err.contains("pair.weir:10:9: note: `&mut w` is taken here"),
        "{err}"
    );
}

/// The same refusal on a struct written by hand names no closure: the `&mut w` the literal
/// takes is handed to code that may write through it, and the reversed pair's `&w` is a shared
/// borrow beside the `&mut` taken through `w` (decisions 13710, 13714).
#[test]
fn holder_pair_refusal_names_no_closure() {
    let src = include_str!("corpus/reject/R-loan-mut-of-holder-handed.w");
    let (code, _, err) = run("handed.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "which `&mut w` ended: code `&mut w` is handed to may write through that `&mut`"
        ),
        "{err}"
    );
    assert!(!err.contains("closure"), "{err}");
    let src = include_str!("corpus/reject/R-loan-mut-pair-shared-holder.w");
    let (code, _, err) = run("reversed.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("taken through the `&mut` that `w` holds, which the shared borrow `&w` ended"),
        "{err}"
    );
    assert!(
        err.contains(
            "`&w` reaches what `&mut (*w).x` lends; take `&w` after the last use of `&mut (*w).x`"
        ),
        "{err}"
    );
    assert!(!err.contains("closure"), "{err}");
    // A loan of what the held `&mut` points to, not taken through it.
    let src = include_str!("corpus/reject/R-loan-param-mut-elem-write.w");
    let (code, _, err) = run("elem.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "of what the `&mut` that `r` holds points to, which the shared borrow `&r` ended"
        ),
        "{err}"
    );
    // A local holding the ended loan names a use of it to move the shared borrow past.
    assert!(
        err.contains("take `&r` after the last use of `e`, or read through `e`"),
        "{err}"
    );
    // The shared half on a closure's capture names the closure, and no holder of `&w`.
    let src = include_str!("surface/reject/R-surface-closure-capture-pair-reversed.weir");
    let (code, _, err) = run("reversed.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("which the shared borrow `&*w` ended: the closure reads `*w` wherever it is handed on; take the borrow inside the closure's body"),
        "{err}"
    );
    assert!(!err.contains("beside"), "{err}");
}

/// A `with` of an executor whose body has a value lowers its body twice, but one inside it is
/// not lowered twice more for each around it: at this depth that was 2^24 times, past any limit.
#[test]
fn nested_executors_with_values_check_in_time() {
    let mut body = "1".to_string();
    for _ in 0..24 {
        body = format!("with Pool(slots(), 1, atomic(false)) {{ {body} }}");
    }
    let src = format!(
        "use std::task::{{Pool}};\n\
         fn main() -> Int with Alloc, Panic, Reactor, Sys, Threads {{ {body} }}\n"
    );
    let (code, _, err) = run("nested.weir", &src, &["check", "--format", "short"]);
    assert_eq!(code, 0, "{err}");
}

/// A generic callee that writes nothing through an `&mut` it may hand back is named as handing
/// it back, not as writing through it; a monomorphic wrapper of it writes through it
/// (decision 13705), and so does one handing its `T` to a function parameter of its own.
#[test]
fn handed_back_refusal_names_the_hand_back() {
    let src = include_str!("corpus/reject/R-loan-mut-generic-id-handed.w");
    let (code, _, err) = run("id.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains(
            "ended by the call of `id`, which may hand back argument 1 to be written through"
        ),
        "{err}"
    );
    let src = include_str!("corpus/reject/R-loan-mut-generic-wrapper.w");
    let (code, _, err) = run("wrapper.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("ended by the call of `g`, which writes through argument 1"),
        "{err}"
    );
    let src = include_str!("cli/handed-back-seen-param.w");
    let (code, _, err) = run("seen.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        err.contains("ended by the call of `via`, which writes through argument 1"),
        "{err}"
    );
}
