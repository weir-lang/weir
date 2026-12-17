use std::sync::LazyLock;

use super::*;
use crate::Analysis;
use crate::interp::{Host, Snapshot};
use crate::surface::{LoadOptions, NoFiles, Partial, StdLoad};

/// `weir test`'s load of a program.
const OPTS: LoadOptions = LoadOptions {
    headers: false,
    library: false,
    std: StdLoad::Reached,
    partial: Partial::Dropped,
};

/// A program whose tests `ta` and `tb` reach `a` and `b`; `a` reads `K`, runs under handler
/// `H` and builds a `P`; `tc` takes `Env` and `td` the root's `Sys`, which reads files.
const BASE: &str = "\
use std::fs::{Blocking, cwd};
use std::env::{arg};
effect E { fn get() -> Int; }
handler H for E { fn get() { 1 } }
struct P { x: Int }
const K: Int = 2;
fn a() -> Int { let p = P { x: K }; with H { get() +% p.x } }
fn b() -> Int { 3 }
fn main() -> Int { a() +% b() }
#[test]
fn ta() { let _ = a(); }
#[test]
fn tb() { let _ = b(); }
#[test]
fn tc() with Env, Alloc { let _ = arg(0); }
#[test]
fn td() with Sys, Alloc { with Blocking { if let Ok(d) = cwd() { let _ = d.read_all(b\"n\"); } } }
";

/// The host a `weir test` run is given, with variable `HOME` at `home`.
fn host(home: &str) -> Host {
    Host {
        vars: vec![(b"HOME".to_vec(), home.as_bytes().to_vec())],
        program: b"t.weir".to_vec(),
        cwd: PathBuf::from("/w"),
        dirs: Vec::new(),
        overlay: Some(Snapshot::default()),
    }
}

/// Two `weir test` hosts told apart by a variable, and one reached itself, as `weir run` is.
static AT_A: LazyLock<Host> = LazyLock::new(|| host("/a"));
static AT_B: LazyLock<Host> = LazyLock::new(|| host("/b"));
static REACHED: LazyLock<Host> = LazyLock::new(Host::default);

/// The keys of `tests` in program `src`, run within `limits` (`None` where not kept).
fn keys(src: &str, limits: Limits, tests: &[&str]) -> Vec<Option<String>> {
    let an = Analysis::load("t.weir", src, &NoFiles, OPTS);
    let idx = an.accepted().expect("accepted");
    let memo = Memo::new_in(&idx, limits, None, b"bin", PathBuf::new(), 0).expect("a memo");
    (tests.iter())
        .map(|t| memo.key(t, &CoinPath::default()).map(|k| k.0))
        .collect()
}

/// A test's key moves with an edit of what its run reaches (a function, a `const`'s value, a
/// handler's clause, a struct) and with nothing else.
#[test]
fn a_test_s_key_moves_with_its_reach_alone() {
    let lim = Limits::DEFAULT;
    let tests = ["ta", "tb"];
    let base = keys(BASE, lim, &tests);
    assert!(base.iter().all(Option::is_some), "{base:?}");
    assert_eq!(
        keys(BASE, lim, &tests),
        base,
        "a key is a function of the program"
    );
    for (from, to, moved) in [
        ("fn b() -> Int { 3 }", "fn b() -> Int { 4 }", [false, true]),
        ("const K: Int = 2;", "const K: Int = 5;", [true, false]),
        ("fn get() { 1 }", "fn get() { 7 }", [true, false]),
        (
            "struct P { x: Int }",
            "struct P { x: Int, }\n",
            [true, false],
        ),
        (
            "{ let _ = b(); }",
            "{ let _ = b(); let _ = 1; }",
            [false, true],
        ),
    ] {
        let src = BASE.replacen(from, to, 1);
        assert_ne!(src, BASE, "{from}");
        let now = keys(&src, lim, &tests);
        let changed: Vec<bool> = now.iter().zip(&base).map(|(n, b)| n != b).collect();
        assert_eq!(changed, moved, "{from} -> {to}");
    }
}

/// The run's limits and first choices are in every key; the host's variables only in that of a
/// test given `Env`; a test given the host's `Reactor` is not kept, one in the simulated world
/// is.
#[test]
fn limits_choices_and_the_host_a_test_reads_are_in_its_key() {
    let tests = ["tb", "tc", "td"];
    let sim = keys(BASE, Limits::DEFAULT, &tests);
    assert!(sim.iter().all(Option::is_some), "{sim:?}");
    let fuel = Limits {
        fuel: 7,
        ..Limits::DEFAULT
    };
    assert!(
        (keys(BASE, fuel, &tests).iter().zip(&sim)).all(|(a, b)| a != b),
        "fuel"
    );
    let at = |h: &'static Host| Limits {
        world: Some(h),
        ..Limits::DEFAULT
    };
    let one = keys(BASE, at(&AT_A), &tests);
    let two = keys(BASE, at(&AT_B), &tests);
    assert!(one[0].is_some() && one[1].is_some(), "{one:?}");
    assert_eq!(one[0], two[0], "`tb` reads no variable");
    assert_ne!(one[1], two[1], "`tc` reads them");
    assert_eq!(
        (one[2].as_ref(), two[2].as_ref()),
        (None, None),
        "`td` reads files"
    );
    let an = Analysis::load("t.weir", BASE, &NoFiles, OPTS);
    let idx = an.accepted().expect("accepted");
    let memo =
        Memo::new_in(&idx, Limits::DEFAULT, None, b"bin", PathBuf::new(), 0).expect("a memo");
    let path = CoinPath {
        coins: vec![true],
        pauses: Vec::new(),
    };
    assert_ne!(
        memo.key("tb", &path).map(|k| k.0),
        memo.key("tb", &CoinPath::default()).map(|k| k.0),
        "the first choices"
    );
    let reached = at(&REACHED);
    assert!(
        Memo::new_in(&idx, reached, None, b"bin", PathBuf::new(), 0).is_none(),
        "a host reached itself, as `weir run` reaches it, keeps nothing"
    );
}

/// A copied body keeps its base's node identities, not the copy's declaration identity.
#[test]
fn a_copied_body_reads_its_original_expression_facts() {
    let an = Analysis::load("t.weir", BASE, &NoFiles, OPTS);
    let prog = an.program().expect("elaborated");
    let a = prog.fns.iter().find(|f| f.name == "a").unwrap();
    let mut copy = a.clone();
    copy.span.item = ItemId(prog.items.len() as u32);
    assert_eq!(
        expr_items(ItemRef::Fn(&copy)),
        [copy.span.item, a.span.item]
    );
}

/// A memo keyed to a load keeps its tests' reach digests in a summary when it is dropped; a
/// memo of the same load reads them back, a memo of another load computes its own. A torn or
/// other-key summary is none.
#[test]
fn a_load_s_summary_reads_back_under_that_load_alone() {
    let tmp = super::super::Scratch::in_temp(checks::SCRATCH).expect("scratch");
    let an = Analysis::load("t.weir", BASE, &NoFiles, OPTS);
    let idx = an.accepted().expect("accepted");
    let dir = tmp.path().to_path_buf();
    let memo = |load: u8| {
        let load = Some(format!("{load:064x}"));
        Memo::new_in(&idx, Limits::DEFAULT, load, b"bin", dir.clone(), 0).expect("memo")
    };
    let first = memo(1);
    assert!(first.summary.borrow().is_empty());
    let keys = ["ta", "tc"].map(|t| first.key(t, &CoinPath::default()).map(|k| k.0));
    drop(first);
    let again = memo(1);
    assert_eq!(again.summary.borrow().len(), 2, "read back");
    let read = ["ta", "tc"].map(|t| again.key(t, &CoinPath::default()).map(|k| k.0));
    assert_eq!(read, keys);
    assert!(memo(2).summary.borrow().is_empty(), "another load");
    let tests = again.summary.borrow().clone();
    let k = format!("{:064x}", 3);
    let bytes = encode_summary(&k, &tests);
    assert_eq!(decode_summary(&bytes, &k), Some(tests));
    assert_eq!(decode_summary(&bytes[1..], &k), None);
    assert_eq!(decode_summary(&bytes, &format!("{:064x}", 4)), None);
}

/// A pass reads back under its key alone; another end with its text only under the load it
/// was kept under; a torn, altered or other-key entry, and a failure with no load, are misses.
#[test]
fn entries_read_back_under_their_key_and_load() {
    let key = TestKey(format!("{:064x}", 7));
    let other = TestKey(format!("{:064x}", 8));
    let load = format!("{:064x}", 1);
    let pass = encode(&key, End::Passed, None, "ignored").expect("a pass");
    let kept = Kept {
        end: End::Passed,
        text: String::new(),
    };
    assert_eq!(decode(&pass, &key, None), Some(kept.clone()));
    assert_eq!(decode(&pass, &key, Some(&load)), Some(kept));
    assert_eq!(decode(&pass, &other, None), None);
    assert_eq!(decode(&pass[..pass.len() - 1], &key, None), None);
    let mut flipped = pass.clone();
    flipped[MAGIC.len() + 4] ^= 1;
    assert_eq!(decode(&flipped, &key, None), None);
    assert_eq!(encode(&key, End::Failed, None, "x"), None);
    let fail = encode(&key, End::Violation, Some(&load), "outcome: x\ntrace: ").expect("kept");
    assert_eq!(
        decode(&fail, &key, Some(&load)),
        Some(Kept {
            end: End::Violation,
            text: "outcome: x\ntrace: ".into()
        })
    );
    assert_eq!(decode(&fail, &key, Some(&format!("{:064x}", 2))), None);
    assert_eq!(decode(&fail, &key, None), None);
}

/// A kept run is read back from the cache directory.
#[test]
fn a_kept_run_reads_back_from_its_directory() {
    let tmp = super::super::Scratch::in_temp(checks::SCRATCH).expect("scratch");
    let an = Analysis::load("t.weir", BASE, &NoFiles, OPTS);
    let idx = an.accepted().expect("accepted");
    let dir = tmp.path().to_path_buf();
    let memo = Memo::new_in(&idx, Limits::DEFAULT, None, b"bin", dir, 0).expect("memo");
    let key = memo.key("ta", &CoinPath::default()).expect("kept");
    assert_eq!(memo.kept(&key), None);
    memo.keep(&key, End::Failed, "no load: not kept");
    assert_eq!(memo.kept(&key), None);
    memo.keep(&key, End::Passed, "");
    assert_eq!(memo.kept(&key).map(|k| k.end), Some(End::Passed));
}
