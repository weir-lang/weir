//! A pool that moves (decision 14514): native code finds a region's pool in one cell per
//! function, a moved pool written back into it, so a handle made before a move reads the pool
//! after it grows, as the interpreter does. Each `tests/native/pool_moves/*.w` is one shape:
//! the differential at -O0 and -O2, except `rejected-*` (the checker refuses it, so no native
//! code meets it) and `outside-*` (`weir build` refuses it, a closure made outside a `with`
//! body reading a pool the body moves).

use std::path::Path;

use super::common::{case_files, par_map};
use super::{Bin, Device, Diff, O0, differential, emit_ir, file_analysis};

/// How `weir build` names a pool a closure made outside a `with` body reads.
const OUTSIDE_READS: &str = " a pool that a closure made outside the body reads";

#[test]
fn pool_moves_run_as_interpreted() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = case_files(root, "tests/native/pool_moves");
    assert!(files.len() >= 40, "the shapes are there: {}", files.len());
    let failures: Vec<String> = par_map(&files, |path| {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(path).expect("read case");
        let an = file_analysis(path, &src);
        match (differential(&name, &an), name.split('-').next()) {
            (Ok(Diff::Rejected), Some("rejected")) | (Ok(Diff::In(_)), _) => None,
            (Ok(Diff::Outside(o)), Some("outside"))
                if o.what.starts_with("a `with` body moving into ")
                    && o.what.ends_with(OUTSIDE_READS) =>
            {
                None
            }
            (d, _) => Some(format!("{name}: {d:?}")),
        }
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Makes a handle, reads it, makes another, destroys the pool.
const POISONED: &str = r#"struct N: forget copy { v: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 7 });
    let x = gen_get[pn](g).v;
    let h = gen_new(p, N { v: 1 });
    destroy p;
    x
}
"#;

/// `ir` with a call of `weir_rt_pool_moved` on the pool before (or `after`) its `nth` line
/// holding `at` followed by the pool's address and ending in `end`, as lowering would poison a
/// header it bound a region at by mistake.
fn poison(ir: &str, (at, end): (&str, &str), nth: usize, after: bool) -> String {
    let mut out = String::new();
    let mut seen = 0;
    for line in ir.lines() {
        let mut call = None;
        if let Some(i) = line.find(at).filter(|_| line.ends_with(end)) {
            seen += 1;
            if seen == nth {
                let rest = &line[i + at.len()..];
                let pool = &rest[..rest.find([',', ')']).expect("an operand")];
                call = Some(format!("  call void @weir_rt_pool_moved(ptr {pool})\n"));
            }
        }
        if !after && let Some(c) = &call {
            out.push_str(c);
        }
        out.push_str(line);
        out.push('\n');
        if after && let Some(c) = &call {
            out.push_str(c);
        }
    }
    assert!(seen >= nth, "`{at}` met {seen} times");
    if !out.contains("declare void @weir_rt_pool_moved(") {
        out.push_str("declare void @weir_rt_pool_moved(ptr)\n");
    }
    out
}

/// A header a move left behind is poisoned (`weir_rt_pool_moved`), once per relocation and
/// never where nothing moved: a handle checked through it halts "stale pool handle" at the
/// check, an allocation through it halts, and its release frees nothing (here, a header
/// poisoned on purpose after the pool's first or second allocation, or right after it is made).
#[test]
fn a_moved_pool_header_is_poisoned() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/pool_moves");
    let moved = |name: &str| {
        let src = std::fs::read_to_string(root.join(name)).expect("read case");
        let ir = emit_ir(&src);
        ir.matches("call void @weir_rt_pool_moved(").count()
    };
    assert_eq!(moved("closure-before-struct-literal.w"), 1);
    assert_eq!(moved("closure-before-with.w"), 1);
    assert_eq!(moved("call-return-branded.w"), 0);
    assert_eq!(moved("callee-owner-param-through-call.w"), 0);
    assert_eq!(moved("no-move.w"), 0);

    let ir = emit_ir(POISONED);
    let run = |ir: &str| {
        let out = Bin::compile(ir, O0).run(Device::Sim, &[]);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr);
        let ok = stderr.is_empty() && !stdout.is_empty();
        assert!(ok, "{stdout}{stderr}{:?}\n{ir}", out.status);
        stdout
    };
    assert_eq!(run(&ir), "outcome: value 7\ntrace: \n");
    // The second generation check (its load of the pool's `len`) is `gen_get`'s, the first
    // `gen_new`'s own write.
    let len = ("getelementptr inbounds %WeirPool, ptr ", ", i32 0, i32 1");
    let checked = run(&poison(&ir, len, 2, false));
    assert!(
        checked.starts_with("outcome: halt \"stale pool handle\" at 5:"),
        "{checked}"
    );
    let allocated = run(&poison(&ir, ("@weir_rt_pool_init(ptr ", ""), 1, true));
    assert!(
        allocated.starts_with("outcome: halt \"stale pool handle\""),
        "{allocated}"
    );
    let released = run(&poison(&ir, ("@weir_rt_pool_destroy(ptr ", ""), 1, false));
    assert_eq!(released, "outcome: value 7\ntrace: \n");
}
