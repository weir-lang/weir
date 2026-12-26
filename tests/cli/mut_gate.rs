//! What the round gate's last surviving interpreter mutants changed only in what `weir` prints,
//! what it costs in fuel, or what it does with the host's files and input (`just deep c44e5395`,
//! the survivors of `src/interp/{files,place,race,raw,slots}.rs`): trace-step object numbers,
//! a copy's and a whole read's fuel, the scalar destroy loop's, `weir run`'s standard input, the
//! environment, the host's `open` and `close` errors, the disk lines under a crash's or a failed
//! sync's draw and the tasks waiting at a deadlock; and the `noalias` monitor's message and the
//! end of its activations (round r7820); and the paths `weir explore` takes around a nested
//! allocator run (round r10335). A module of tests/cli.rs, which the mutation pass runs.

use super::run;

/// `weir run --trace-steps` numbers each object by its serial (`o0`, then `o2` after a box's
/// struct and the `G` its glue's `self` names), and a box of a struct value is that struct's
/// object, allocated as a `G`, not a `<cell>` holding one.
#[test]
fn trace_steps_number_objects_and_box_a_struct_value_as_itself() {
    let src = "struct G: destruct { x: Int } drop { event(\"drop\") }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] (G { x: 7 });
    let y = b.x;
    destroy b;
    let c = G { x: 1 };
    destroy c;
    y
}
";
    let (code, out, err) = run("box.w", src, &["run", "--trace-steps"]);
    assert_eq!(
        (code, out.as_str()),
        (0, "outcome: value 7\ntrace: drop, drop\n"),
        "{err}"
    );
    // A step line: its number, its point, then the step.
    let steps: Vec<String> = (err.lines())
        .map(|l| l.split_whitespace().skip(2).collect::<Vec<_>>().join(" "))
        .filter(|l| l.starts_with("alloc o") || l.starts_with("destroy o"))
        .collect();
    assert_eq!(
        steps,
        ["alloc o0 G in r0", "destroy o0 G", "destroy o2 G"],
        "{err}"
    );
}

/// `weir run --trace-steps` ends a run that leaves heap allocations with `unfreed: n heap
/// allocations` (decision 4752), the native differential's free oracle, which the mutation
/// pass's suites do not run: the block a box given up sits on and two raw allocations given up
/// are counted, a destroyed box and a freed allocation are not, and a run that frees everything
/// prints no such line (decision 4819: the survivors of landing 825ad2c9).
#[test]
fn trace_steps_count_the_heap_allocations_a_run_leaves() {
    let unfreed = |name: &str, body: &str| {
        let src = format!(
            "struct G: forget {{ x: Int }}\nfn main[al: Alloc]() -> Int {{\n{body}    0\n}}\n"
        );
        let (code, out, err) = run(name, &src, &["run", "--trace-steps"]);
        assert_eq!(
            (code, out.as_str()),
            (0, "outcome: value 0\ntrace: \n"),
            "{err}"
        );
        let lines: Vec<&str> = (err.lines())
            .filter_map(|l| l.split_once("unfreed: ").map(|(_, n)| n))
            .collect();
        lines.concat()
    };
    let destroyed = "    let b = new[al] (G { x: 1 });\n    destroy b;\n";
    let freed =
        "    let p = alloc_raw<Int>[al](2usize);\n    unsafe { free_raw[al](p, 2usize) };\n";
    let kept = "    let c = new[al] (G { x: 2 });\n    forget c;\n";
    let raws = "    let q = alloc_raw<Int>[al](2usize);\n    let r = alloc_raw<Int>[al](2usize);\n    forget q;\n    forget r;\n";
    assert_eq!(unfreed("freed.w", &format!("{destroyed}{freed}")), "");
    assert_eq!(unfreed("box.w", kept), "1 heap allocations");
    // Each raw allocation and the root block it is carved from.
    assert_eq!(unfreed("raws.w", raws), "4 heap allocations");
    assert_eq!(
        unfreed("all.w", &format!("{destroyed}{kept}{freed}{raws}")),
        "5 heap allocations"
    );
}
