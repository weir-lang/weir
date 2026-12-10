//! `weir build -g` (docs/commands.md): the line table names Weir lines wherever LLVM inlines
//! Weir code, into C `main` and a step function's direct step too, each of which is an
//! artificial subprogram at the line of the function it calls, and binutils reads the table.

use std::path::Path;
use std::process::{Command, Output};

use weir::native::{self, BuildOpts, DebugInfo, EmitOpts, LocKind, Locations, OptLevel};

use super::common::{OutputWithin, Scratch, TOOL_LIMIT, skip_or_fail};
use super::{O2, analysis, file_analysis, optimised, typed};

/// One hot function, called once from `main`, which `-O` inlines into C `main` whole.
const PRIMES: &str = "\
fn primes(n: u64) -> u64 with Panic {
    let count: u64 = 0;
    for k in 2..n {
        let prime = true;
        let d: u64 = 2;
        while d * d <= k {
            if k % d == 0 {
                prime = false;
                break
            };
            d += 1
        }
        if prime { count += 1 }
    }
    count
}

fn main() -> u64 with Panic {
    primes(20000)
}
";

/// The line of `PRIMES`'s hot loop holding the division.
const HOT: u32 = 7;

/// The line of `main`'s body in `PRIMES`, its entry's first recorded position.
const ENTRY: u32 = 19;

/// `an`'s IR with line tables, as `weir build -O -g` emits it.
fn located_ir(an: &weir::Analysis) -> String {
    let opts = EmitOpts {
        locations: Some(Locations {
            sources: an.sources(),
            kind: LocKind::LineTables,
            opt: OptLevel::O2,
        }),
        ..EmitOpts::new(an.sources())
    };
    native::emit_llvm(&typed(an), opts)
        .expect("inside the slice")
        .ir
}

/// Every function of `ir` that calls a Weir function (`@w.…`) is a subprogram (its `define`
/// carries `!dbg`), and each such call has a location: without the subprogram LLVM drops the
/// lines of what it inlines there.
fn assert_callers_located(ir: &str) {
    for def in ir.split("\ndefine ").skip(1) {
        let body = &def[..def.find("\n}").expect("a function ends")];
        let head = body.lines().next().expect("a header");
        for call in (body.lines()).filter(|l| l.contains("call ") && l.contains(" @w.")) {
            assert!(head.contains(" !dbg !"), "no subprogram: define {head}");
            assert!(call.contains(", !dbg !"), "no location: {call}");
        }
    }
}

/// The opt-out for a host without `llvm-dwarfdump` or any `addr2line`, which the binary's part
/// of `inlined_into_main_keeps_its_lines` runs (docs/process.md §8 item 5).
const ALLOW_NO_DWARF_TOOLS: &str = "WEIR_ALLOW_NO_DWARF_TOOLS";

/// `tool args…`'s output, or `None` when the host has no `tool`.
fn tool(tool: &str, args: &[&str]) -> Option<Output> {
    let out = Command::new(tool).args(args).output_within(TOOL_LIMIT);
    match out {
        Ok(out) => Some(out),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => panic!("{tool}: {e}"),
    }
}

/// The first of `names` that runs on this host. An LLVM tool (`llvm-…`) is looked up beside the
/// suite's clang (`native::clang()`): in clang's own directory (`-print-prog-name`), as
/// `<name>-<N>` for a clang named `clang-<N>` (apt.llvm.org's packages), then as `<name>`;
/// another name only as itself. `None`, after `skip_or_fail` under [`ALLOW_NO_DWARF_TOOLS`],
/// when none runs.
fn find_tool(names: &[&str]) -> Option<String> {
    let clang = native::clang();
    let version = (Path::new(&clang).file_name())
        .and_then(|f| f.to_str()?.strip_prefix("clang-"))
        .filter(|n| n.bytes().all(|b| b.is_ascii_digit()));
    let mut tried = Vec::new();
    for name in names {
        if name.starts_with("llvm-") {
            let beside = tool(&clang, &[&format!("-print-prog-name={name}")])
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
                .filter(|p| p.contains('/'));
            tried.extend(beside);
            tried.extend(version.map(|n| format!("{name}-{n}")));
        }
        tried.push(name.to_string());
    }
    let found =
        (tried.iter()).find(|t| tool(t, &["--version"]).is_some_and(|o| o.status.success()));
    if found.is_none() {
        let missing = format!("none of {tried:?} runs on this host");
        skip_or_fail(ALLOW_NO_DWARF_TOOLS, &missing);
    }
    found.cloned()
}

/// A hot function inlined into C `main` keeps its lines at `-O -g` (`Meta::wrapper`): the
/// optimised IR has it inlined into a `main` that is a subprogram, under an inlined-at chain,
/// and the Weir unit is DWARF 4 (binutils 2.47's `addr2line` reports a DWARF 5 table of one
/// file 0 as "mangled", decision 12526). The binary's line table names `primes.weir` and the
/// hot loop's line, `addr2line` (binutils', else LLVM's) resolves that row's address with
/// nothing on stderr, and `llvm-dwarfdump --verify` passes the program's object. Not the linked
/// binary: there the runtime's units fail it whatever the program, with the ranges of functions
/// the link's `--gc-sections` dropped at address 0 and string offsets into merged strings. A
/// host without `llvm-dwarfdump` or an `addr2line` fails, naming [`ALLOW_NO_DWARF_TOOLS`].
#[test]
fn inlined_into_main_keeps_its_lines() {
    let an = file_analysis(Path::new("primes.weir"), PRIMES);
    let ir = located_ir(&an);
    assert_callers_located(&ir);
    assert!(
        ir.contains("!{i32 7, !\"Dwarf Version\", i32 4}"),
        "the Weir unit is DWARF 4:\n{ir}"
    );
    // C `main` is an artificial subprogram at the line of the entry it calls: `main`'s body.
    let sub = |pick: &dyn Fn(&str) -> bool| -> String {
        let id = (ir.lines())
            .find(|l| l.starts_with("define ") && pick(l))
            .and_then(|l| Some(l.split(" !dbg !").nth(1)?.split(' ').next()?.to_string()))
            .unwrap_or_else(|| panic!("no such subprogram:\n{ir}"));
        let node = format!("!{id} = distinct !DISubprogram(");
        (ir.lines())
            .find(|l| l.starts_with(&node))
            .unwrap_or_else(|| panic!("no {node}"))
            .to_string()
    };
    let c_main = sub(&|l| l.contains(" @main("));
    let entry = sub(&|l| l.contains(" @w.fn_main."));
    let line =
        |s: &str| -> Option<u32> { s.split("line: ").nth(1)?.split(',').next()?.parse().ok() };
    assert!(
        c_main.contains("flags: DIFlagArtificial")
            && line(&c_main) == Some(ENTRY)
            && line(&entry) == Some(ENTRY),
        "{c_main}\n{entry}"
    );
    let opt = optimised(&ir);
    let defines: Vec<&str> = (opt.lines()).filter(|l| l.starts_with("define ")).collect();
    assert!(
        !defines.iter().any(|d| d.contains("fn_primes")),
        "`primes` should be inlined: {defines:?}"
    );
    let main = (defines.iter())
        .find(|d| d.contains(" @main("))
        .expect("C main");
    assert!(main.contains(" !dbg !"), "{main}");
    let hot = format!("!DILocation(line: {HOT},");
    assert!(
        (opt.lines()).any(|l| l.contains(&hot) && l.contains("inlinedAt: !")),
        "no inlined location at line {HOT}:\n{opt}"
    );

    let dir = Scratch::new("debug-lines");
    let bin = dir.join("primes");
    let opts = BuildOpts {
        debug: DebugInfo::LineTables,
        ..O2
    };
    native::compile_llvm(&ir, &bin, opts).expect("compile");
    let bin = bin.to_str().expect("a UTF-8 path");
    let Some(dwarfdump) = find_tool(&["llvm-dwarfdump"]) else {
        return;
    };
    let dump = tool(&dwarfdump, &["--debug-line", bin]).expect("llvm-dwarfdump");
    assert!(dump.status.success(), "{dump:?}");
    let dump = String::from_utf8(dump.stdout).expect("UTF-8");
    let unit = (dump.split("debug_line["))
        .find(|u| u.contains("name: \"primes.weir\""))
        .unwrap_or_else(|| panic!("no unit names primes.weir:\n{dump}"));
    let addr = (unit.lines())
        .find_map(|l| {
            let mut cols = l.split_whitespace();
            let addr = cols.next()?.strip_prefix("0x")?;
            (cols.next()?.parse() == Ok(HOT)).then(|| format!("0x{addr}"))
        })
        .unwrap_or_else(|| panic!("no row at line {HOT}:\n{unit}"));
    let ll = dir.join("primes.ll");
    let obj = dir.join("primes.o");
    std::fs::write(&ll, &ir).expect("write the IR");
    let compiled = (Command::new(native::clang()))
        .args(["-O2", "-gline-tables-only", "-Wno-override-module", "-c"])
        .arg(&ll)
        .arg("-o")
        .arg(&obj)
        .output_within(TOOL_LIMIT)
        .expect("clang");
    assert!(compiled.status.success(), "{compiled:?}");
    let obj = obj.to_str().expect("a UTF-8 path");
    let verify = tool(&dwarfdump, &["--verify", obj]).expect("llvm-dwarfdump");
    assert!(verify.status.success(), "{verify:?}");

    let Some(a2l) = find_tool(&["addr2line", "llvm-addr2line"]) else {
        return;
    };
    let out = tool(&a2l, &["-e", bin, &addr]).expect("addr2line");
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        out.status.success() && stderr.is_empty() && stdout.contains(&format!("primes.weir:{HOT}")),
        "{a2l} -e <bin> {addr}: {stdout}{stderr}"
    );
}

/// A step function's direct step (`mir::Direct`), which calls the step function, is a
/// subprogram too, as is C `main`, and clang accepts the module's debug metadata.
#[test]
fn direct_steps_are_subprograms() {
    let src = r#"
effect Yield { linear op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int, mut q: Queue[Unit, linear]) for Yield {
    linear yield_(v: Int) cont k { self.n = self.n +% v; push(self.q, k); let j = pop(self.q); resume j(()) }
    tail total() { self.n }
    finally { drop_empty(self.q) }
}
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn main[a: Alloc]() -> Int { with s = Sum(0, queue()) { even[s, a](4); s.total() } }
"#;
    let ir = located_ir(&analysis(src));
    let direct = (ir.lines())
        .filter(|l| l.starts_with("define internal i8 @w.") && l.contains(".direct("))
        .collect::<Vec<_>>();
    assert!(!direct.is_empty(), "no direct step:\n{ir}");
    for d in direct {
        assert!(d.contains(" !dbg !"), "{d}");
    }
    assert_callers_located(&ir);
    optimised(&ir);
}
