//! Linked externs (W-Link): native code calls the C symbol an extern links, the interpreter runs
//! its model, and the two print the same (research/ffi.md §6 E2's shape).

use std::process::Command;

use super::RtFlags;
use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};

/// libc's `strlen` (a multi-byte and a tab-holding literal), `abs` at `-i32::MAX`, `labs`,
/// `toupper`, `strncmp`'s sign, `bcmp` over two `Array[2] i64`, `bzero` (a `void` result) and
/// libm's `fabs`, at -O0 and -O2, against their models in the interpreter.
#[test]
fn link_differential() {
    super::all_in_slice(&[("link.w", include_str!("link.w"))]);
}

/// A linked extern is one `declare` of its symbol and a direct `call`; its model is not
/// compiled. `bzero` is declared and called `void`.
#[test]
fn linked_extern_is_a_declared_direct_call() {
    let ir = super::emit_ir(include_str!("link.w"));
    for line in [
        "declare i64 @strlen(ptr) nounwind",
        "declare i32 @abs(i32) nounwind",
        "declare void @bzero(ptr, i64) nounwind",
        "declare double @fabs(double) nounwind",
    ] {
        assert_eq!(ir.matches(line).count(), 1, "{line} in:\n{ir}");
    }
    assert!(ir.contains("call i64 @strlen(ptr "), "{ir}");
    assert!(ir.contains("  call void @bzero(ptr "), "{ir}");
    assert!(!ir.contains("ext.c_"), "a model was compiled:\n{ir}");
}

/// A view crosses to C as two arguments, its address and length; an `Option` of a pointer as
/// the pointer or null, selected on its tag; a nullable result back into `Option` by a test
/// for null (W-Link clauses 4–5, `A-link-views`).
#[test]
fn views_and_nullable_pointers_cross_as_c_passes_them() {
    let ir = super::emit_ir(include_str!("../corpus/accept/A-link-views.w"));
    for line in [
        "declare i64 @strnlen(ptr, i64) nounwind",
        "declare i64 @wcsnlen(ptr, i64) nounwind",
        "declare ptr @memchr(ptr, i32, i64) nounwind",
        "declare i64 @strtol(ptr, ptr, i32) nounwind",
    ] {
        assert_eq!(ir.matches(line).count(), 1, "{line} in:\n{ir}");
    }
    assert!(ir.contains("call i64 @strnlen(ptr "), "{ir}");
    assert!(
        ir.contains(", ptr null"),
        "no null selected for `None`:\n{ir}"
    );
    assert!(
        ir.contains("icmp eq ptr "),
        "no null test of `memchr`'s result:\n{ir}"
    );
}

/// An `Option` of a borrow crosses as the pointer it is (its null niche, decision 12002):
/// `strtol`'s end pointer as `Some(&mut e)`, which C writes through, and as `None`, at -O0 and
/// -O2 against the model; the argument is the value's own word, with no tag to `select` on.
#[test]
fn some_borrow_crosses_as_its_pointer() {
    let ir = super::all_in_slice(&[("link_borrow.w", include_str!("link_borrow.w"))])
        .swap_remove(0)
        .ir;
    assert!(ir.contains("call i64 @strtol(ptr "), "{ir}");
    assert!(
        !ir.contains("select i1"),
        "a tag selected at the call:\n{ir}"
    );
}

/// `weir build --link-lib weirffi` links a static library found through `LIBRARY_PATH`, whose
/// functions take and return 8- and 16-bit integers, a `_Bool` and a `double`: each argument
/// declared with C's extension (`signext`, `zeroext`), each result too where the callee extends it
/// (not AArch64 Linux, whose `low8`s return a truncated `u32` with its upper bits as they were),
/// and the binary prints what `weir run` prints of the models.
#[test]
fn link_lib_links_a_library_with_narrow_integers() {
    let dir = Scratch::new("link-lib");
    let c = dir.join("weirffi.c");
    std::fs::write(
        &c,
        "#include <stdbool.h>\n#include <stdint.h>\n\
         int16_t weirffi_neg16(int16_t x) { return (int16_t)-x; }\n\
         uint8_t weirffi_inc8(uint8_t x) { return (uint8_t)(x + 1); }\n\
         bool weirffi_neg8(int8_t x) { return x < 0; }\n\
         double weirffi_twice(double x) { return x + x; }\n\
         uint8_t weirffi_low8(uint32_t x) { return (uint8_t)x; }\n\
         int8_t weirffi_low8s(uint32_t x) { return (int8_t)x; }\n",
    )
    .expect("write the library");
    let obj = dir.join("weirffi.o");
    let cc = Command::new(weir::native::clang())
        .args(["-c", "-O2", "-o"])
        .arg(&obj)
        .arg(&c)
        .output_within(TOOL_LIMIT)
        .expect("clang");
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let ar = Command::new("ar")
        .arg("rcs")
        .arg(dir.join("libweirffi.a"))
        .arg(&obj)
        .output_within(TOOL_LIMIT)
        .expect("ar");
    assert!(
        ar.status.success(),
        "{}",
        String::from_utf8_lossy(&ar.stderr)
    );
    let src = dir.join("narrow.w");
    std::fs::write(
        &src,
        "extern \"C\" fn neg16(x: i16) -> i16 with {} link \"weirffi_neg16\" { 0i16 -% x }\n\
         extern \"C\" fn inc8(x: u8) -> u8 with {} link \"weirffi_inc8\" { x +% 1u8 }\n\
         extern \"C\" fn neg8(x: i8) -> Bool with {} link \"weirffi_neg8\" { x < 0i8 }\n\
         extern \"C\" fn twice(x: f64) -> f64 with {} link \"weirffi_twice\" { fadd(x, x) }\n\
         extern \"C\" fn low8(x: u32) -> u8 with {} link \"weirffi_low8\" { wrap<u32, u8>(x) }\n\
         extern \"C\" fn low8s(x: u32) -> i8 with {} link \"weirffi_low8s\" { wrap<u32, i8>(x) }\n\
         fn main() -> Int {\n\
         \x20   let a = from<i16, Int>(neg16(0i16 -% 300i16)) +% from<i16, Int>(neg16(7i16));\n\
         \x20   let b = from<u8, Int>(inc8(255u8)) +% from<u8, Int>(inc8(200u8));\n\
         \x20   let c = if neg8(0i8 -% 127i8 -% 1i8) { 1000 } else { 0 };\n\
         \x20   let e = if neg8(127i8) { 1 } else { 0 };\n\
         \x20   let d = if twice(1.5) == 3.0 { 10000 } else { 0 };\n\
         \x20   let f = from<u8, Int>(low8(511u32)) *% 100000 +% from<i8, Int>(low8s(384u32));\n\
         \x20   a +% b +% c +% d +% e +% f\n\
         }\n",
    )
    .expect("write the program");
    let weir = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .env("LIBRARY_PATH", dir.join(""))
            .args(args)
            .arg(&src)
            .output_within(TOOL_LIMIT)
            .expect("weir");
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let model = weir(&["run"]);
    assert_eq!(model, "outcome: value 25511366\ntrace: \n");
    let ir = weir(&["build", "--emit-llvm"]);
    let ext = |e: &'static str| {
        let aapcs64 = cfg!(all(target_arch = "aarch64", not(target_vendor = "apple")));
        if aapcs64 { "" } else { e }
    };
    for line in [
        format!(
            "declare {}i16 @weirffi_neg16(i16 signext) nounwind",
            ext("signext ")
        ),
        format!(
            "declare {}i8 @weirffi_inc8(i8 zeroext) nounwind",
            ext("zeroext ")
        ),
        format!(
            "declare {}i8 @weirffi_neg8(i8 signext) nounwind",
            ext("zeroext ")
        ),
        format!("declare {}i8 @weirffi_low8(i32) nounwind", ext("zeroext ")),
        format!("declare {}i8 @weirffi_low8s(i32) nounwind", ext("signext ")),
        "declare double @weirffi_twice(double) nounwind".to_string(),
    ] {
        assert!(ir.contains(&line), "{line} in:\n{ir}");
    }
    for opt in [&[][..], &["-O"]] {
        let bin = dir.join("narrow");
        let bin_s = bin.to_str().expect("a UTF-8 path");
        let args: Vec<&str> = ["build", "--link-lib", "weirffi"]
            .iter()
            .chain(opt)
            .chain(&["-o", bin_s])
            .copied()
            .collect();
        weir(&args);
        let run = Command::new(&bin)
            .rt(&["--report"])
            .output_within(RUN_LIMIT)
            .expect("run the binary");
        assert_eq!(String::from_utf8_lossy(&run.stdout), model, "{opt:?}");
    }
    let missing = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "-o"])
        .arg(dir.join("unlinked"))
        .arg(&src)
        .output_within(TOOL_LIMIT)
        .expect("weir build");
    assert_ne!(missing.status.code(), Some(0), "linked without the library");
}

/// A `--link-lib` library that calls libm links (decision 11711): GNU ld records libm
/// `--as-needed` only for references it has seen by `-lm`, so `-lm` comes after the program's
/// libraries. Checked for a static library and for a shared one linked without `-lm`, each
/// running `sin` and loading libm; a library linked only for its constructor still loads, and
/// that program loads no libm.
#[test]
fn link_lib_calling_libm_links() {
    let dir = Scratch::new("link-libm");
    let cc = |args: &[&str]| {
        let out = Command::new(weir::native::clang())
            .current_dir(dir.path())
            .args(args)
            .output_within(TOOL_LIMIT)
            .expect("clang");
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    std::fs::write(
        dir.join("mym.c"),
        "#include <math.h>\ndouble mym_sin(double x) { return sin(x); }\n",
    )
    .expect("write mym.c");
    std::fs::write(
        dir.join("ctor.c"),
        "#include <unistd.h>\n\
         __attribute__((constructor)) static void hi(void) { (void)write(2, \"ctor\\n\", 5); }\n",
    )
    .expect("write ctor.c");
    cc(&["-c", "-O2", "-o", "mym.o", "mym.c"]);
    let ar = Command::new("ar")
        .current_dir(dir.path())
        .args(["rcs", "libmym.a", "mym.o"])
        .output_within(TOOL_LIMIT)
        .expect("ar");
    assert!(
        ar.status.success(),
        "{}",
        String::from_utf8_lossy(&ar.stderr)
    );
    cc(&["-shared", "-fPIC", "-O2", "-o", "libmyms.so", "mym.c"]);
    cc(&["-shared", "-fPIC", "-O2", "-o", "libctor.so", "ctor.c"]);
    let sin = dir.join("mym.w");
    std::fs::write(
        &sin,
        "extern \"C\" fn mym_sin(x: f64) -> f64 with {} link \"mym_sin\" { x }\n\
         fn main() -> Int { if mym_sin(1.0) > 0.5 { 1 } else { 0 } }\n",
    )
    .expect("write mym.w");
    let empty = dir.join("empty.w");
    std::fs::write(&empty, "fn main() -> Int { 0 }\n").expect("write empty.w");
    let build = |lib: &str, src: &std::path::Path| {
        let bin = dir.join(format!("{lib}.bin"));
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .env("LIBRARY_PATH", dir.join(""))
            .args(["build", "--link-lib", lib, "-o"])
            .arg(&bin)
            .arg(src)
            .output_within(TOOL_LIMIT)
            .expect("weir build");
        assert!(
            out.status.success(),
            "--link-lib {lib}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let run = |cmd: &mut Command| {
            cmd.env("LD_LIBRARY_PATH", dir.path())
                .output_within(RUN_LIMIT)
                .expect("run the binary")
        };
        let loaded = run(Command::new(&bin).env("LD_TRACE_LOADED_OBJECTS", "1"));
        let report = run(Command::new(&bin).rt(&["--report"]));
        (String::from_utf8_lossy(&loaded.stdout).into_owned(), report)
    };
    for lib in ["mym", "myms"] {
        let (loaded, run) = build(lib, &sin);
        assert!(loaded.contains("libm."), "{lib}: no libm\n{loaded}");
        assert_eq!(
            String::from_utf8_lossy(&run.stdout),
            "outcome: value 1\ntrace: \n",
            "{lib}"
        );
    }
    let (loaded, run) = build("ctor", &empty);
    assert!(
        loaded.contains("libctor.so") && !loaded.contains("libm."),
        "{loaded}"
    );
    assert_eq!(String::from_utf8_lossy(&run.stderr), "ctor\n");
}

/// A foreign effect's op on the `link` handler the root installs around `main` is a direct
/// call of the linked symbol (research/ffi.md §6 E1): `foreign.w`'s `close` is one `declare`,
/// neither the authority extern nor the model is compiled, and at -O2 `main`'s loop holds one
/// `call i32 @close(i32 99)` with no clause left. The model's coins are not consumed natively,
/// so the run (`-lc` named as a binding names its library) is compared by outcome membership.
#[test]
fn foreign_op_on_the_root_link_handler_is_a_direct_call() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/foreign.w");
    let ir = super::foreign_differential(&path, &["c"]).ir;
    assert_eq!(
        ir.matches("declare i32 @close(i32) nounwind").count(),
        1,
        "{ir}"
    );
    assert!(
        !ir.contains("c_close"),
        "the authority extern was compiled:\n{ir}"
    );
    assert!(!ir.contains("DescSim"), "the model was compiled:\n{ir}");
    let opt = super::optimised(&ir);
    let main = (opt.split("\ndefine "))
        .find(|f| f.contains(" @main("))
        .expect("C `main`");
    assert_eq!(main.matches("call i32 @close(i32 99)").count(), 1, "{opt}");
    assert_eq!(opt.matches("call i32 @close(").count(), 1, "{opt}");
    assert!(!opt.contains("DescLib"), "a clause was left:\n{opt}");
}

/// The SQLite program (examples/ffi/sqlite/sqlite.weir, its effect the module `sqlite3.weir`)
/// against libsqlite3: each native run prints some explored path's output, and the binary
/// `weir build -O --link-lib sqlite3` makes prints the `//> ` footer, the `weir run` of the
/// model, since a real in-memory database never answers an INSERT with SQLITE_BUSY.
#[test]
fn sqlite_example_runs_against_libsqlite3() {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/ffi/sqlite/sqlite.weir");
    super::foreign_differential(&path, &["sqlite3"]);
    let src = std::fs::read_to_string(&path).expect("read sqlite.weir");
    let footer: Vec<&str> = (src.lines())
        .filter_map(|l| l.strip_prefix("//>"))
        .map(str::trim)
        .collect();
    let dir = Scratch::new("sqlite");
    let bin = dir.join("sqlite");
    let build = Command::new(env!("CARGO_BIN_EXE_weir"))
        .args(["build", "-O", "--link-lib", "sqlite3", "-o"])
        .arg(&bin)
        .arg(&path)
        .output_within(TOOL_LIMIT)
        .expect("weir build");
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&bin)
        .rt(&["--report"])
        .output_within(RUN_LIMIT)
        .expect("run the binary");
    let out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        out.lines().map(str::trim).collect::<Vec<_>>(),
        footer,
        "{out}"
    );
}
