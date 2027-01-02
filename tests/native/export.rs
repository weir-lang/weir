//! Libraries of `weir build --lib` in hosts of C: what tests/cases/native/library.case cannot hold,
//! since it needs a sanitizer, eight libraries, or a clock. That case has what a host sees.

use std::path::Path;
use std::process::{Command, Output};

use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};

const EDGES: &str = include_str!("library/edges.weir");
const HOST: &str = include_str!("library/host.c");
const HELD: &str = include_str!("library/held.weir");
const HOLDER: &str = include_str!("library/held.c");

fn run(cmd: &mut Command, limit: std::time::Duration) -> Output {
    let out = cmd.output_within(limit).expect("runs");
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    let (said, err) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{cmd:?}: {}\n{said}{err}", out.status);
    out
}

/// `weir build <args>` of `<name>.weir`, which holds `src`, in `dir`.
fn library(dir: &Path, name: &str, src: &str, args: &[&str]) {
    std::fs::write(dir.join(format!("{name}.weir")), src).expect("write the library");
    let mut weir = Command::new(env!("CARGO_BIN_EXE_weir"));
    weir.current_dir(dir).arg("build").args(args);
    run(weir.arg(format!("{name}.weir")), TOOL_LIMIT);
}

/// Compiles `src` with `flags`, which name the libraries too, and answers what it prints.
fn host(dir: &Path, src: &str, flags: &[&str]) -> String {
    std::fs::write(dir.join("host.c"), src).expect("write the host");
    let mut cc = Command::new(weir::native::clang());
    cc.current_dir(dir)
        .args(["-pthread", "-I.", "host.c"])
        .args(flags)
        .args(["-Wl,-rpath,$ORIGIN", "-o", "host"]);
    run(&mut cc, TOOL_LIMIT);
    let out = run(Command::new(dir.join("host")).current_dir(dir), RUN_LIMIT);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.is_empty(), "{err}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Eight threads in one library, whose heap, `Stdout`, `static` and handles they share: no sanitizer
/// has anything to say, ThreadSanitizer of the library's own code too.
#[test]
fn sanitized_hosts_call_a_library() {
    let dir = Scratch::new("lib-sanitized");
    let asan = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"];
    for (name, src, by, ends) in [
        ("edges", EDGES, HOST, "weir says 2\ndone\n"),
        ("held", HELD, HOLDER, "1 251375 3 -1 1\n"),
    ] {
        let header = format!("{name}.h");
        library(
            dir.path(),
            name,
            src,
            &["-O", "--lib", "static", "--header", &header],
        );
        let archive = format!("lib{name}.a");
        let said = host(dir.path(), by, &[asan[0], asan[1], &archive]);
        assert!(said.ends_with(ends), "{said}");
        library(dir.path(), name, src, &["-O", "--tsan", "--lib", "shared"]);
        let link = format!("-l{name}");
        let by = host(dir.path(), by, &["-fsanitize=thread", "-L.", &link]);
        assert_eq!(by, said);
    }
}

/// A plugin host: eight libraries loaded after the program's start, each with thread-locals of its
/// runtime's, called on two threads at once, and closed before those threads end, which then free
/// what the libraries kept for them.
#[test]
fn eight_libraries_are_loaded_late() {
    let dir = Scratch::new("lib-late");
    for k in 0..8 {
        // An arena's chunks and a frame's come from the caches each thread keeps.
        let src = format!(
            r#"
use std::string::{{println}};

export "C" fn late_{k}(n: i64) -> i64 with Alloc, Stdout {{
    let scratch = arena();
    let at = scratch.alloc_ref(n);
    if n == {k} {{ println(f"library {k}") }};
    *at +% {k}
}}
"#
        );
        library(
            dir.path(),
            &format!("late_{k}"),
            &src,
            &["-O", "--lib", "shared"],
        );
    }
    let said = host(
        dir.path(),
        r#"
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
static int64_t (*call[8])(int64_t);
static pthread_barrier_t called, closed;
static void *work(void *arg) {
    int64_t sum = 0;
    for (int64_t i = 100; i < 1100; i++) for (int k = 0; k < 8; k++) sum += call[k](i);
    *(int64_t *)arg = sum;
    pthread_barrier_wait(&called);
    pthread_barrier_wait(&closed);
    return NULL;
}
int main(void) {
    void *lib[8];
    char name[32];
    for (int k = 0; k < 8; k++) {
        snprintf(name, sizeof name, "./liblate_%d.so", k);
        lib[k] = dlopen(name, RTLD_NOW | RTLD_LOCAL);
        if (!lib[k]) return puts(dlerror()), 1;
        snprintf(name, sizeof name, "late_%d", k);
        call[k] = (int64_t(*)(int64_t))dlsym(lib[k], name);
        call[k](k);
    }
    pthread_barrier_init(&called, NULL, 3);
    pthread_barrier_init(&closed, NULL, 3);
    pthread_t t[2];
    int64_t sums[2];
    for (int i = 0; i < 2; i++) pthread_create(&t[i], NULL, work, &sums[i]);
    pthread_barrier_wait(&called);
    for (int k = 0; k < 8; k++) dlclose(lib[k]);
    pthread_barrier_wait(&closed);
    for (int i = 0; i < 2; i++) pthread_join(t[i], NULL);
    printf("%lld %lld\n", (long long)sums[0], (long long)sums[1]);
    return 0;
}
"#,
        &["-O2"],
    );
    let each: String = (0..8).map(|k| format!("library {k}\n")).collect();
    let sum = 8 * (100..1100).sum::<i64>() + 1000 * 28;
    assert_eq!(said, format!("{each}{sum} {sum}\n"));
}

/// Two static libraries in one program: each has its runtime, and the program's own functions of
/// their names are its own.
#[test]
fn two_static_libraries_go_into_one_program() {
    let dir = Scratch::new("lib-two");
    for name in ["one", "two"] {
        let src = format!(
            "use std::string::{{println}};\n\
             export \"C\" fn {name}(n: i64) with Stdout {{ println(f\"{name} {{n}}\") }}\n"
        );
        library(
            dir.path(),
            name,
            &src,
            &["--lib", "static", "--header", &format!("{name}.h")],
        );
    }
    let said = host(
        dir.path(),
        "#include \"one.h\"\n#include \"two.h\"\n\
         void weir_rt_stdout(void) {}\n\
         int main(void) { one(1); two(2); weir_rt_stdout(); return 0; }\n",
        &["libone.a", "libtwo.a"],
    );
    assert_eq!(said, "one 1\ntwo 2\n");
}

/// What a call costs, against the same function of C's in another translation unit, and a library's
/// size: `cargo test --release --test native export_call_cost -- --ignored --nocapture`.
#[test]
#[ignore = "a measurement"]
fn export_call_cost() {
    let dir = Scratch::new("lib-cost");
    library(
        dir.path(),
        "cost",
        "export \"C\" fn weir_add(a: i64, b: i64) -> i64 link \"w_add\" { a +% b }\n\
         export \"C\" fn weir_sum(v: &[i64], n: i64) -> i64 link \"w_sum\" {\n\
             match v.get(1) { Some(x) => *x +% n, None => 0 }\n\
         }\n\
         pub export \"C\" struct Count { n: Box<i64> }\n\
         export \"C\" fn count_new(n: i64) -> Count with Alloc { Count { n: Box::new(n) } }\n\
         export \"C\" fn count_add(c: &mut Count, n: i64) -> i64 { *c.n = *c.n +% n; *c.n }\n\
         export \"C\" fn count_read(c: &Count, n: i64) -> i64 { *c.n +% n }\n\
         export \"C\" fn count_end(c: Count) -> i64 with Alloc { *c.n }\n",
        &["-O", "--lib", "shared", "--header", "cost.h"],
    );
    std::fs::write(
        dir.join("c.c"),
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdlib.h>\n\
         typedef struct { int64_t *n; } count;\n\
         count *c_new(int64_t n) { count *c = malloc(sizeof *c); c->n = malloc(8); *c->n = n; return c; }\n\
         int64_t c_put(count *c, int64_t n) { return *c->n = (int64_t)((uint64_t)*c->n + (uint64_t)n); }\n\
         int64_t c_read(const count *c, int64_t n) { return (int64_t)((uint64_t)*c->n + (uint64_t)n); }\n\
         int64_t c_end(count *c) { int64_t n = *c->n; free(c->n); free(c); return n; }\n\
         int64_t c_add(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }\n\
         int64_t c_sum(const int64_t *v, size_t len, int64_t n) {\n\
         return len > 1 ? (int64_t)((uint64_t)v[1] + (uint64_t)n) : 0; }\n",
    )
    .expect("write C's");
    let mut cc = Command::new(weir::native::clang());
    cc.current_dir(dir.path())
        .args(["-O2", "-shared", "-fPIC", "c.c", "-o", "libc_cost.so"]);
    run(&mut cc, TOOL_LIMIT);
    let said = host(
        dir.path(),
        r#"
#include <stdio.h>
#include <time.h>
#include "cost.h"
int64_t c_add(int64_t, int64_t);
int64_t c_sum(const int64_t *, size_t, int64_t);
typedef struct count count;
count *c_new(int64_t);
int64_t c_put(count *, int64_t), c_read(const count *, int64_t), c_end(count *);
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}
#define N 100000000
#define TIME(what, call)                                              \
    for (int r = 0; r < 3; r++) {                                     \
        int64_t s = r;                                                \
        double from = now();                                          \
        for (int64_t i = 0; i < N; i++) s = call;                     \
        printf("%s %.3f ns (%d)\n", what, (now() - from) / N, (int)s); \
    }
int main(void) {
    const int64_t v[2] = {1, 2};
    TIME("scalar, Weir", w_add(s, i))
    TIME("scalar, C   ", c_add(s, i))
    TIME("view, Weir  ", w_sum(v, 2, s))
    TIME("view, C     ", c_sum(v, 2, s))
    cost_Count w = count_new(1);
    count *c = c_new(1);
    TIME("&mut, handle", count_add(w, s))
    TIME("&mut, C's  ", c_put(c, s))
    TIME("&, handle   ", count_read(w, s))
    TIME("&, C's     ", c_read(c, s))
    TIME("made, ended ", count_end(count_new(s)))
    TIME("C's         ", c_end(c_new(s)))
    return 0;
}
"#,
        &["-O2", "-falign-loops=64", "-L.", "-lcost", "-lc_cost"],
    );
    let bytes = |f: &str| std::fs::metadata(dir.join(f)).expect("made").len();
    println!(
        "{said}libcost.so {} bytes, C's {} bytes",
        bytes("libcost.so"),
        bytes("libc_cost.so")
    );
}
