//! What checking a program costs in the length of its array literals (decision 5035), counted in
//! user-space instructions this thread retires. A surface `[u8; N]` literal elaborates to a
//! `byte_set` statement per element, and any other to a Core W array literal; those two shapes,
//! in `main` and in a `const` evaluated at compile time, cost instructions linear in `N`. The
//! first was cubic, which put the tables of `std::unicode` out of reach (decision 4997). Then what
//! a parameter costs in the borrow positions its type nests (decision 7266,
//! `received_type_check_cost_is_per_position_type`), what the front end's passes cost in a
//! program's items (`front_end_cost_is_linear_in_items`), and the checker's type walks in
//! declarations that reach one another (`type_walk_cost_is_polynomial_in_declarations`). A
//! module of tests/cli.rs.

use std::ffi::{c_int, c_long, c_void};

use weir::Analysis;

use super::common::skip_or_fail;

/// The opt-out for a host whose kernel refuses a hardware instruction counter (no PMU in a VM,
/// `kernel.perf_event_paranoid` above 2): the cost test then skips.
const ALLOW_NO_PERF: &str = "WEIR_ALLOW_NO_PERF";

unsafe extern "C" {
    fn syscall(n: c_long, ...) -> c_long;
    fn read(fd: c_int, buf: *mut c_void, n: usize) -> isize;
    fn close(fd: c_int) -> c_int;
}

#[cfg(target_arch = "x86_64")]
const PERF_EVENT_OPEN: c_long = 298;
#[cfg(target_arch = "aarch64")]
const PERF_EVENT_OPEN: c_long = 241;

/// A counter of the user-space instructions the calling thread retires, or `None` where the
/// kernel refuses one.
struct Instructions(c_int);

impl Instructions {
    fn open() -> Option<Instructions> {
        // `struct perf_event_attr` at its first published size (64 bytes): `type`
        // PERF_TYPE_HARDWARE (0) and `size` in word 0, `config` PERF_COUNT_HW_INSTRUCTIONS (1),
        // and in the flag word `exclude_kernel` and `exclude_hv`; counting starts at once.
        let mut attr = [0u64; 8];
        attr[0] = 64 << 32;
        attr[1] = 1;
        attr[5] = (1 << 5) | (1 << 6);
        // SAFETY: `attr` is a readable `perf_event_attr` of the size it states; the counter
        // watches this thread (pid 0) on any CPU (-1), alone in its group (-1), with no flags.
        let (pid, cpu, group, flags): (c_long, c_long, c_long, c_long) = (0, -1, -1, 0);
        let fd = unsafe { syscall(PERF_EVENT_OPEN, attr.as_ptr(), pid, cpu, group, flags) };
        (fd >= 0).then(|| Instructions(fd as c_int))
    }

    fn now(&self) -> u64 {
        let mut n = 0u64;
        // SAFETY: a counter's `read` fills the eight bytes of a `u64` with its count.
        let got = unsafe { read(self.0, (&raw mut n).cast(), 8) };
        assert_eq!(got, 8, "reading the instruction counter");
        n
    }
}

impl Drop for Instructions {
    fn drop(&mut self) {
        // SAFETY: the counter's descriptor, closed once.
        unsafe { close(self.0) };
    }
}

/// A Core W program holding `n` elements in each shape a surface array literal elaborates to:
/// `byte_set`s into a repeated array (in `main` and in a `const`) and an inline array.
fn literals(n: usize) -> String {
    let sets = |b: &str| {
        (0..n)
            .map(|i| {
                format!(
                    "    byte_set(array_view_mut(&mut {b}), {i}usize, {}u8);\n",
                    i % 255 + 1
                )
            })
            .collect::<String>()
    };
    let ints = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let (t, a) = (sets("t"), sets("a"));
    format!(
        "const T: Array[{n}] u8 = {{\n    let t = array_repeat(0u8, {n}usize);\n{t}    t\n}};\n\
         fn main() -> Int {{\n    let a = array_repeat(0u8, {n}usize);\n{a}    let b = [{ints}];\n    0\n}}\n"
    )
}

/// The instructions an analysis and check of `literals(n)` costs; it is accepted.
fn check_cost(counter: &Instructions, n: usize) -> u64 {
    let src = literals(n);
    let start = counter.now();
    let an = Analysis::new("cost.w", &src);
    let report = an.report().expect("parses");
    let spent = counter.now() - start;
    assert!(report.diags.is_empty(), "n = {n}: {:?}", report.diags);
    spent
}

/// Quadrupling the literals' length from 512 to 2048 elements adds about four times what going
/// from 128 to 512 added (the constant cost of the prelude cancels): linear work gives 4, the
/// quadratic one 16, the cubic one this guards against 64.
#[test]
fn array_literal_check_cost_is_linear_in_length() {
    let Some(counter) = Instructions::open() else {
        skip_or_fail(ALLOW_NO_PERF, "the kernel refuses an instruction counter");
        return;
    };
    let [a, b, c] = [128, 512, 2048].map(|n| check_cost(&counter, n));
    let growth = (c - b) as f64 / (b - a) as f64;
    assert!(
        growth < 8.0,
        "checking 4x longer literals added {growth:.1}x the instructions ({a}, {b}, {c} at 128, 512, 2048 elements): superlinear"
    );
}

/// The minimised hang of decision 7266 (A-loan-received-recursive-generic-borrow): a parameter
/// `&N<…<Int>…>` nested `26` deep, `N<T>` holding `M<T>`, whose payload boxes `&N<T>`, so its
/// storage holds a borrow position per level, each reaching those below. The check is
/// `Analysis::report`'s, the instructions it costs counted.
fn received_nest_cost(counter: &Instructions, borrow: bool) -> u64 {
    let mut ty = String::from("Int");
    for _ in 0..26 {
        ty = format!("N<{ty}>[_]");
    }
    let b = if borrow { "&" } else { "" };
    let src = format!(
        "enum M<T>: destruct {{ Leaf, More(Box[home] {b}N<T>[home]) }}\n\
         struct N<T>: destruct {{ a: T, m: M<T>[home] }}\n\
         fn tree(x: &{ty}) -> Int {{ 5 }}\nfn main() -> Int {{ 1 }}\n"
    );
    let start = counter.now();
    let an = Analysis::new("cost.w", &src);
    let report = an.report().expect("parses");
    let spent = counter.now() - start;
    assert!(report.diags.is_empty(), "{:?}", report.diags);
    spent
}

/// What a unit receives costs what the position types its parameter's type reaches do, not its
/// ways down to them (decision 7266): the walk making a stand-in per way down made
/// C(25, k - 1) at depth k, 726,205, and its check cost over 3,000 times the same nesting's with
/// the box holding `N<T>` itself, which has no borrow position below `*x`; with a stand-in per
/// position type, 25, it costs 2.2 times as much (measured at decision 7266).
#[test]
fn received_type_check_cost_is_per_position_type() {
    let Some(counter) = Instructions::open() else {
        skip_or_fail(ALLOW_NO_PERF, "the kernel refuses an instruction counter");
        return;
    };
    received_nest_cost(&counter, false);
    let owned = received_nest_cost(&counter, false);
    let borrowed = received_nest_cost(&counter, true);
    let ratio = borrowed as f64 / owned as f64;
    assert!(
        ratio < 4.0,
        "the parameter boxing a borrow at each of 26 levels cost {ratio:.1}x the one boxing the instance ({borrowed} against {owned} instructions): its stand-ins are per way down"
    );
}

/// The growth `array_literal_check_cost_is_linear_in_length` reads, of `cost` at 128, 512 and
/// 2048: about 4 when linear, 16 when quadratic.
fn growth(counter: &Instructions, mut cost: impl FnMut(&Instructions, usize) -> u64) -> f64 {
    let [a, b, c] = [128, 512, 2048].map(|n| cost(counter, n));
    (c - b) as f64 / (b - a) as f64
}

/// What one pass over a program of `n` items costs.
type Pass = dyn Fn(&Instructions, usize) -> u64;

/// The front end's passes over a program of `n` items each, measured apart from its check
/// (decisions 5940–5944): parsing and filling homes (an effect finding a parent declared far
/// before it, a chain of structs each homed by the next), the diagnostics of a check that
/// reports one error per function (deduplicated, located on one long line), the Kernel W export
/// of enums, structs and calls, and printing effects that include one parent. Each was
/// quadratic in `n`.
#[test]
fn front_end_cost_is_linear_in_items() {
    let Some(counter) = Instructions::open() else {
        skip_or_fail(ALLOW_NO_PERF, "the kernel refuses an instruction counter");
        return;
    };
    let parse = |counter: &Instructions, n: usize| {
        let mut src = String::new();
        for i in 0..n {
            src += &format!("effect R{i} {{ tail op r{i}(x: Int) -> Int; }}\n");
        }
        for i in 0..n {
            src += &format!(
                "effect C{i} : R{} {{ tail op c{i}(x: Int) -> Int; }}\n",
                n - 1 - i
            );
        }
        for i in 0..n - 1 {
            src += &format!("struct S{i}: destruct {{ s: S{} }}\n", i + 1);
        }
        src += &format!(
            "struct S{}: destruct {{ b: Box[home] Int }}\nfn main() -> Int {{ 0 }}\n",
            n - 1
        );
        let start = counter.now();
        let an = Analysis::new("cost.w", &src);
        let spent = counter.now() - start;
        assert!(an.program().is_ok(), "n = {n}: parses");
        spent
    };
    let diagnostics = |counter: &Instructions, n: usize| {
        let fns: Vec<String> = (0..n)
            .map(|i| format!("fn f{i}(x: Int) -> Int {{ true }}"))
            .collect();
        let src = format!("{} fn main() -> Int {{ 0 }}\n", fns.join(" "));
        let an = Analysis::new("cost.w", &src);
        an.report().expect("parses");
        let start = counter.now();
        let ds = weir::diagnostics::collect(&an, weir::diagnostics::Scope::Check);
        let spent = counter.now() - start;
        assert_eq!(ds.len(), n, "one error per function");
        spent
    };
    let kernel = |counter: &Instructions, n: usize| {
        let mut src = String::from("fn g0() -> Int { 0 }\n");
        for i in 0..n {
            src += &format!(
                "enum E{i}: forget {{ A{i}(Int), B{i} }}\nstruct S{i}: forget {{ a: Int }}\n\
                 fn g{}() -> Int {{ let e = A{i}({i}); let s = S{i} {{ a: {i} }}; g{i}() }}\n",
                i + 1
            );
        }
        src += &format!("fn main() -> Int {{ g{n}() }}\n");
        let an = Analysis::new("cost.w", &src);
        let prog = an.program().expect("parses");
        let start = counter.now();
        let json = weir::kernel::export(prog, an.sources(), &[], None);
        let spent = counter.now() - start;
        assert!(json.is_ok(), "n = {n}: inside the fragment");
        spent
    };
    let print = |counter: &Instructions, n: usize| {
        let mut src = String::from("effect Root { tail op r(x: Int) -> Int; }\n");
        for i in 0..n {
            src += &format!("effect E{i} : Root {{ tail op e{i}(x: Int) -> Int; }}\n");
        }
        src += "fn main() -> Int { 0 }\n";
        let an = Analysis::new("cost.w", &src);
        let prog = an.program().expect("parses");
        let start = counter.now();
        let text = weir::print::program(prog);
        let spent = counter.now() - start;
        assert!(text.contains(&format!("effect E{}", n - 1)));
        spent
    };
    let passes: [(&str, &Pass); 4] = [
        ("parsing", &parse),
        ("collecting diagnostics", &diagnostics),
        ("the kernel export", &kernel),
        ("printing", &print),
    ];
    for (what, cost) in passes {
        let g = growth(&counter, cost);
        assert!(
            g < 8.0,
            "{what}: 4x the items added {g:.1}x the instructions: superlinear"
        );
    }
}

/// The instructions an analysis and check of `src` costs; it is accepted.
fn accepted_cost(counter: &Instructions, n: usize, src: &str) -> u64 {
    let start = counter.now();
    let an = Analysis::new("cost.w", src);
    let report = an.report().expect("parses");
    let spent = counter.now() - start;
    assert!(report.diags.is_empty(), "n = {n}: {:?}", report.diags);
    spent
}

/// `n` structs each holding a shared borrow of every other, a handler's state field: the checker's
/// type walks through declarations that reach one another (`stress.py` kind `shared`, use `state`,
/// in spikes/r7100-index-walks).
fn mutual_borrows(n: usize) -> String {
    let mut src = String::new();
    for i in 0..n {
        let fs: Vec<String> = (0..n)
            .filter(|&j| j != i)
            .map(|j| format!("f{j}: &T{j}"))
            .collect();
        src += &format!("struct T{i}: destruct {{ v: Int, {} }}\n", fs.join(", "));
    }
    src + "effect Rd { tail op peek() -> Int; }\nhandler H(r: &T0) for Rd { tail peek() { 5 } }\n\
           fn u(x: &T0) -> Int { with h = H(x) { h.peek() } }\nfn main() -> Int { 1 }\n"
}

/// `n` generic structs each holding its argument by value, a linear field its drop glue consumes,
/// and a box of every other, destroyed in a `within` block: whether each glue consumes each field
/// is decided once per program (`decide_consumed`; `stress.py` kind `boxglue`).
fn glue_boxes(n: usize) -> String {
    let mut src = String::from("struct L: linear { v: Int }\n");
    for i in 0..n {
        let fs: Vec<String> = (0..n)
            .filter(|&j| j != i)
            .map(|j| format!("f{j}: Box[heap] T{j}<T>"))
            .collect();
        src += &format!(
            "struct T{i}<T>: destruct {{ a: T, l: L, {} }} drop {{ let l = self.l; discard l }}\n",
            fs.join(", ")
        );
    }
    src + "fn u[fr: Free[heap]](x: T0<Int>) -> Unit { within realtime { destroy[fr] x } }\n\
           fn main() -> Int { 1 }\n"
}

/// Type walks enter each (query, instance) pair once (decision 7276): doubling the declarations
/// of `mutual_borrows` from 12 to 24 costs about the fourfold of its n² fields (measured 4.8x
/// with the prelude; a walk per path took over 60 s at 10). `glue_boxes` grows with n⁴, about n²
/// walks of its n² fields (decision 7284): measured 15.3x at 24 against 12, 0.5 s at 24; a walk
/// per path took over 10 s at 8.
#[test]
fn type_walk_cost_is_polynomial_in_declarations() {
    let Some(counter) = Instructions::open() else {
        skip_or_fail(ALLOW_NO_PERF, "the kernel refuses an instruction counter");
        return;
    };
    struct Shape {
        what: &'static str,
        src: fn(usize) -> String,
        bound: f64,
    }
    let shapes = [
        Shape {
            what: "mutual borrows",
            src: mutual_borrows,
            bound: 8.0,
        },
        Shape {
            what: "glue boxes",
            src: glue_boxes,
            bound: 24.0,
        },
    ];
    for Shape { what, src, bound } in shapes {
        let [a, b] = [12, 24].map(|n| accepted_cost(&counter, n, &src(n)));
        let growth = b as f64 / a as f64;
        assert!(
            growth < bound,
            "{what}: 24 declarations cost {growth:.1}x 12's instructions ({a}, {b}), past {bound}x"
        );
    }
}
