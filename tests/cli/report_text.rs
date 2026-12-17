//! What a report names and how often: a receiver borrow named by its method call only where
//! the text writes `x.m(…)`, a field default's type error reported once, and what a canonical
//! handler's result borrows beyond its trait bound's. A module of tests/cli.rs.

use super::run;

/// `&v` passed at `&[Int]` is the buffer's view, a call elaboration writes at `&v`'s own span:
/// the shared borrow is named as written, not as a method call `x.m(…)` borrowing its receiver.
#[test]
fn a_buffer_viewed_as_a_slice_names_its_written_borrow() {
    let src = "use std::buf::{Buf};

fn len(xs: &[Int]) -> usize { xs.len() }

fn main() -> usize with Alloc {
    let v: Buf<Int> = Buf::new();
    let w = &mut v;
    let n = len(&v);
    w.push(3);
    n
}
";
    let (code, _, err) = run("view.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "view.weir:9:5: error[R-Loan]: `w` holds the `&mut v` borrow, which the shared borrow \
         `&v` ended: a shared borrow and a mutable one of the same place cannot both be used; \
         take `&v` after the last use of `w`, or read `v` through `w`\n\
         view.weir:7:13: note: the `&mut` borrow is taken here\n\
         view.weir:8:17: note: the shared borrow `&v` is taken here, which ends it\n"
    );
}

/// The receiver `pick(&c)` is a call's result: the loan its argument's `&c` takes is that
/// call's, not one the method call `pick(&c).me()` takes of its receiver.
#[test]
fn a_borrow_inside_a_receiver_call_is_named_as_written() {
    let src = "struct C { n: Int }

impl C {
    fn add(&mut self, k: Int) { self.n = self.n +% k }
    fn get(&self) -> Int { self.n }
    fn me(&self) -> &C { self }
}

fn pick(c: &C) -> &C { c }

fn main() -> Int {
    let c = C { n: 2 };
    let p = pick(&c).me();
    c.add(1);
    p.get()
}
";
    let (code, _, err) = run("pick.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "pick.weir:15:5: error[R-Loan]: `p` holds the shared loan `&c`, ended by the call \
         `c.add(1)`, which writes through the receiver `c`: while a borrow is live, nothing else \
         borrows its place `&mut` or writes it\n\
         pick.weir:13:18: note: the loan is taken here\n\
         pick.weir:14:5: note: and ended here\n"
    );
}

/// A field's default is lowered at the field's type, which the struct lowered already: the
/// type's error is reported once (surface.md §3).
#[test]
fn a_field_defaults_type_error_is_reported_once() {
    let src = "struct Config {
    retries: Bytes = 3,
}

fn main() {
    let _c = Config { };
}
";
    let (code, _, err) = run("config.weir", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "config.weir:2:14: error[S-Name]: there is no `Bytes` type: write `[u8]` (unsized, behind \
         `&` or `&mut`) or `[u8; N]`\n"
    );
}

/// R-Canon clause 3: a canonical handler's result may borrow what its nested `Get` capability
/// lends, since `Get`'s trait bound performs `In`, whose op lends; `Look`'s bound lends nothing.
#[test]
fn a_nested_trait_that_lends_puts_a_canon_result_outside_its_bound() {
    let src = "effect In { tail op peek() -> &Int; }
effect Get<Self_> { tail op get(__self: &Self_) -> &Int row {In}; }
effect Look<Self_> { tail op look(__self: &Self_) -> &Int row {}; }
struct Wrap<T>: destruct { inner: T }
handler LookWrap<T>[g: Get<T>] for Look<Wrap<T>> { tail look(__self: &Wrap<T>) { g.get(&__self.inner) } }
canon<T: canon(Get)> Look<Wrap<T>> = LookWrap<T>;
fn main() -> Int { 0 }
";
    let (code, _, err) = run("look.w", src, &["check", "--format", "short"]);
    assert_eq!(code, 1, "{err}");
    assert_eq!(
        err,
        "look.w:6:1: error[R-Canon]: canonical handler `LookWrap` installs `canon Get`, whose row \
         names In, outside the row of `Look`\n\
         look.w:6:1: error[R-Canon]: canonical handler `LookWrap` is not within the trait bound \
         of `Look`: its capability would need `LookWrap: shared`; what the result of `look` may \
         borrow is not within what the bound's does\n"
    );
}
