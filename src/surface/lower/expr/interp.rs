//! Interpolated literals (surface.md §5, decisions 4042, 10449 and 10600). `&f"a{x}b"` is the
//! `Display` value `&formatted_then(&formatted(&"a", &x), &"b")` over `std::string`'s `Formatted`:
//! each hole is evaluated and borrowed where the literal is, and its text is written only when a
//! sink formats it, so no `String` is made. A hole with a format specification, `{x:04}`, is a
//! view of the borrow instead, `&int_fmt(&x, ' ', 16, 4)`, `std::string`'s `int_fmt`,
//! `float_fmt` or `padded`, or `std::debug`'s `debugged` for `?`. `f"a{x}b"` alone is the
//! `String` it formats to, `{ let s = String::with_capacity(n); s.push_fmt(&f"a{x}b"); s }`, so
//! the `Alloc` that grows the string and each hole's `Display` impl are resolved as for those
//! calls written out. No Core W form is added.
use super::BodyLowerer;
use crate::surface::ast;
use crate::surface::fmt_spec::{Align, Kind, Spec};
use crate::surface::lower::Made;
use crate::surface::lower::ity::ITy;
use crate::syntax::{Expr, IntTy, Span};

const WITH_CAPACITY: &str = "String__std__string__with_capacity";
const PUSH_FMT: &str = "String__std__string__push_fmt";
const FORMATTED: &str = "formatted__std__string";
const THEN: &str = "formatted_then__std__string";
const INT_FMT: &str = "int_fmt__std__string";
const FLOAT_FMT: &str = "float_fmt__std__string";
const PADDED: &str = "padded__std__string";
const DEBUGGED: &str = "debugged__std__debug";

/// The bytes a `String` literal reserves for each hole beyond its text: a formatted integer's
/// at most 20, so most literals format in one pass (`push_fmt` measures and formats again only
/// when the room is short).
const HOLE_ROOM: u64 = 16;

impl BodyLowerer<'_> {
    /// The string's creation is the literal's: with no `Alloc` in scope it is reported at the
    /// literal, once (the same report at the generated `push_fmt` is dropped); with
    /// `std::string` not loaded the literal alone is reported. The string's binder and uses have
    /// empty spans, so no editor query lands on them.
    pub(super) fn lower_interp(
        &mut self,
        parts: &[ast::InterpPart],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if !self.env.decls.has_fn(WITH_CAPACITY) {
            let _ = self.lower_std_call(WITH_CAPACITY, &[], span, None);
            for part in parts {
                if let ast::InterpPart::Expr(e, _) = part {
                    let _ = self.lower_expr(e, None);
                }
            }
            return self.error_node(span);
        }
        self.next_b += 1;
        let s = format!("__fmt{}", self.next_b);
        (self.made).push(Made::Format {
            name: s.clone(),
            literal: span,
        });
        let at = Span {
            hi: span.lo,
            ..span
        };
        let room = (parts.iter())
            .map(|p| match p {
                ast::InterpPart::Text(t, _) => t.len() as u64,
                ast::InterpPart::Expr(..) => HOLE_ROOM,
            })
            .sum();
        let cap = ast::Expr {
            kind: ast::ExprKind::Int(room, None),
            span: at,
        };
        let text = ast::Expr {
            kind: ast::ExprKind::Borrow(
                false,
                Box::new(ast::Expr {
                    kind: ast::ExprKind::Interp(parts.to_vec()),
                    span,
                }),
            ),
            span,
        };
        let recv = ast::Expr {
            kind: ast::ExprKind::Borrow(true, Box::new(Self::name_ast(&s, at))),
            span: at,
        };
        let stmts = vec![
            ast::Stmt::Let {
                name: ast::Ident {
                    name: s.clone(),
                    span: at,
                },
                ty: None,
                init: Self::prim_ast(ast::Prim::Std(WITH_CAPACITY), vec![cap], span),
                span,
            },
            ast::Stmt::Expr(Self::prim_ast(
                ast::Prim::Std(PUSH_FMT),
                vec![recv, text],
                at,
            )),
        ];
        let block = ast::Expr {
            kind: ast::ExprKind::Block(ast::Block {
                stmts,
                tail: Some(Box::new(Self::name_ast(&s, at))),
                span,
                end: span,
            }),
            span,
        };
        // The first report at the literal itself (`with_capacity`'s missing `Alloc`, lowered
        // first) stands for the same rule's report at the generated `push_fmt`, at `at`.
        let before = self.errors.len();
        let lowered = self.lower_expr(&block, expected);
        let at_literal = (self.errors[before..].iter()).find(|e| e.span == span);
        if let Some(rule) = at_literal.map(|e| e.rule) {
            let mine = self.errors.split_off(before);
            let kept = mine
                .into_iter()
                .filter(|e| !(e.rule == rule && e.span == at));
            self.errors.extend(kept);
        }
        lowered
    }

    /// `&f"…"` at `span`: its parts, each borrowed, nested to the left, the first two in a
    /// `formatted` call and each next one in a `formatted_then` call, so each call's own operands
    /// are evaluated just before it and each borrowed call is bound to a temporary in evaluation
    /// order (§5 `&e`). A call is at the span of the hole it takes, where its `Display` bound
    /// reports a hole without an impl, once (`formatted_then` bounds only its new part); two
    /// holes first are preceded by `&""`, so each call takes at most one. One part is its own
    /// borrow, and no part is `&""`. A hole's `&e` is at `e`'s span, so an editor query on `e`
    /// finds it (as it does on a written `&e`); a text's is at an empty span, so a query on the
    /// text finds the literal.
    pub(super) fn lower_interp_borrow(
        &mut self,
        parts: &[ast::InterpPart],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if !self.env.decls.has_fn(FORMATTED) {
            let _ = self.lower_std_call(FORMATTED, &[], span, None);
            for part in parts {
                if let ast::InterpPart::Expr(e, _) = part {
                    let _ = self.lower_expr(e, None);
                }
            }
            return self.error_node(span);
        }
        let empty = |s: Span| Span { hi: s.lo, ..s };
        let borrow = |e: ast::Expr| ast::Expr {
            span: e.span,
            kind: ast::ExprKind::Borrow(false, Box::new(e)),
        };
        let text = |t: &str, at: Span| ast::Expr {
            kind: ast::ExprKind::Str(t.to_string()),
            span: at,
        };
        let mut items = Vec::new();
        for part in parts {
            match part {
                ast::InterpPart::Text(t, _) if t.is_empty() => {}
                ast::InterpPart::Text(t, piece) => {
                    items.push((borrow(text(t, empty(*piece))), false))
                }
                ast::InterpPart::Expr(e, spec) => {
                    // A hole of type `&T` prints its `T`: `&*e`, one `*` per layer of reference,
                    // as Rust's `impl Display for &T` forwards. A byte view `&[u8]` has its own
                    // impl and is borrowed as it is.
                    let (derefs, num) = self.peek(e, |l, ty| {
                        let ty = l.infer.resolve(ty);
                        let derefs = hole_derefs(&ty);
                        let num = match referent(&ty, derefs) {
                            ITy::Int | ITy::Fixed(_) => Num::Int,
                            ITy::Float(_) => Num::Float,
                            t if l.infer.is_literal(t) => Num::Int,
                            t if l.infer.is_float_literal(t) => Num::Float,
                            _ => Num::Other,
                        };
                        (derefs, num)
                    });
                    let mut place = (**e).clone();
                    for _ in 0..derefs {
                        place = ast::Expr {
                            kind: ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(place)),
                            span: e.span,
                        };
                    }
                    let item = match spec {
                        None => borrow(place),
                        Some((s, at)) => {
                            let view = spec_view(borrow(place), s, *at, num);
                            (self.made).push(Made::View {
                                call: view.span,
                                hole: e.span,
                            });
                            ast::Expr {
                                span: e.span,
                                ..borrow(view)
                            }
                        }
                    };
                    items.push((item, true));
                }
            }
        }
        if items.len() > 1 && items[0].1 && items[1].1 {
            items.insert(0, (borrow(text("", empty(span))), false));
        }
        let mut items = items.into_iter();
        let mut acc = match (items.next(), items.next()) {
            (None, _) => borrow(text("", empty(span))),
            (Some((only, _)), None) => only,
            (Some((a, a_hole)), Some((b, b_hole))) => {
                let at = if a_hole { a.span } else { b.span };
                if a_hole || b_hole {
                    (self.made).push(Made::Hole {
                        hole: at,
                        literal: span,
                        first: a_hole,
                    });
                }
                borrow(Self::prim_ast(ast::Prim::Std(FORMATTED), vec![a, b], at))
            }
        };
        for (item, hole) in items {
            let at = item.span;
            if hole {
                (self.made).push(Made::Hole {
                    hole: at,
                    literal: span,
                    first: false,
                });
            }
            acc = borrow(Self::prim_ast(ast::Prim::Std(THEN), vec![acc, item], at));
        }
        acc.span = span;
        self.lower_expr(&acc, expected)
    }
}

/// How many layers of reference a hole of type `ty` is printed through: every `&`/`&mut` but
/// the last one over an unsized view, whose `&[u8]` is `Display` itself and whose `&[T]` is
/// `Debug` (`{xs:?}`).
fn hole_derefs(ty: &ITy) -> usize {
    let mut n = 0;
    let mut t = ty;
    while let ITy::Borrow(_, inner, _) = t {
        if matches!(**inner, ITy::Bytes(None) | ITy::Slice(..)) {
            break;
        }
        n += 1;
        t = inner;
    }
    n
}

/// What a hole's type is to a format specification: a number's honours its flags.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Num {
    Int,
    Float,
    Other,
}

/// What `ty` refers to under `derefs` layers of reference.
fn referent(ty: &ITy, derefs: usize) -> &ITy {
    let mut t = ty;
    for _ in 0..derefs {
        if let ITy::Borrow(_, inner, _) = t {
            t = inner;
        }
    }
    t
}

/// The view writing `x`, a hole's borrow, as the spec `s` (the token at `at`) asks
/// (surface.md §5 `{e:spec}`): `?` is `debugged(x)`, padded when a width is given; a radix
/// type, or `#`, `int_fmt`, whose bound `FmtInt` decides which types take it; `e` and `E`
/// `float_fmt` (`FmtFloat`); else the hole's type picks: a float's `float_fmt`, an integer's
/// `int_fmt`, and for any other type `padded` (fill, alignment, width, precision), or `int_fmt`
/// when it asks for `+` or `0`, which only numbers honour. Each call is at the hole, its
/// expression and spec; its scalar operands at the spec's start, empty.
fn spec_view(x: ast::Expr, s: &Spec, at: Span, num: Num) -> ast::Expr {
    let whole = Span {
        lo: x.span.lo,
        ..at
    };
    let lit = Span { hi: at.lo, ..at };
    let fill = ast::Expr {
        kind: ast::ExprKind::Char(s.fill),
        span: lit,
    };
    let int = |n: usize, ty: IntTy| ast::Expr {
        kind: ast::ExprKind::Int(n as u64, Some(ty)),
        span: lit,
    };
    let flags = int(flags(s) as usize, IntTy::U32);
    let width = int(s.width.unwrap_or(0), IntTy::Usize);
    let precision = int(s.precision.unwrap_or(0), IntTy::Usize);
    let call = |name: &'static str, args: Vec<ast::Expr>| ast::Expr {
        kind: ast::ExprKind::Prim(ast::Prim::Std(name), args),
        span: whole,
    };
    let view = match s.kind {
        Kind::Debug => {
            let shown = call(DEBUGGED, vec![x]);
            if s.width.is_none() {
                return shown;
            }
            let shown = ast::Expr {
                span: whole,
                kind: ast::ExprKind::Borrow(false, Box::new(shown)),
            };
            return call(PADDED, vec![shown, fill, flags, width, precision]);
        }
        Kind::LowerHex | Kind::UpperHex | Kind::Binary | Kind::Octal => Num::Int,
        Kind::LowerExp | Kind::UpperExp => Num::Float,
        Kind::Display if num == Num::Other && (s.plus || s.alt || s.zero) => Num::Int,
        Kind::Display => num,
    };
    match view {
        Num::Int => call(INT_FMT, vec![x, fill, flags, width]),
        Num::Float => call(FLOAT_FMT, vec![x, fill, flags, width, precision]),
        Num::Other => call(PADDED, vec![x, fill, flags, width, precision]),
    }
}

/// A spec's flags as `std::string`'s views read them: the alignment in bits 0–1 (none, `<`,
/// `^`, `>`), `+` 4, `#` 8, `0` 16, a precision given 32, and the type from bit 8 (none, `x`,
/// `X`, `b`, `o`, `e`, `E`).
fn flags(s: &Spec) -> u32 {
    let align = match s.align {
        None => 0,
        Some(Align::Left) => 1,
        Some(Align::Center) => 2,
        Some(Align::Right) => 3,
    };
    let kind = match s.kind {
        Kind::Display | Kind::Debug => 0,
        Kind::LowerHex => 1,
        Kind::UpperHex => 2,
        Kind::Binary => 3,
        Kind::Octal => 4,
        Kind::LowerExp => 5,
        Kind::UpperExp => 6,
    };
    align
        | u32::from(s.plus) << 2
        | u32::from(s.alt) << 3
        | u32::from(s.zero) << 4
        | u32::from(s.precision.is_some()) << 5
        | kind << 8
}
