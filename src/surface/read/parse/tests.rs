//! Unit tests for the surface lexer, CST, parser, and AST builder.

mod sweep;

use super::super::ast::*;
use super::{build, parse};
use crate::surface::SRule;
use crate::syntax::{
    Abi, BoundAttr, CapArgKind, Edges, FileId, IntTy, ItemId, Kind, RegionCap, Span,
};
use crate::syntax::{Ground, GroundAtom};

const FILE: FileId = FileId::ENTRY;

fn sp(lo: u32, hi: u32) -> Span {
    Span {
        file: FILE,
        item: ItemId::FILE,
        lo,
        hi,
    }
}

fn parse_ok(src: &str) -> File {
    let (node, errors) = parse(FILE, src);
    assert_eq!(node.text(src), src, "CST text must equal input");
    assert!(errors.is_empty(), "unexpected errors: {errors:#?}");
    build(FILE, src, &node).expect("no reserved identifier")
}

#[test]
fn reference_elaboration_programs() {
    let ref1 = r#"struct File: destruct { fd: Int } drop { event("close") }
fn work(f: &File) -> Int with t: Throw { if f.fd > 1 { t.throw("bad") } else { f.fd } }
fn main() -> Int with Throw {
    let f = File { fd: 1 };
    let n = work(&f);
    n
}
"#;
    let ast1 = parse_ok(ref1);
    assert_eq!(ast1.items.len(), 3);
    match &ast1.items[0].kind {
        ItemKind::Struct(s) => {
            assert_eq!(s.name.name, "File");
            assert_eq!(s.attrs, vec![(Attr::Destruct, sp(13, 21))]);
            assert_eq!(s.fields.len(), 1);
            assert_eq!(s.fields[0].name.name, "fd");
            assert!(s.drop.is_some());
        }
        other => panic!("expected struct, got {other:?}"),
    }
    match &ast1.items[1].kind {
        ItemKind::Fn(f) => {
            assert_eq!(f.name.name, "work");
            assert_eq!(f.row.len(), 1);
            assert_eq!(f.row[0].name.as_ref().unwrap().name, "t");
            assert_eq!(f.row[0].atom.name.name, "Throw");
        }
        other => panic!("expected fn, got {other:?}"),
    }

    let ref2 = r#"enum ParseError: copy { BadDigit(u8), Overflow }
struct Ast: copy { val: u8 }
handler OverflowThrows for Panic with t: Throw<ParseError> { raise fn panic(m: Str) { t.throw(Overflow) } }
fn step_digit(acc: u8, b: u8) -> u8 with Throw<ParseError>, Panic {
    if b > 9 { throw(BadDigit(b)) } else { acc * 10 + b }
}
fn parse_num(d0: u8, d1: u8) -> Ast with Throw<ParseError> {
    let n = with OverflowThrows { let a0 = step_digit(0, d0); step_digit(a0, d1) };
    Ast { val: n }
}
"#;
    let ast2 = parse_ok(ref2);
    assert_eq!(ast2.items.len(), 5);
    match &ast2.items[0].kind {
        ItemKind::Enum(e) => {
            assert_eq!(e.name.name, "ParseError");
            assert_eq!(e.attrs.len(), 1);
            assert_eq!(e.attrs[0].0, Attr::Copy);
            assert_eq!(e.variants.len(), 2);
            assert_eq!(e.variants[0].name.name, "BadDigit");
            let Payload::Positional(digit) = &e.variants[0].payload else {
                panic!("expected a positional payload");
            };
            assert_eq!(digit.len(), 1);
            assert_eq!(digit[0].kind, TyKind::Fixed(IntTy::U8));
            assert_eq!(e.variants[1].name.name, "Overflow");
            assert_eq!(e.variants[1].payload, Payload::Positional(Vec::new()));
        }
        other => panic!("expected enum, got {other:?}"),
    }
    match &ast2.items[2].kind {
        ItemKind::Handler(h) => {
            assert_eq!(h.name.name, "OverflowThrows");
            assert_eq!(h.effect.name.name, "Panic");
            assert_eq!(h.row.len(), 1);
            assert_eq!(h.clauses.len(), 1);
            assert_eq!(h.clauses[0].kind.unwrap().0, Kind::Raise);
            assert_eq!(h.clauses[0].op.name, "panic");
        }
        other => panic!("expected handler, got {other:?}"),
    }
    match &ast2.items[4].kind {
        ItemKind::Fn(f) => {
            let Stmt::Let { init, .. } = &f.body.stmts[0] else {
                panic!("expected let");
            };
            match &init.kind {
                ExprKind::With {
                    binder,
                    target,
                    targs,
                    caps,
                    args,
                    ..
                } => {
                    assert!(binder.is_none());
                    assert_eq!(target.len(), 1);
                    assert_eq!(target[0].name, "OverflowThrows");
                    assert!(targs.is_none());
                    assert!(caps.is_none());
                    assert!(args.is_none());
                }
                other => panic!("expected With, got {other:?}"),
            }
        }
        other => panic!("expected fn, got {other:?}"),
    }
}

#[test]
fn items_generics_traits_impls_uses_handlers() {
    let src = r#"use a;
use b::c as k;
use d::e::{f as h, g};
use i as j;

pub effect Async<T: copy + Ord<Int> + drops {alloc} = Int> {
    once fn wait(cb: held fn(Int) -> Unit) -> T;
    fn ping();
}

limit quiet = realtime + names except { Log, io::Out } ground except { io, block } edges { A };

#[on_abort = clean]
pub struct Permit<r, T: linear + portable + fix>: linear fix affine {
    box_f: Box<L> in r,
    cb: for<s> fn(&{self.box_f} mut Req in s) -> Resp in s within edges {A, S} portable with Alloc in s { alloc: tail } any quiet row { Signal },
    trk: Tracked<L>,
    pl: Pool<L>,
    ct: Cont<Int, once>,
    qu: Queue<Int, linear>,
    sl: Slots<Waker, once>,
    rc_f: Rc<Int>,
    at_f: Atomic<u32>,
    mx_f: Mutex<Bool>,
    rf_f: Ref<Int> in r,
    gn_f: Gen<Int> in r,
    ar_f: Arena,
} drop with Fs {
    destroy[Fs] x;
}

pub trait Ord<Rhs> {
    fn cmp(&self, other: &Rhs) -> Int with Panic;
    fn take(self) -> Self;
    fn mutate(&mut self, v: Rhs);
}

impl<T: copy> Ord<T> for Box<T> in heap {
    pub fn cmp(&self, other: &T) -> Int { 0 }
    fn helper(x: Int) -> Int { x }
}

impl Permit {
    pub fn close(self) {}
}

handler Sched(q: Queue<Unit, once>): shared strict cross fix destruct for Async<Int> in th with th: threads {
    once fn wait(cb: fn(Int) -> Unit) cont k {
        resume k(1)
    }
    finally[self_cap] {
        cancel k
    }
}

extern "C-unwind" fn c_hook(x: i32) -> ! with { panic } {
    abort(x)
}
"#;
    let file = parse_ok(src);
    assert_eq!(file.uses.len(), 4);
    assert_eq!(file.uses[0].path.len(), 1);
    assert_eq!(file.uses[0].names, UseNames::Module(None));
    assert_eq!(file.uses[1].path.len(), 1);
    assert!(matches!(&file.uses[1].names,
        UseNames::One(u) if u.name.name == "c" && u.bound().name == "k"));
    assert_eq!(file.uses[2].path.len(), 2);
    let UseNames::List(v) = &file.uses[2].names else {
        panic!("a list")
    };
    let bound: Vec<(&str, &str)> = (v.iter())
        .map(|u| (u.name.name.as_str(), u.bound().name.as_str()))
        .collect();
    assert_eq!(bound, [("f", "h"), ("g", "g")]);
    assert!(matches!(&file.uses[3].names, UseNames::Module(Some(m)) if m.name == "j"));

    assert_eq!(file.items.len(), 8);
    // Effect
    match &file.items[0].kind {
        ItemKind::Effect(ef) => {
            assert!(file.items[0].public);
            assert_eq!(ef.name.name, "Async");
            assert_eq!(ef.tparams.len(), 1);
            assert!(ef.tparams[0].default.is_some());
            let TParamKind::Type(bounds) = &ef.tparams[0].kind else {
                panic!("expected type param");
            };
            assert_eq!(bounds.len(), 3);
            assert_eq!(ef.ops.len(), 2);
            assert_eq!(ef.ops[0].kind.unwrap().0, Kind::Once);
            assert!(ef.ops[0].params[0].held);
            assert!(ef.ops[1].kind.is_none());
            assert!(ef.ops[1].ret.is_none());
        }
        other => panic!("expected Effect, got {other:?}"),
    }
    // Limit
    match &file.items[1].kind {
        ItemKind::Limit(b) => {
            assert_eq!(b.name.name, "quiet");
            let [
                BoundTerm::Named(rt),
                BoundTerm::Parts {
                    names: Some(BoundNames::Except(es)),
                    ground: Some(g),
                    edges: Some(e),
                },
            ] = &b.expr.terms[..]
            else {
                panic!("expected a name and parts, got {:?}", b.expr.terms);
            };
            assert_eq!(rt.name.name, "realtime");
            assert_eq!(es.len(), 2);
            assert_eq!(es[1].to_string(), "io::Out");
            assert!(g.except);
            assert_eq!(
                g.admitted(),
                Ground::of(&[GroundAtom::Io, GroundAtom::Block]).complement()
            );
            assert_eq!(*e, Edges { a: true, s: false });
        }
        other => panic!("expected Limit, got {other:?}"),
    }
    // Struct
    match &file.items[2].kind {
        ItemKind::Struct(s) => {
            assert_eq!(s.on_abort.as_ref().unwrap().name, "clean");
            assert_eq!(s.tparams.len(), 2);
            assert_eq!(s.tparams[0].kind, TParamKind::Region);
            assert_eq!(s.attrs.len(), 3);
            assert!(s.drop.is_some());
            assert_eq!(s.drop.as_ref().unwrap().row.len(), 1);
            // Check `Box<L> in r`
            match &s.fields[0].ty.as_ref().unwrap().kind {
                TyKind::Box(inner, Some(reg)) => {
                    assert_eq!(reg.name, "r");
                    assert!(matches!(&inner.kind, TyKind::Named { region: None, .. }));
                }
                other => panic!("expected Box<L> in r, got {other:?}"),
            }
            // Check Fn type with `for<s>`, `row` with BoundDecl, `within`, `portable`
            match &s.fields[1].ty.as_ref().unwrap().kind {
                TyKind::Fn {
                    rparams,
                    params,
                    ret,
                    row,
                    limit,
                    portable,
                    ..
                } => {
                    assert_eq!(rparams.len(), 1);
                    assert_eq!(rparams[0].name, "s");
                    assert_eq!(params.len(), 1);
                    assert!(ret.is_some());
                    assert_eq!(row.len(), 1);
                    assert_eq!(row[0].region.as_ref().unwrap().name, "s");
                    assert_eq!(row[0].bound.kinds, vec![("alloc".to_string(), Kind::Tail)]);
                    assert_eq!(row[0].bound.attrs, vec![BoundAttr::Any, BoundAttr::Quiet]);
                    assert_eq!(
                        row[0].bound.row,
                        Some(vec![crate::syntax::BoundRowAtom::Name(
                            "Signal".to_string()
                        )])
                    );
                    let limit = limit.as_ref().expect("a limit");
                    assert!(matches!(
                        &limit.terms[..],
                        [BoundTerm::Parts {
                            names: None,
                            ground: None,
                            edges: Some(Edges { a: true, s: true }),
                        }]
                    ));
                    assert!(portable.is_some());
                }
                other => panic!("expected Fn ty, got {other:?}"),
            }
        }
        other => panic!("expected Struct, got {other:?}"),
    }
    // Trait
    match &file.items[3].kind {
        ItemKind::Trait(tr) => {
            assert_eq!(tr.name.name, "Ord");
            assert_eq!(tr.methods.len(), 3);
            assert_eq!(tr.methods[0].recv.unwrap().kind, RecvKind::Shared);
            assert_eq!(tr.methods[1].recv.unwrap().kind, RecvKind::Value);
            assert_eq!(tr.methods[2].recv.unwrap().kind, RecvKind::Mut);
        }
        other => panic!("expected Trait, got {other:?}"),
    }
    // Impl trait for ty
    match &file.items[4].kind {
        ItemKind::Impl(im) => {
            assert_eq!(im.tparams.len(), 1);
            assert_eq!(im.trait_.as_ref().unwrap().0.name.name, "Ord");
            assert_eq!(im.methods.len(), 2);
            assert!(im.methods[0].0);
            assert!(!im.methods[1].0);
            assert!(im.methods[1].1.recv.is_none());
        }
        other => panic!("expected Impl, got {other:?}"),
    }
    // Inherent impl
    match &file.items[5].kind {
        ItemKind::Impl(im) => {
            assert!(im.trait_.is_none());
            assert_eq!(im.methods.len(), 1);
        }
        other => panic!("expected inherent Impl, got {other:?}"),
    }
    // Handler
    match &file.items[6].kind {
        ItemKind::Handler(h) => {
            assert_eq!(h.name.name, "Sched");
            assert_eq!(h.fields.len(), 1);
            assert_eq!(h.attrs.len(), 5);
            assert_eq!(h.serves.as_ref().unwrap().name, "th");
            assert_eq!(h.clauses.len(), 1);
            assert_eq!(h.clauses[0].cont.as_ref().unwrap().name, "k");
            assert_eq!(
                h.finally.as_ref().unwrap().cap.as_ref().unwrap().name,
                "self_cap"
            );
        }
        other => panic!("expected Handler, got {other:?}"),
    }
    // Extern
    match &file.items[7].kind {
        ItemKind::Extern(ex) => {
            assert_eq!(ex.abi, Abi::CUnwind);
            assert_eq!(ex.name.name, "c_hook");
            assert_eq!(ex.row.as_ref().unwrap().len(), 1);
        }
        other => panic!("expected Extern, got {other:?}"),
    }
}

#[test]
fn expressions_precedence_disambiguation_and_all_forms() {
    let src = r#"fn all_exprs() -> Int with Alloc {
    let a: u32 = 255u8.wrap::<u32>();
    let b = 1 + 2 * 3 - 4 / 2 % 2 +% 1 -% 1 *% 2;
    let c = !true || false && 1 < 2 && 3 != 4;
    let d = -b;
    let mut_ref = &mut *&a;
    let f1 = |x| x + 1;
    let f2 = for<r> |x: &Int, y: Int| -> Int with Alloc in r { *x + y };
    let f3 = || 42;
    if (Foo { x: 1 }).x == 1 {
        ()
    } else if false {
        ()
    } else {
        ()
    }
    'outer: while a < 10 {
        'inner: for i in 0..=10 {
            if i == 5 {
                continue 'inner;
            }
            break 'outer;
        }
    }
    'lp: loop {
        break 'lp 1;
    }
    match &mut opt {
        Option::Some(v, _) => {
            *v += 1;
            *v -= 1;
            *v *= 2;
        },
        None => (),
        _ => (),
    }
    with s {
        with H::<Int>[s.alloc, s.free](1) {
            with c = H(2) {
                let bx = new[s.alloc] Node::<Int> { v: 1 };
                let v = try_op()?;
                let m = mod_a::func::<Int>[c](v);
                let pv = mod_a::CONST;
                shield {
                    wrapping {
                        par[th] idx in 0..4 {
                            forget a;
                            discard b;
                            destroy[s.free] bx;
                        }
                    }
                }
            }
        }
    }
    work() on_abort { destroy x; } on_abort y;
    return 0
}
"#;
    let file = parse_ok(src);
    let ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("expected fn");
    };
    // Verify loop labels stripped the leading `'`
    let while_stmt = &f.body.stmts[9];
    match while_stmt {
        Stmt::Expr(Expr {
            kind: ExprKind::While { label, body, .. },
            ..
        }) => {
            assert_eq!(label.as_ref().unwrap().name, "outer");
            match &body.tail.as_deref().unwrap().kind {
                ExprKind::For {
                    label: fl,
                    inclusive,
                    ..
                } => {
                    assert_eq!(fl.as_ref().unwrap().name, "inner");
                    assert!(*inclusive);
                }
                other => panic!("expected For, got {other:?}"),
            }
        }
        other => panic!("expected While, got {other:?}"),
    }

    // Verify `with` forms
    let with_stmt = &f.body.stmts[12];
    let Stmt::Expr(Expr {
        kind:
            ExprKind::With {
                binder: b1,
                target: t1,
                targs: ta1,
                caps: c1,
                args: a1,
                body: body1,
            },
        ..
    }) = with_stmt
    else {
        panic!("expected outer with");
    };
    assert!(b1.is_none());
    assert_eq!(t1[0].name, "s");
    assert!(ta1.is_none() && c1.is_none() && a1.is_none());

    let Stmt::Expr(Expr {
        kind:
            ExprKind::With {
                binder: b2,
                target: t2,
                targs: ta2,
                caps: c2,
                args: a2,
                body: body2,
            },
        ..
    }) = &body1
        .tail
        .as_ref()
        .map(|e| Stmt::Expr((**e).clone()))
        .unwrap()
    else {
        panic!("expected second with");
    };
    assert!(b2.is_none());
    assert_eq!(t2[0].name, "H");
    assert_eq!(ta2.as_ref().unwrap().len(), 1);
    assert_eq!(
        c2.as_ref().unwrap()[0].kind,
        CapArgKind::Region("s".to_string(), RegionCap::Alloc)
    );
    assert_eq!(a2.as_ref().unwrap().len(), 1);

    let ExprKind::With { binder: b3, .. } = &body2.tail.as_ref().unwrap().kind else {
        panic!("expected third with");
    };
    assert_eq!(b3.as_ref().unwrap().name, "c");
}

#[test]
fn bounds_within_and_envelopes() {
    let src = r#"fn hot(xs: Int, f: fn() -> Int within quiet + edges {} portable) -> Int with Alloc {
    1 + within realtime + names only {} { xs }
}
"#;
    let file = parse_ok(src);
    let ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("expected fn");
    };
    let TyKind::Fn {
        limit, portable, ..
    } = &f.params[1].ty.as_ref().unwrap().kind
    else {
        panic!("expected a fn type");
    };
    assert!(portable.is_some());
    let limit = limit.as_ref().expect("a limit");
    assert!(
        matches!(&limit.terms[..], [BoundTerm::Named(q), BoundTerm::Parts {
        names: None,
        ground: None,
        edges: Some(Edges { a: false, s: false }),
    }] if q.name.name == "quiet")
    );
    // The bound's `+` joins its terms; the block ends it.
    let tail = f.body.tail.as_deref().expect("a tail");
    let ExprKind::Binary(_, _, rhs) = &tail.kind else {
        panic!("expected `1 + within …`, got {tail:?}");
    };
    let ExprKind::Within(b, _) = &rhs.kind else {
        panic!("expected within, got {rhs:?}");
    };
    assert!(
        matches!(&b.terms[..], [BoundTerm::Named(_), BoundTerm::Parts {
        names: Some(BoundNames::Only(es)),
        ground: None,
        edges: None,
    }] if es.is_empty())
    );
    // A component keyword names no limit; a limit needs a component or a name.
    for (src, want) in [
        ("limit names = ground {};", "`names` is a limit component"),
        ("limit b = ground {heap, oops};", "a ground atom"),
        ("limit b = ;", "a limit (a `limit` name"),
        ("limit b = names some {};", "`any`, `only` or `except`"),
    ] {
        let (_, errors) = parse(FILE, src);
        assert!(
            errors.iter().any(|e| e.msg.contains(want)),
            "{src}: {errors:#?}"
        );
    }
}

/// A `fn` type's row ends at a comma no atom follows (reference.md §2.7): a parameter's or
/// field's `name :`, a built-in type, `&`, a closing `)` or `>`; inside parentheses a named atom
/// goes on. An error just past such a comma says the row ended there.
#[test]
fn fn_type_row_ends_where_no_atom_follows() {
    /// The row of the `fn` type `t` is or holds first, if any.
    fn row(t: &Ty) -> Option<Vec<&str>> {
        fn name(a: &RowAtom) -> &str {
            a.name.as_ref().unwrap_or(&a.atom.name).name.as_str()
        }
        match &t.kind {
            TyKind::Fn { row, .. } | TyKind::DynFn { row, .. } => {
                Some(row.iter().map(name).collect())
            }
            TyKind::Tuple(ts) | TyKind::Named { args: ts, .. } => ts.first().and_then(row),
            TyKind::Box(ty, _) | TyKind::Borrow { ty, .. } => row(ty),
            _ => None,
        }
    }
    let src = "struct S { f: fn() with Alloc, Panic, g: Int }
fn f(p: Int, item: fn(&mut P) -> Int with Alloc, Panic, close: Sym, last: fn() with Io,) {}
fn g(t: (fn() with Io, &Int), u: Option<fn() with Io,>, v: (fn() with Io, Int), w: (fn() with a: Io, b: Io), x: &fn() with Io, y: Box<dyn Fn() with Io>) {}
";
    let file = parse_ok(src);
    let ItemKind::Struct(s) = &file.items[0].kind else {
        panic!("expected struct");
    };
    assert_eq!(s.fields.len(), 2);
    assert_eq!(
        row(s.fields[0].ty.as_ref().unwrap()).unwrap(),
        ["Alloc", "Panic"]
    );
    let params = |i: usize| -> Vec<Vec<&str>> {
        let ItemKind::Fn(f) = &file.items[i].kind else {
            panic!("expected fn");
        };
        f.params
            .iter()
            .filter_map(|p| row(p.ty.as_ref()?))
            .collect()
    };
    assert_eq!(params(1), [vec!["Alloc", "Panic"], vec!["Io"]]);
    assert_eq!(
        params(2),
        [
            vec!["Io"],
            vec!["Io"],
            vec!["Io"],
            vec!["a", "b"],
            vec!["Io"],
            vec!["Io"],
        ]
    );
    // A comma before `;` or a body's `{` is the row's own, as an item row's is.
    parse_ok("trait T {\n    fn m(&self) -> fn() -> Int with Panic,;\n}\n");
    parse_ok("fn k() -> fn() -> Int with Panic, {\n    || 1\n}\n");
    for (src, ended) in [
        ("fn h(g: fn() with Io, &Int) {}", true),
        ("fn h(g: fn() with Io, 3) {}", true),
        ("fn h(g: Int, &Int) {}", false),
    ] {
        let (_, errors) = parse(FILE, src);
        let says = errors
            .iter()
            .any(|e| e.msg.contains("the row before the comma ended there"));
        assert_eq!(says, ended, "{src}: {errors:#?}");
        assert!(!errors.is_empty(), "{src}");
    }
}

/// `names any` is a limit component of its own (surface.md §11), and `within` opens a block
/// only before a limit's name: elsewhere it is an identifier.
#[test]
fn names_any_and_within_as_an_identifier() {
    let file = parse_ok("limit b = names any;");
    let ItemKind::Limit(b) = &file.items[0].kind else {
        panic!("expected a limit");
    };
    assert!(matches!(
        &b.expr.terms[..],
        [BoundTerm::Parts {
            names: Some(BoundNames::Any),
            ground: None,
            edges: None,
        }]
    ));
    let file = parse_ok("fn f(within: Int) -> Int { within }");
    let ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("expected fn");
    };
    let tail = f.body.tail.as_deref().expect("a tail");
    assert!(
        matches!(&tail.kind, ExprKind::Name(v) if v.name == "within"),
        "{tail:?}"
    );
}

/// `??` is one token below `||` and above a range, right-associative; two `?` in a row stay
/// two propagations only when separated, and `??` never starts a hole.
#[test]
fn coalesce_precedence_associativity_and_tokens() {
    fn shape(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Name(n) => n.name.clone(),
            ExprKind::Coalesce { lhs, rhs, .. } => format!("({} ?? {})", shape(lhs), shape(rhs)),
            ExprKind::Binary(BinOp::Or, a, b) => format!("({} || {})", shape(a), shape(b)),
            ExprKind::Binary(BinOp::Add, a, b) => format!("({} + {})", shape(a), shape(b)),
            ExprKind::Range { lo, hi, .. } => format!("({}..{})", shape(lo), shape(hi)),
            ExprKind::Try(a) => format!("{}?", shape(a)),
            other => panic!("unexpected {other:?}"),
        }
    }
    let cases = [
        ("a ?? b ?? c", "(a ?? (b ?? c))"),
        ("a || b ?? c || d", "((a || b) ?? (c || d))"),
        ("a ?? b + c", "(a ?? (b + c))"),
        ("a ?? b..c ?? d", "((a ?? b)..(c ?? d))"),
        ("(a ?? b) ?? c", "((a ?? b) ?? c)"),
        ("a? ?? b", "(a? ?? b)"),
        ("a ??b", "(a ?? b)"),
        ("(a?)?", "a??"),
        ("a? ?", "a??"),
    ];
    for (src, want) in cases {
        let text = format!("fn f() -> Int {{ {src} }}");
        let file = parse_ok(&text);
        let ItemKind::Fn(f) = &file.items[0].kind else {
            panic!("expected fn");
        };
        let tail = f.body.tail.as_deref().expect("a tail");
        assert_eq!(shape(tail), want, "{src}");
    }
    let (_, errors) = parse(FILE, "fn f() -> Int { a?? }");
    assert!(!errors.is_empty(), "`a??` wants a right operand");
}

/// A `}` left out before an `impl` is reported once, at the `impl`, which then parses as the
/// item it is: an `impl` starts a declaration where recovery resynchronises.
#[test]
fn recovery_stops_at_an_impl() {
    let src = "struct S {}\nfn f() {\n    let x = 1;\nimpl S {\n    fn m(&self) {}\n}\n";
    let (cst, errors) = parse(FILE, src);
    assert_eq!(cst.text(src), src);
    assert_eq!(errors.len(), 1, "errors: {errors:#?}");
    assert_eq!(errors[0].span.lo, src.find("impl").unwrap() as u32);
    let ast = build(FILE, src, &cst).expect("no reserved identifier");
    assert!(
        matches!(&ast.items.last().unwrap().kind, ItemKind::Impl(_)),
        "{:?}",
        ast.items
    );
}

#[test]
fn error_recovery_reports_multiple_errors_at_expected_offsets() {
    let src = "fn bad1( { }\nfn bad2() { let x = ; }\nfn good() -> Int { 42 }\n";
    let (cst, errors) = parse(FILE, src);
    assert_eq!(cst.text(src), src);
    assert_eq!(errors.len(), 2, "errors: {errors:#?}");
    assert_eq!(errors[0].rule, SRule::Parse);
    assert_eq!(errors[0].span.lo, 9); // `{` after `fn bad1(`
    assert_eq!(errors[1].rule, SRule::Parse);
    assert_eq!(errors[1].span.lo, 33); // `;` after `let x = `

    let ast = build(FILE, src, &cst).expect("no reserved identifier");
    assert_eq!(ast.items.len(), 2); // bad2 (with recovered stmt) and good
    assert!(matches!(&ast.items.last().unwrap().kind, ItemKind::Fn(f) if f.name.name == "good"));
    assert_eq!(ast.items.last().unwrap().span, sp(37, 60));
    if let ItemKind::Fn(f) = &ast.items.last().unwrap().kind {
        assert_eq!(f.body.span, sp(54, 60));
        assert_eq!(f.body.end, sp(59, 60));
    }

    // Lexer errors (bad character, bad suffix, unterminated string) + parser recovery. A string
    // literal may span lines, so an unterminated one runs to the end of the file.
    let lex_bad = "fn b() -> Int { 7 }\nfn a() { let x = 12u99; let y = $; let z = \"unterm\n}";
    let (cst2, errs2) = parse(FILE, lex_bad);
    assert_eq!(cst2.text(lex_bad), lex_bad);
    assert!(
        errs2
            .iter()
            .any(|e| e.msg == "unknown integer suffix `u99`" && e.span == sp(37, 42))
    );
    assert!(
        errs2
            .iter()
            .any(|e| e.msg == "unexpected character '$'" && e.span == sp(52, 53))
    );
    assert!(
        errs2
            .iter()
            .any(|e| e.msg == "unterminated string literal" && e.span == sp(63, 72))
    );
    // The parser meeting the rejected `$` adds no error of its own there.
    assert_eq!(
        errs2.iter().filter(|e| e.span.lo == 52).count(),
        1,
        "{errs2:?}"
    );
    let ast2 = build(FILE, lex_bad, &cst2).expect("no reserved identifier");
    assert!(matches!(&ast2.items[0].kind, ItemKind::Fn(f) if f.name.name == "b"));
}

/// `parse_item` gives the node of tokens holding one item and no error, else `None`: two items,
/// or one with an error inside.
#[test]
fn an_item_parses_alone_or_not_at_all() {
    use super::super::lex::lex;
    let one = |src: &str| super::parse_item(src, lex(FILE, src).0);
    assert!(one("fn a() -> Int { 1 }").is_some());
    assert!(one("fn a() {}\nfn b() {}").is_none());
    assert!(one("fn a() -> Int { 1 + }").is_none());
}

#[test]
fn byte_literals_are_integers_of_their_byte() {
    use super::super::lex::{TokenKind, lex};
    let ok = [
        ("b'0'", 48),
        ("b' '", 32),
        ("b'~'", 126),
        ("b'\\n'", 10),
        ("b'\\r'", 13),
        ("b'\\t'", 9),
        ("b'\\0'", 0),
        ("b'\\\\'", 92),
        ("b'\\''", 39),
        ("b'\\\"'", 34),
        ("b'\\x7f'", 127),
        ("b'\\xFF'", 255),
    ];
    for (src, want) in ok {
        let (toks, errs) = lex(FILE, src);
        assert!(errs.is_empty(), "{src}: {errs:?}");
        assert_eq!(toks[0].kind, TokenKind::Int(want, None), "{src}");
        assert_eq!(toks[0].text(src), src);
    }
    // A malformed literal is one error token up to its closing quote, and the rest still lexes.
    for src in ["b'ab' x", "b'' x", "b'\\q' x", "b'\\x4' x", "b'é' x", "b'"] {
        let (toks, errs) = lex(FILE, src);
        assert_eq!(errs.len(), 1, "{src:?}: {errs:?}");
        assert_eq!(toks[0].kind, TokenKind::Error, "{src:?}");
        let text: String = toks.iter().map(|t| t.text(src)).collect();
        assert_eq!(text, src, "lossless");
    }
    // `b` followed by anything but a quote is an identifier.
    let (toks, _) = lex(FILE, "b 'l");
    assert_eq!(toks[0].kind, TokenKind::Ident);
}

#[test]
fn char_literals_lex_as_core_w_does() {
    use super::super::lex::{TokenKind, lex};
    for (src, want) in [
        ("'a'", 'a'),
        ("'\\''", '\''),
        ("'é'", 'é'),
        ("'\\u{1F600}'", '😀'),
    ] {
        let (toks, errs) = lex(FILE, src);
        assert!(errs.is_empty(), "{src}: {errs:?}");
        assert_eq!(toks[0].kind, TokenKind::Char(want), "{src}");
        assert_eq!(toks[0].text(src), src);
    }
    // `'a` alone is a label, and `b'a'` still a byte.
    assert_eq!(lex(FILE, "'outer: x").0[0].kind, TokenKind::Label);
    assert_eq!(lex(FILE, "'a x").0[0].kind, TokenKind::Label);
    assert_eq!(lex(FILE, "b'a'").0[0].kind, TokenKind::Int(97, None));
    // A malformed literal is one error token through its closing quote, reported once, and the
    // rest still lexes: the quote opens no second literal.
    for src in [
        "'' x",
        "''' x",
        "'ab' x",
        "'\\q' x",
        "'\\x80' x",
        "'\\u{D800}' x",
        "'\\u{110000}' x",
    ] {
        let (toks, errs) = lex(FILE, src);
        assert_eq!(errs.len(), 1, "{src:?}: {errs:?}");
        assert_eq!(toks[0].kind, TokenKind::Error, "{src:?}");
        assert_eq!(toks[0].text(src), &src[..src.len() - 2], "{src:?}");
        let text: String = toks.iter().map(|t| t.text(src)).collect();
        assert_eq!(text, src, "lossless");
    }
}

#[test]
fn radix_literals_separators_and_nested_block_comments() {
    use super::super::lex::{TokenKind, lex};
    use crate::syntax::IntTy;
    let ok = [
        ("0xff", 255, None),
        ("0xFF_FFu16", 0xffff, Some(IntTy::U16)),
        ("0o755", 0o755, None),
        ("0b1010_1010u8", 0b1010_1010, Some(IntTy::U8)),
        ("1_000_000", 1_000_000, None),
        ("0x_1", 1, None),
        ("010", 10, None),
        ("0xffffffffffffffffu64", u64::MAX, Some(IntTy::U64)),
    ];
    for (src, want, suffix) in ok {
        let (toks, errs) = lex(FILE, src);
        assert!(errs.is_empty(), "{src}: {errs:?}");
        assert_eq!(toks[0].kind, TokenKind::Int(want, suffix), "{src}");
        assert_eq!(toks[0].text(src), src);
    }
    // A bad literal is one error token reported once, by the lexer only.
    for (src, msg) in [
        ("0b102", "`2` is not a binary digit"),
        ("0o8", "`8` is not an octal digit"),
        ("0x", "a hexadecimal literal needs a digit after its prefix"),
        ("0b1f32", "unknown integer suffix `f32`"),
        ("0x1_0000_0000_0000_0000", "integer literal out of range"),
    ] {
        let text = format!("fn f() -> Int {{ {src} }}");
        let (_, errs) = parse(FILE, &text);
        assert_eq!(errs.len(), 1, "{src}: {errs:?}");
        assert_eq!(errs[0].msg, msg, "{src}");
    }
    // Block comments nest, are one trivia token, and one left open is an error to the end.
    let src = "/* a /* b */ c */x";
    let (toks, errs) = lex(FILE, src);
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(toks[0].kind, TokenKind::Trivia);
    assert_eq!(toks[0].text(src), "/* a /* b */ c */");
    assert_eq!(toks[1].kind, TokenKind::Ident);
    let src = "x /* a /* b */";
    let (toks, errs) = lex(FILE, src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].msg, "unterminated block comment");
    let text: String = toks.iter().map(|t| t.text(src)).collect();
    assert_eq!(text, src, "lossless");
}
#[test]
fn comparison_chains_and_struct_disambiguation() {
    // A chain of one direction parses; directions, `==` and `in` do not mix (surface.md §5).
    parse_ok("fn f() -> Bool { 1 < 2 <= 3 && 3 >= 2 > 1 && 1 in 0..2 && 1 in 0..=1 }");
    for (src, msg) in [
        ("1 < 2 > 3", "runs one way"),
        ("1 >= 2 <= 3", "runs one way"),
        ("1 == 2 == 3", "do not chain"),
        ("1 < 2 != 3", "do not chain"),
        ("1 < 2 in 0..3", "`in` does not chain"),
        ("1 in 0..3 < 2", "does not chain"),
        ("1 in 0..3 in 0..2", "does not chain"),
        ("1 in r", "`in` tests a range"),
    ] {
        let (_, errs) = parse(FILE, &format!("fn f(r: Int) -> Bool {{ {src} }}"));
        assert_eq!(errs.len(), 1, "{src}: {errs:?}");
        assert!(errs[0].msg.contains(msg), "{src}: {errs:?}");
    }

    // In `if Cond { ... }`, `Cond` is a variable, `{ ... }` is the `then` block.
    let ast = parse_ok("fn f() { if Cond { 1; } }");
    let ItemKind::Fn(f) = &ast.items[0].kind else {
        panic!();
    };
    let ExprKind::If { cond, .. } = &f.body.tail.as_deref().unwrap().kind else {
        panic!();
    };
    assert!(matches!(&cond.kind, ExprKind::Name(id) if id.name == "Cond"));
}

#[test]
fn max_nesting_is_bounded() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let depth = crate::syntax::MAX_NESTING as usize + 10;
            for (open, close) in [("{ ", "}"), ("with H; ", "")] {
                let src = format!(
                    "fn f() {{ {}{} }} fn g() {{ let y = ; }}",
                    open.repeat(depth),
                    close.repeat(depth)
                );
                let (cst, errs) = parse(FILE, &src);
                assert_eq!(cst.text(&src), src);
                assert_eq!(
                    errs.iter()
                        .filter(|e| e.msg.contains("nesting too deep"))
                        .count(),
                    1,
                    "{errs:#?}"
                );
                assert!(errs.last().unwrap().span.lo as usize > src.find("fn g").unwrap());
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Doc comments (surface.md §15): `//!` lines before the first item document the module, a
/// `///` run goes inside the node of the member after it (item, field, op, method) without
/// moving its span, `////` and a run before a statement are comments, and the tree stays
/// lossless and formats unchanged.
#[test]
fn doc_comments_attach_to_the_member_after_them() {
    use super::super::cst::SyntaxKind as K;
    use super::super::lex::{DocKind, TokenKind, lex};
    let src = "//! Mod.\n//! Two.\n\n/// Item.\n///\n/// More.\n#[on_abort = g]\npub struct S: linear {\n    /// Field.\n    x: Int,\n}\n\n//// Not doc.\nfn f() {\n    /// Dangling.\n    let x = 1;\n}\n\n/// Op host.\n// a note\neffect E {\n    /// Op.\n    once fn op();\n}\n\nimpl S {\n    /// M.\n    pub fn m(&self) {}\n}\n/// Trailing.\n";
    let (toks, _) = lex(FILE, src);
    let kinds: Vec<TokenKind> = toks.iter().map(|t| t.kind).collect();
    assert!(kinds.contains(&TokenKind::Doc(DocKind::Inner)));
    let (root, errs) = parse(FILE, src);
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(root.text(src), src, "lossless");
    assert_eq!(root.module_doc(src).as_deref(), Some("Mod.\nTwo."));
    let items: Vec<_> = root.child_nodes().collect();
    let [s, f, e, i] = items.as_slice() else {
        panic!("{items:?}");
    };
    assert_eq!(s.doc(src).as_deref(), Some("Item.\n\nMore."));
    assert_eq!(
        s.lo as usize,
        src.find("#[on_abort").expect("attr"),
        "span unmoved"
    );
    let field = s.child_node(K::Param).expect("field");
    assert_eq!(field.doc(src).as_deref(), Some("Field."));
    assert_eq!(f.doc(src), None, "`////` is a comment");
    assert_eq!(e.doc(src).as_deref(), Some("Op host."), "a comment between");
    let op = e.child_node(K::Op).expect("op");
    assert_eq!(op.doc(src).as_deref(), Some("Op."));
    let at = src.find("op()").expect("op name") as u32;
    assert_eq!(root.documented_at(at).map(|n| n.kind), Some(K::Op));
    let m = i.child_node(K::ImplMethod).expect("method");
    assert_eq!(m.doc(src).as_deref(), Some("M."));
    let formatted = crate::surface::read::format::format(src).ok();
    assert_eq!(formatted.as_deref(), Some(src), "canonical");
}

/// A `///` line after a member's first token documents nothing: a member's doc comment is the
/// run before that token alone (surface.md §15), which `weir doc`, hover and the doc tests read.
#[test]
fn a_doc_line_inside_a_member_is_not_its_doc() {
    let src = "pub /// Not its doc.\nfn f() {}\n";
    let (root, errs) = parse(FILE, src);
    assert!(errs.is_empty(), "{errs:?}");
    let f = root.child_nodes().next().expect("fn");
    assert_eq!(f.doc(src), None);
    assert_eq!(f.doc_tokens().count(), 0);
}

/// A chain is a fact per adjacent pair, at that pair's text; a membership two, at its own.
#[test]
fn fact_chains_and_memberships_split_into_facts_at_their_pairs() {
    let src = "fn f(i: usize, j: usize, n: usize) requires 0 <= i < j <= n, j in 1..=n ensures result in 0..N { 0 }\n";
    let file = parse_ok(src);
    let ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("a function first")
    };
    let shown = |fs: &[Fact]| -> Vec<String> {
        (fs.iter())
            .map(|x| {
                format!(
                    "{:?} {}",
                    x.op,
                    &src[x.span.lo as usize..x.span.hi as usize]
                )
            })
            .collect()
    };
    let want = [
        "Le 0 <= i",
        "Lt i < j",
        "Le j <= n",
        "Ge j in 1..=n",
        "Le j in 1..=n",
    ];
    assert_eq!(shown(&f.requires), want);
    assert_eq!(
        f.requires[2].lhs, f.requires[1].rhs,
        "a middle term is both pairs'"
    );
    assert_eq!(
        shown(&f.ensures[0].facts),
        ["Ge result in 0..N", "Lt result in 0..N"]
    );
}

/// A fact term splits once at its `+`, `-` and unary `-`, parenthesised or not: one place read
/// with a plus sign, the literals summed, and each other operand alone a signed `const`, in
/// written order: a path is named, a clause's name or a type parameter no constant reads, and any
/// other operand lifted with its own text (surface.md §3 "Fact terms").
#[test]
fn fact_terms_split_into_signed_operands() {
    let src = "fn f<T>(i: usize, j: usize) -> usize requires j < A + i - (B - 2) * 3 - -C + 4 - m::D - u64::MAX - i - T::K + (j * 2 - 1) { j }\n";
    let file = parse_ok(src);
    let lifted: Vec<(&str, &Lifted)> = (file.items.iter())
        .filter_map(|it| match &it.kind {
            ItemKind::Const(c) => Some((c.name.name.as_str(), c.lifted.as_ref()?)),
            _ => None,
        })
        .collect();
    let ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("a function first")
    };
    let rhs = &f.requires[0].rhs;
    let place = rhs.place.as_ref().expect("a place");
    assert!(matches!(&place.root, PlaceRoot::Value(id) if id.name == "i"));
    assert_eq!(rhs.offset, 3);
    let shown: Vec<String> = (rhs.consts.iter())
        .map(|(sign, k)| {
            let s = if *sign == crate::syntax::Sign::Plus {
                '+'
            } else {
                '-'
            };
            let k = match k {
                TermConst::Named(path) => (path.iter().map(|i| i.name.as_str()))
                    .collect::<Vec<_>>()
                    .join("::"),
                TermConst::Lifted(id) => {
                    let (_, l) = lifted.iter().find(|(n, _)| *n == id.name).expect("lifted");
                    format!("[{}]", l.shown)
                }
                TermConst::Unreachable(id) => format!("!{}", id.name),
            };
            format!("{s}{k}")
        })
        .collect();
    let want = [
        "+A",
        "-[(B - 2) * 3]",
        "+C",
        "-m::D",
        "-[u64::MAX]",
        "-!i",
        "-!T",
        "+[j * 2]",
    ];
    assert_eq!(shown, want);
    // Of the lifted operands' names, only `j`'s is one no constant reads.
    let spans: Vec<Vec<&str>> = (lifted.iter())
        .map(|(_, l)| match &l.from {
            LiftedFrom::Fact { unreachable } => (unreachable.iter())
                .map(|s| &src[s.lo as usize..s.hi as usize])
                .collect(),
            LiftedFrom::Len | LiftedFrom::Check | LiftedFrom::Default | LiftedFrom::Block => {
                panic!("a fact's")
            }
        })
        .collect();
    assert_eq!(spans, [vec![], vec![], vec!["j"]]);
}

/// A `fn` type closes its `portable` slot once it writes `portable`: a second one after the
/// chain is the enclosing type's (owner answer B3).
#[test]
fn a_second_portable_after_a_fn_type_is_the_enclosing_ones() {
    let file = parse_ok("fn f(p: fn() -> fn() -> Int portable portable) {}\n");
    let ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("expected fn");
    };
    let TyKind::Fn { ret, portable, .. } = &f.params[0].ty.as_ref().unwrap().kind else {
        panic!("expected a fn type");
    };
    assert!(portable.is_some(), "the outer type's");
    let TyKind::Fn { portable, .. } = &ret.as_deref().unwrap().kind else {
        panic!("expected a fn result");
    };
    assert!(portable.is_some(), "the inner type's");
}

/// A function's result type ends in a `fn` type through a borrow too, and only through `fn`
/// types and borrows: a `within` left over after `&fn() -> T within L` is refused, one after a
/// `dyn Fn` result (no `fn` type) is the function's.
#[test]
fn a_leftover_within_is_refused_only_after_a_trailing_fn_type() {
    let (_, errors) = parse(
        FILE,
        "fn mk(x: &Int) -> &fn() -> Int within nodiv within realtime { x }\n",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.msg.contains("parenthesise the return type")),
        "{errors:#?}"
    );
    parse_ok("fn mk() -> dyn Fn() -> Int within realtime { 1 }\n");
}
