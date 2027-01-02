//! Unit tests for surface lowering (surface.md §3, §4, §5, §7, §8).

use super::super::{SRule, read::ast};
use super::{Lowered, lower};
use crate::print;
use crate::syntax::{self, BoundDecl, FileId, IntTy, ItemId, Kind, Program, SourceMap, Span};

const FILE: FileId = FileId::ENTRY;

fn sp(lo: u32, hi: u32) -> Span {
    Span {
        file: FILE,
        item: ItemId::FILE,
        lo,
        hi,
    }
}

fn id(name: &str) -> ast::Ident {
    ast::Ident {
        name: name.to_string(),
        span: sp(1, 2),
    }
}

fn reg(name: &str) -> ast::Region {
    ast::Region {
        name: name.to_string(),
        span: sp(1, 2),
    }
}

fn ty(kind: ast::TyKind) -> ast::Ty {
    ast::Ty {
        kind,
        span: sp(1, 2),
    }
}

fn ty_named(name: &str, args: Vec<ast::Ty>, region: Option<&str>) -> ast::Ty {
    ty(ast::TyKind::Named {
        path: vec![id(name)],
        args,
        region: region.map(reg),
    })
}

fn ty_borrow(mutable: bool, inner: ast::Ty) -> ast::Ty {
    ty(ast::TyKind::Borrow {
        mutable,
        ty: Box::new(inner),
        origins: None,
    })
}

fn param(name: &str, t: ast::Ty) -> ast::Param {
    ast::Param {
        name: id(name),
        ty: Some(t),
        out: false,
        mutable: false,
        public: false,
        default: None,
        span: sp(1, 2),
    }
}

fn ratom(
    name: Option<&str>,
    atom: &str,
    targs: Vec<ast::Ty>,
    region: Option<&str>,
) -> ast::RowAtom {
    ast::RowAtom {
        name: name.map(id),
        atom: ast::QualName::bare(id(atom)),
        targs,
        region: region.map(reg),
        bound: BoundDecl::default(),
        reserve: false,
        span: sp(1, 2),
        with: sp(0, 1),
        gap: None,
        comma: None,
        by: None,
    }
}

fn expr(kind: ast::ExprKind) -> ast::Expr {
    ast::Expr {
        kind,
        span: sp(1, 2),
    }
}

fn var(name: &str) -> ast::Expr {
    expr(ast::ExprKind::Name(id(name)))
}

fn int(n: u64) -> ast::Expr {
    expr(ast::ExprKind::Int(n, None))
}

fn int_fixed(n: u64, it: IntTy) -> ast::Expr {
    expr(ast::ExprKind::Int(n, Some(it)))
}

fn str_lit(s: &str) -> ast::Expr {
    expr(ast::ExprKind::Str(s.to_string()))
}

fn call(callee: &str, args: Vec<ast::Expr>) -> ast::Expr {
    expr(ast::ExprKind::Call {
        callee: Box::new(var(callee)),
        targs: None,
        caps: None,
        args,
    })
}

fn method_call(recv: ast::Expr, m: &str, args: Vec<ast::Expr>) -> ast::Expr {
    expr(ast::ExprKind::MethodCall {
        recv: Box::new(recv),
        method: id(m),
        targs: None,
        args,
    })
}

fn bin(op: ast::BinOp, l: ast::Expr, r: ast::Expr) -> ast::Expr {
    expr(ast::ExprKind::Binary(op, Box::new(l), Box::new(r)))
}

fn block(stmts: Vec<ast::Stmt>, tail: Option<ast::Expr>) -> ast::Block {
    ast::Block {
        stmts,
        tail: tail.map(Box::new),
        span: sp(1, 2),
        end: sp(2, 2),
    }
}

/// The braces `{ name: value }` of a literal.
fn field_init(name: &str, value: ast::Expr) -> ast::FieldInits {
    ast::FieldInits {
        fields: vec![ast::FieldInit {
            name: id(name),
            value,
        }],
        base: None,
    }
}

fn let_(name: &str, t: Option<ast::Ty>, init: ast::Expr) -> ast::Stmt {
    ast::Stmt::Let {
        name: id(name),
        ty: t,
        init,
        span: sp(1, 2),
    }
}

/// An item numbered `lo`: it covers every node the helpers build (`sp(1, 2)`), as a parsed
/// item covers its own, and ends at its own offset so no two items share a span.
fn item(lo: u32, kind: ast::ItemKind) -> ast::Item {
    ast::Item {
        public: false,
        test: None,
        kind,
        span: sp(0, lo + 10),
    }
}

fn parse_prelude() -> Program {
    super::super::parsed_prelude(&mut SourceMap::default())
}

fn check_expr_ids_and_types(lowered: &Lowered) {
    use std::collections::HashSet;
    use syntax::{Block, Child};

    fn visit_block(b: &Block, seen: &mut HashSet<syntax::ExprId>, types: &super::super::ExprTypes) {
        visit(Child::Block(b), seen, types);
    }

    fn visit(n: Child<'_>, seen: &mut HashSet<syntax::ExprId>, types: &super::super::ExprTypes) {
        if let Child::Expr(e) = n {
            assert!(seen.insert(e.id), "duplicate ExprId {:?}", e.id);
            assert!(
                types.get(e.id).is_some(),
                "missing type for ExprId {:?}",
                e.id
            );
        }
        n.children(|c| visit(c, seen, types));
    }

    let mut seen = HashSet::new();
    for f in lowered.program.fns.iter().filter(|f| f.span.file == FILE) {
        visit_block(&f.body, &mut seen, &lowered.types);
    }
    for x in lowered
        .program
        .externs
        .iter()
        .filter(|x| x.span.file == FILE)
    {
        if let Some(b) = &x.body {
            visit_block(b, &mut seen, &lowered.types);
        }
    }
    for h in lowered
        .program
        .handlers
        .iter()
        .filter(|h| h.span.file == FILE)
    {
        for c in &h.clauses {
            visit_block(&c.body, &mut seen, &lowered.types);
        }
        if let Some(fb) = &h.finally {
            visit_block(fb, &mut seen, &lowered.types);
        }
    }
    for s in lowered
        .program
        .structs
        .iter()
        .filter(|s| s.span.file == FILE)
    {
        if let Some(d) = &s.drop {
            visit_block(&d.body, &mut seen, &lowered.types);
        }
    }
}

fn lower_and_print(items: Vec<ast::Item>) -> (Lowered, String) {
    let prelude = parse_prelude();
    let file = ast::File {
        file: FILE,
        uses: Vec::new(),
        bodies: ast::Bodies::Parse,
        refused: Vec::new(),
        items,
    };
    let lowered = (lower(
        &[],
        &SourceMap::default(),
        &[file],
        prelude,
        &Default::default(),
        &Default::default(),
        super::Std::Whole,
        &[],
    )
    .3)
        .unwrap_or_else(|f| panic!("lowering failed: {:?}", f.errors));
    check_expr_ids_and_types(&lowered);
    let text = print::program(&lowered.program);
    (lowered, text)
}

fn check_core(text: &str) {
    let analysis = crate::Analysis::new("test.w", text);
    let report = analysis.report().unwrap_or_else(|e| {
        panic!(
            "Core W parse failed on:\n{text}\nerror: {}",
            analysis.sources().show(e)
        )
    });
    assert!(
        report.diags.is_empty(),
        "Core W check diagnostics on:\n{text}\ndiags: {:?}",
        report.diags
    );
}

#[test]
fn reference_elaboration_1() {
    // struct File: destruct { fd: Int } drop { event("close") }
    // fn work(f: &File) -> Int with t: Throw { if f.fd > 1 { t.throw("bad") } else { f.fd } }
    // fn main() -> Int with Throw {
    //     let f = File { fd: 1 };
    //     let n = work(&f);
    //     n
    // }
    let file_struct = item(
        1,
        ast::ItemKind::Struct(ast::Struct {
            exported: false,
            on_abort: None,
            name: id("File"),
            tparams: Vec::new(),
            attrs: vec![(ast::Attr::Destruct, sp(1, 2))],
            fields: vec![param("fd", ty(ast::TyKind::Int))],
            invariant: Vec::new(),
            unsafe_portable: None,
            align: None,
            drop: Some(ast::DropGlue {
                within: None,
                row: Vec::new(),
                body: block(Vec::new(), Some(call("event", vec![str_lit("close")]))),
                span: sp(1, 2),
            }),
        }),
    );

    let f_fd = expr(ast::ExprKind::Field(Box::new(var("f")), id("fd")));
    let work_body = expr(ast::ExprKind::If {
        cond: Box::new(bin(ast::BinOp::Gt, f_fd.clone(), int(1))),
        then: block(
            Vec::new(),
            Some(method_call(var("t"), "throw", vec![str_lit("bad")])),
        ),
        els: Some(Box::new(expr(ast::ExprKind::Block(block(
            Vec::new(),
            Some(f_fd),
        ))))),
    });
    let work_fn = item(
        20,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("work"),
            tparams: Vec::new(),
            recv: None,
            params: vec![param(
                "f",
                ty_borrow(false, ty_named("File", Vec::new(), None)),
            )],
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            row: vec![ratom(Some("t"), "Throw", Vec::new(), None)],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(Vec::new(), Some(work_body)),
        }),
    );

    let main_fn = item(
        40,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("main"),
            tparams: Vec::new(),
            recv: None,
            params: Vec::new(),
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            row: vec![ratom(None, "Throw", Vec::new(), None)],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                vec![
                    let_(
                        "f",
                        None,
                        expr(ast::ExprKind::StructLit {
                            path: vec![id("File")],
                            targs: None,
                            init: field_init("fd", int(1)),
                        }),
                    ),
                    let_(
                        "n",
                        None,
                        call(
                            "work",
                            vec![expr(ast::ExprKind::Borrow(false, Box::new(var("f"))))],
                        ),
                    ),
                ],
                Some(var("n")),
            ),
        }),
    );

    let (_, text) = lower_and_print(vec![file_struct, work_fn, main_fn]);
    let expected = "\
struct File: destruct {
    fd: Int,
} drop { event(\"close\") }

fn work[t: Throw](f: &File) -> Int { if f.fd > 1 { t.throw(\"bad\") } else { f.fd } }

fn main[Throw: Throw]() -> Int {
    let f = File { fd: 1 };
    let n = work[Throw](&f);
    n
}
";
    assert_eq!(text, expected);
}

#[test]
fn reference_elaboration_2() {
    // enum ParseError: copy { BadDigit(u8), Overflow }
    // struct Ast: copy { val: u8 }
    // handler OverflowThrows for Panic with t: Throw<ParseError> { raise fn panic(m: Str) { t.throw(Overflow) } }
    // fn step_digit(acc: u8, b: u8) -> u8 with Throw<ParseError>, Panic {
    //     if b > 9 { throw(BadDigit(b)) } else { acc * 10 + b }
    // }
    // fn parse_num(d0: u8, d1: u8) -> Ast with Throw<ParseError> {
    //     let n = with OverflowThrows { let a0 = step_digit(0, d0); step_digit(a0, d1) };
    //     Ast { val: n }
    // }
    // fn main() -> Int { let a = parse_num... }
    let u8_ty = ty(ast::TyKind::Fixed(IntTy::U8));
    let pe_ty = ty_named("ParseError", Vec::new(), None);
    let ast_ty = ty_named("Ast", Vec::new(), None);

    let parse_error = item(
        1,
        ast::ItemKind::Enum(ast::Enum {
            exported: false,
            name: id("ParseError"),
            tparams: Vec::new(),
            attrs: vec![(ast::Attr::Copy, sp(1, 2))],
            variants: vec![
                ast::Variant {
                    name: id("BadDigit"),
                    payload: ast::Payload::Positional(vec![u8_ty.clone()]),
                    converts: false,
                    span: sp(1, 2),
                },
                ast::Variant {
                    name: id("Overflow"),
                    payload: ast::Payload::Positional(Vec::new()),
                    converts: false,
                    span: sp(1, 2),
                },
            ],
            align: None,
        }),
    );

    let ast_struct = item(
        20,
        ast::ItemKind::Struct(ast::Struct {
            exported: false,
            on_abort: None,
            name: id("Ast"),
            tparams: Vec::new(),
            attrs: vec![(ast::Attr::Copy, sp(1, 2))],
            fields: vec![param("val", u8_ty.clone())],
            invariant: Vec::new(),
            unsafe_portable: None,
            align: None,
            drop: None,
        }),
    );

    let handler_item = item(
        40,
        ast::ItemKind::Handler(ast::Handler {
            name: id("OverflowThrows"),
            tparams: Vec::new(),
            effect_param: None,
            forward: None,
            fields: Vec::new(),
            effect: ast::QualName::bare(id("Panic")),
            effect_args: Vec::new(),
            answer: None,
            within: None,
            row: vec![ratom(Some("t"), "Throw", vec![pe_ty.clone()], None)],
            attrs: Vec::new(),
            serves: None,
            attr_at: ast::AttrAt::BeforeFor(sp(1, 1)),
            clauses: vec![ast::Clause {
                kind: Some((Kind::Raise, sp(1, 2))),
                inline: None,
                op: id("panic"),
                tparams: Vec::new(),
                params: vec![param("m", ty(ast::TyKind::Str))],
                ret: None,
                cont: None,
                body: block(
                    Vec::new(),
                    Some(method_call(var("t"), "throw", vec![var("Overflow")])),
                ),
                span: sp(1, 2),
            }],
            finally: None,
        }),
    );

    let step_body = expr(ast::ExprKind::If {
        cond: Box::new(bin(ast::BinOp::Gt, var("b"), int(9))),
        then: block(
            Vec::new(),
            Some(call("throw", vec![call("BadDigit", vec![var("b")])])),
        ),
        els: Some(Box::new(expr(ast::ExprKind::Block(block(
            Vec::new(),
            Some(bin(
                ast::BinOp::Add,
                bin(ast::BinOp::Mul, var("acc"), int(10)),
                var("b"),
            )),
        ))))),
    });

    let step_fn = item(
        60,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("step_digit"),
            tparams: Vec::new(),
            recv: None,
            params: vec![param("acc", u8_ty.clone()), param("b", u8_ty.clone())],
            ret: Some(u8_ty.clone()),
            ret_ends_fn: false,
            limit: None,
            row: vec![
                ratom(None, "Throw", vec![pe_ty.clone()], None),
                ratom(None, "Panic", Vec::new(), None),
            ],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(Vec::new(), Some(step_body)),
        }),
    );

    let parse_num_fn = item(
        80,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("parse_num"),
            tparams: Vec::new(),
            recv: None,
            params: vec![param("d0", u8_ty.clone()), param("d1", u8_ty.clone())],
            ret: Some(ast_ty),
            ret_ends_fn: false,
            limit: None,
            row: vec![ratom(None, "Throw", vec![pe_ty], None)],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                vec![let_(
                    "n",
                    None,
                    expr(ast::ExprKind::With {
                        binder: None,
                        target: vec![id("OverflowThrows")],
                        targs: None,
                        caps: None,
                        args: None,
                        body: block(
                            vec![let_(
                                "a0",
                                None,
                                call("step_digit", vec![int(0), var("d0")]),
                            )],
                            Some(call("step_digit", vec![var("a0"), var("d1")])),
                        ),
                    }),
                )],
                Some(expr(ast::ExprKind::StructLit {
                    path: vec![id("Ast")],
                    targs: None,
                    init: field_init("val", var("n")),
                })),
            ),
        }),
    );

    let (_, text) = lower_and_print(vec![
        parse_error,
        ast_struct,
        handler_item,
        step_fn,
        parse_num_fn,
    ]);
    let expected = "\
enum ParseError: forget copy {
    BadDigit(u8),
    Overflow,
}

struct Ast: forget copy {
    val: u8,
}

handler OverflowThrows[t: Throw<ParseError>] for Panic {
    raise panic(m: Str) { t.throw((Overflow)) }
}

fn step_digit[Throw: Throw<ParseError>, Panic: Panic](acc: u8, b: u8) -> u8 {
    if b > 9u8 { Throw.throw(BadDigit(b)) } else { add[Panic](mul[Panic](acc, 10u8), b) }
}

fn parse_num[Throw: Throw<ParseError>](d0: u8, d1: u8) -> Ast {
    let n = with __h1 = OverflowThrows[Throw] {
        let a0 = step_digit[Throw, __h1](0u8, d0);
        step_digit[Throw, __h1](a0, d1)
    };
    Ast { val: n }
}
";
    assert_eq!(text, expected);
    let main_for_check = format!("{text}\nfn main() -> Int {{ 0 }}\n");
    check_core(&main_for_check);
}

#[test]
fn capability_resolution_and_regions() {
    // Test:
    // - innermost capability wins
    // - activation `with s { ... }` supplies `s.alloc` and sets ambient region
    // - owner `let s = arena();` supplies `s.free`
    // - `Box` and `Ref` with regions and homed struct `let` annotation
    let link_struct = item(
        1,
        ast::ItemKind::Struct(ast::Struct {
            exported: false,
            on_abort: None,
            name: id("Link"),
            tparams: Vec::new(),
            attrs: vec![(ast::Attr::Forget, sp(1, 2))],
            fields: vec![param(
                "data",
                ty(ast::TyKind::Ref(
                    Box::new(ty(ast::TyKind::Int)),
                    Some(reg("home")),
                )),
            )],
            invariant: Vec::new(),
            unsafe_portable: None,
            align: None,
            drop: None,
        }),
    );

    let main_fn = item(
        20,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("main"),
            tparams: Vec::new(),
            recv: None,
            params: Vec::new(),
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            row: vec![ratom(None, "Alloc", Vec::new(), None)],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                vec![
                    let_("s", None, call("arena", Vec::new())),
                    let_(
                        "b",
                        None,
                        expr(ast::ExprKind::With {
                            binder: None,
                            target: vec![id("s")],
                            targs: None,
                            caps: None,
                            args: None,
                            body: block(
                                vec![
                                    let_("r", None, call("alloc_ref", vec![var("s"), int(42)])),
                                    let_(
                                        "lnk",
                                        None,
                                        expr(ast::ExprKind::StructLit {
                                            path: vec![id("Link")],
                                            targs: None,
                                            init: field_init("data", var("r")),
                                        }),
                                    ),
                                ],
                                Some(expr(ast::ExprKind::New {
                                    cap: None,
                                    path: vec![id("Link")],
                                    targs: None,
                                    init: ast::NewInit::Named(field_init(
                                        "data",
                                        expr(ast::ExprKind::Field(
                                            Box::new(var("lnk")),
                                            id("data"),
                                        )),
                                    )),
                                })),
                            ),
                        }),
                    ),
                    ast::Stmt::Expr(expr(ast::ExprKind::Destroy {
                        caps: None,
                        place: Box::new(expr(ast::ExprKind::Name(id("b")))),
                    })),
                ],
                Some(int(0)),
            ),
        }),
    );

    let (_, text) = lower_and_print(vec![link_struct, main_fn]);
    assert!(text.contains("let s = arena[Alloc]();"), "got:\n{text}");
    assert!(text.contains("with s {"), "got:\n{text}");
    assert!(
        text.contains("let lnk: Link[s] = Link { data: r };"),
        "expected homed let annotation `Link[s]`, got:\n{text}"
    );
    assert!(
        text.contains("new[s.alloc] Link { data: lnk.data }"),
        "expected `new[s.alloc]`, got:\n{text}"
    );
    check_core(&text);
}

#[test]
fn capability_errors() {
    let prelude = parse_prelude();

    // 1. No capability in scope -> S-Cap
    let f1 = ast::File {
        file: FILE,
        uses: Vec::new(),
        bodies: ast::Bodies::Parse,
        refused: Vec::new(),
        items: vec![item(
            1,
            ast::ItemKind::Fn(ast::Fn {
                inline: None,
                evaluable: crate::syntax::Evaluable::Implied,
                is_unsafe: false,
                export: None,
                name: id("main"),
                tparams: Vec::new(),
                recv: None,
                params: Vec::new(),
                ret: Some(ty(ast::TyKind::Int)),
                ret_ends_fn: false,
                limit: None,
                row: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                wheres: Vec::new(),
                body: block(Vec::new(), Some(call("panic", vec![str_lit("boom")]))),
            }),
        )],
    };
    let errs = (lower(
        &[],
        &SourceMap::default(),
        &[f1],
        prelude.clone(),
        &Default::default(),
        &Default::default(),
        super::Std::Whole,
        &[],
    )
    .3)
        .err()
        .expect("should fail")
        .errors;
    assert_eq!(errs[0].rule, SRule::Cap);

    // 2. Ambiguous bare op -> S-Cap
    let eff_a = item(
        1,
        ast::ItemKind::Effect(ast::Effect {
            name: id("EffA"),
            tparams: Vec::new(),
            parents: Vec::new(),
            default: None,
            ops: vec![ast::Op {
                kind: None,
                name: id("act"),
                params: Vec::new(),
                ret: None,
                ensures: Vec::new(),
                span: sp(1, 2),
            }],
        }),
    );
    let eff_b = item(
        20,
        ast::ItemKind::Effect(ast::Effect {
            name: id("EffB"),
            tparams: Vec::new(),
            parents: Vec::new(),
            default: None,
            ops: vec![ast::Op {
                kind: None,
                name: id("act"),
                params: Vec::new(),
                ret: None,
                ensures: Vec::new(),
                span: sp(1, 2),
            }],
        }),
    );
    let fn_ambig = item(
        40,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("f"),
            tparams: Vec::new(),
            recv: None,
            params: Vec::new(),
            ret: None,
            ret_ends_fn: false,
            limit: None,
            row: vec![
                ratom(None, "EffA", Vec::new(), None),
                ratom(None, "EffB", Vec::new(), None),
            ],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(Vec::new(), Some(call("act", Vec::new()))),
        }),
    );
    let f2 = ast::File {
        file: FILE,
        uses: Vec::new(),
        bodies: ast::Bodies::Parse,
        refused: Vec::new(),
        items: vec![eff_a, eff_b, fn_ambig],
    };
    let errs2 = (lower(
        &[],
        &SourceMap::default(),
        &[f2],
        prelude,
        &Default::default(),
        &Default::default(),
        super::Std::Whole,
        &[],
    )
    .3)
        .err()
        .expect("should fail")
        .errors;
    assert_eq!(errs2[0].rule, SRule::Cap);
    assert!(errs2[0].msg.contains("ambiguous"), "msg: {}", errs2[0].msg);
}

#[test]
fn type_inference_generics_and_variants() {
    // Generic function + Some(3) + Ok(x) with expected Result<Int, Bool>
    let id_fn = item(
        1,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("ident"),
            tparams: vec![ast::TParam {
                name: id("T"),
                kind: ast::TParamKind::Type(vec![ast::TBound::Copy(sp(1, 2))]),
                default: None,
                span: sp(1, 2),
            }],
            recv: None,
            params: vec![param("x", ty_named("T", Vec::new(), None))],
            ret: Some(ty_named("T", Vec::new(), None)),
            ret_ends_fn: false,
            limit: None,
            row: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(Vec::new(), Some(var("x"))),
        }),
    );

    let mk_res = item(
        20,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("mk_res"),
            tparams: Vec::new(),
            recv: None,
            params: vec![param("x", ty(ast::TyKind::Int))],
            ret: Some(ty_named(
                "Result",
                vec![ty(ast::TyKind::Int), ty(ast::TyKind::Bool)],
                None,
            )),
            ret_ends_fn: false,
            limit: None,
            row: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                Vec::new(),
                Some(expr(ast::ExprKind::Call {
                    callee: Box::new(expr(ast::ExprKind::Path(vec![id("Result"), id("Ok")]))),
                    targs: None,
                    caps: None,
                    args: vec![var("x")],
                })),
            ),
        }),
    );

    let main_fn = item(
        40,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("main"),
            tparams: Vec::new(),
            recv: None,
            params: Vec::new(),
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            row: vec![ratom(None, "Panic", Vec::new(), None)],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                vec![
                    let_("opt", None, call("Some", vec![int(3)])),
                    let_("v", None, call("unwrap", vec![var("opt")])),
                    let_(
                        "r",
                        None,
                        call("mk_res", vec![call("ident", vec![var("v")])]),
                    ),
                ],
                Some(expr(ast::ExprKind::Match {
                    borrow: None,
                    form: ast::MatchForm::Match,
                    scrutinee: Box::new(var("r")),
                    arms: vec![
                        ast::Arm {
                            pattern: ast::Pattern::Variant {
                                path: vec![id("Ok")],
                                args: Some(vec![ast::Pattern::Binder(id("n"))]),
                                span: sp(1, 2),
                            },
                            guard: None,
                            body: var("n"),
                            span: sp(1, 2),
                        },
                        ast::Arm {
                            pattern: ast::Pattern::Wildcard(sp(1, 2)),
                            guard: None,
                            body: int(0),
                            span: sp(1, 2),
                        },
                    ],
                })),
            ),
        }),
    );

    let (_, text) = lower_and_print(vec![id_fn, mk_res, main_fn]);
    assert!(text.contains("Some<Int>(3)"), "got:\n{text}");
    assert!(text.contains("Ok<Int, Bool>(x)"), "got:\n{text}");
    assert!(text.contains("ident<Int>(v)"), "got:\n{text}");
    assert!(text.contains("unwrap<Int>[Panic](opt)"), "got:\n{text}");
    assert!(text.contains("Err(_) => 0"), "got:\n{text}");
    check_core(&text);
}

#[test]
fn unsolved_type_variable_error() {
    let prelude = parse_prelude();
    let f = ast::File {
        file: FILE,
        uses: Vec::new(),
        bodies: ast::Bodies::Parse,
        refused: Vec::new(),
        items: vec![item(
            1,
            ast::ItemKind::Fn(ast::Fn {
                inline: None,
                evaluable: crate::syntax::Evaluable::Implied,
                is_unsafe: false,
                export: None,
                name: id("main"),
                tparams: Vec::new(),
                recv: None,
                params: Vec::new(),
                ret: Some(ty(ast::TyKind::Int)),
                ret_ends_fn: false,
                limit: None,
                row: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                wheres: Vec::new(),
                body: block(vec![let_("x", None, var("None"))], Some(int(0))),
            }),
        )],
    };
    let errs = lower(
        &[],
        &SourceMap::default(),
        &[f],
        prelude,
        &Default::default(),
        &Default::default(),
        super::Std::Whole,
        &[],
    )
    .3
    .err()
    .expect("unsolved type variable should error")
    .errors;
    assert_eq!(errs[0].rule, SRule::Type);
    assert!(errs[0].msg.contains("annotate"), "msg: {}", errs[0].msg);
}

#[test]
fn arithmetic_and_loop_desugaring() {
    // Test:
    // - arithmetic on Int (`+`, `-`, `*` -> `+`, `-`, `*%`)
    // - arithmetic on u8 (`+`, `*`, `/` -> `add[panic]`, `mul[panic]`, `div[panic]`)
    // - `wrapping { a + b * c }` on u8 -> `+%`, `*%`
    // - `for i in 0..3` and `while` desugaring
    let main_fn = item(
        1,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("main"),
            tparams: Vec::new(),
            recv: None,
            params: Vec::new(),
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            row: vec![ratom(None, "Panic", Vec::new(), None)],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                vec![
                    let_(
                        "x",
                        Some(ty(ast::TyKind::Fixed(IntTy::U8))),
                        bin(
                            ast::BinOp::Add,
                            int_fixed(2, IntTy::U8),
                            int_fixed(3, IntTy::U8),
                        ),
                    ),
                    let_(
                        "w",
                        Some(ty(ast::TyKind::Fixed(IntTy::U8))),
                        expr(ast::ExprKind::Wrapping(block(
                            Vec::new(),
                            Some(bin(ast::BinOp::Mul, var("x"), int(2))),
                        ))),
                    ),
                    let_("acc", None, bin(ast::BinOp::Mul, int(2), int(3))),
                    ast::Stmt::Expr(expr(ast::ExprKind::For {
                        label: None,
                        var: id("i"),
                        lo: Box::new(int(0)),
                        hi: Box::new(int(3)),
                        inclusive: false,
                        body: block(
                            vec![ast::Stmt::Expr(expr(ast::ExprKind::Assign {
                                op: ast::AssignOp::Add,
                                place: Box::new(var("acc")),
                                value: Box::new(var("i")),
                            }))],
                            None,
                        ),
                    })),
                    ast::Stmt::Expr(expr(ast::ExprKind::While {
                        label: None,
                        cond: Box::new(bin(ast::BinOp::Lt, var("acc"), int(10))),
                        body: block(
                            vec![ast::Stmt::Expr(expr(ast::ExprKind::Assign {
                                op: ast::AssignOp::Add,
                                place: Box::new(var("acc")),
                                value: Box::new(int(1)),
                            }))],
                            None,
                        ),
                    })),
                ],
                Some(var("acc")),
            ),
        }),
    );

    let (_, text) = lower_and_print(vec![main_fn]);
    assert!(text.contains("add[Panic](2u8, 3u8)"), "got:\n{text}");
    assert!(text.contains("x *% 2"), "got:\n{text}");
    assert!(text.contains("mul[Panic](2, 3)"), "got:\n{text}");
    assert!(
        text.contains("for i in 0..3 {\n        acc = add[Panic](acc, i);\n    }"),
        "got:\n{text}"
    );
    assert!(
        text.contains("loop {\n        if acc < 10 {\n            acc = add[Panic](acc, 1);\n        } else { break }\n    }"),
        "got:\n{text}"
    );
    check_core(&text);
}

#[test]
fn try_operator_and_innermost_cap() {
    // Test `?` desugaring and innermost capability winning
    let fail_handler = item(
        1,
        ast::ItemKind::Handler(ast::Handler {
            name: id("CatchInt"),
            tparams: Vec::new(),
            effect_param: None,
            forward: None,
            fields: Vec::new(),
            effect: ast::QualName::bare(id("Throw")),
            effect_args: vec![ty(ast::TyKind::Int)],
            answer: None,
            within: None,
            row: Vec::new(),
            attrs: Vec::new(),
            serves: None,
            attr_at: ast::AttrAt::BeforeFor(sp(1, 1)),
            clauses: vec![ast::Clause {
                kind: Some((Kind::Raise, sp(1, 2))),
                inline: None,
                op: id("throw"),
                tparams: Vec::new(),
                params: vec![param("e", ty(ast::TyKind::Int))],
                ret: None,
                cont: None,
                body: block(Vec::new(), Some(var("e"))),
                span: sp(1, 2),
            }],
            finally: None,
        }),
    );

    let helper_fn = item(
        20,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("helper"),
            tparams: Vec::new(),
            recv: None,
            params: vec![param(
                "r",
                ty_named(
                    "Result",
                    vec![ty(ast::TyKind::Int), ty(ast::TyKind::Int)],
                    None,
                ),
            )],
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            // `outer` stays unused, the innermost `inner` winning: a `pub fn` reserves it.
            row: vec![ast::RowAtom {
                reserve: true,
                ..ratom(Some("outer"), "Throw", vec![ty(ast::TyKind::Int)], None)
            }],
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                Vec::new(),
                Some(expr(ast::ExprKind::With {
                    binder: Some(id("inner")),
                    target: vec![id("CatchInt")],
                    targs: None,
                    caps: None,
                    args: None,
                    body: block(
                        Vec::new(),
                        Some(expr(ast::ExprKind::Try(Box::new(var("r"))))),
                    ),
                })),
            ),
        }),
    );

    let main_fn = item(
        40,
        ast::ItemKind::Fn(ast::Fn {
            inline: None,
            evaluable: crate::syntax::Evaluable::Implied,
            is_unsafe: false,
            export: None,
            name: id("main"),
            tparams: Vec::new(),
            recv: None,
            params: Vec::new(),
            ret: Some(ty(ast::TyKind::Int)),
            ret_ends_fn: false,
            limit: None,
            row: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            wheres: Vec::new(),
            body: block(
                Vec::new(),
                Some(expr(ast::ExprKind::With {
                    binder: None,
                    target: vec![id("CatchInt")],
                    targs: None,
                    caps: None,
                    args: None,
                    body: block(
                        Vec::new(),
                        Some(call("helper", vec![call("Ok", vec![int(7)])])),
                    ),
                })),
            ),
        }),
    );

    let mut helper_fn = helper_fn;
    helper_fn.public = true;
    let (_, text) = lower_and_print(vec![fail_handler, helper_fn, main_fn]);
    assert!(
        text.contains("Err(__e) => inner.throw(__e)"),
        "expected innermost capability `inner` to be used by `?`, got:\n{text}"
    );
    check_core(&text);
}

struct MapLoader {
    files: std::collections::HashMap<std::path::PathBuf, String>,
}

impl MapLoader {
    fn new(entries: &[(&str, &str)]) -> Self {
        let mut files = std::collections::HashMap::new();
        for (p, src) in entries {
            files.insert(std::path::PathBuf::from(p), (*src).to_string());
        }
        MapLoader { files }
    }
}

impl super::super::Loader for MapLoader {
    fn load(&self, path: &std::path::Path) -> Option<String> {
        self.files.get(path).cloned()
    }
}

/// What of a rejected program is still checked lists every declaration it removed, in program
/// order (`Analysis::removed`): an inherent method an unknown effect in its row removes, by its
/// name, and a removed `#[test]` by its path; a function left without its body is none.
#[test]
fn rest_lists_what_it_removed() {
    use crate::surface::Removed;
    let src = "struct S {\n    v: Int,\n}\n\nimpl S {\n    fn bad(&self) -> Int with Nosuch {\n        1\n    }\n}\n\n\
               fn absent() -> Int {\n    nosuch()\n}\n\n#[test]\npub fn t() {}\n";
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    let at = |r: &Removed| match r {
        Removed::Test { at, .. } | Removed::Declaration { at } => an.sources().at(*at),
    };
    let removed = an.removed();
    assert!(
        matches!(removed, [Removed::Declaration { .. }, Removed::Test { path, .. }] if path == "t"),
        "{removed:?}"
    );
    let ats: Vec<String> = removed.iter().map(at).collect();
    assert_eq!(ats, ["main.weir:6:8", "main.weir:15:1"]);
}

#[test]
fn inherent_and_trait_methods_and_builtins() {
    let src = r#"
struct Counter: copy { val: Int }

impl Counter {
    fn new(v: Int) -> Counter { Counter { val: v } }
    fn get(&self) -> Int { self.val }
    fn add(&mut self, d: Int) with Panic { self.val += d; }
    fn into_val(self) -> Int { self.val }
}

trait Ord {
    fn cmp_lt(&self, other: &Self) -> Bool;
}

impl Ord for Int {
    fn cmp_lt(&self, other: &Int) -> Bool { *self < *other }
}

impl Ord for Counter {
    fn cmp_lt(&self, other: &Counter) -> Bool { self.val < other.val }
}

fn max_of<T: copy + Ord>(a: T, b: T) -> T {
    if a.cmp_lt(&b) { b } else { a }
}

fn pick_max<T: copy + Ord>(x: T, y: T) -> T {
    max_of(x, y)
}

fn main() -> Int with Panic, Alloc, Lock {
    let c = Counter::new(10);
    c.add(5);
    let r = &c;
    let rr = &r;
    let g = rr.get();
    let v = c.into_val();
    let m1 = pick_max(3, 9);
    let m2 = max_of(Counter::new(4), Counter::new(7)).into_val();
    let o = Some(4u8);
    let u = o.unwrap();
    let w: u32 = u32::from(u);
    let sat_v = 300u32.sat::<u8>();
    let chk = 10u8.checked_add(5u8).expect("ok");
    let sat_add = 250u8.saturating_add(10u8);
    let at = atomic(10);
    at.store(12, Release);
    let loaded = at.load(Acquire);
    let mx = mutex(5);
    let locked = mx.with_lock(|p| { *p = *p + 2; *p });
    let pl = pool();
    let gn = pl.gen_new(20);
    let gv1 = *gn;
    *gn = gv1 + 1;
    let gv2 = pl.free_node(gn);
    destroy pl;
    g + v + m1 + m2 + loaded + locked + gv2 + if w + u32::from(sat_v) + u32::from(chk) == 269u32 && sat_add == 255u8 { 1 } else { 0 }
}
"#;
    let loader = MapLoader::new(&[]);
    let an = crate::Analysis::new_surface("main.weir", src, &loader);
    let report = an.report().expect("elaboration and parse succeed");
    assert!(
        report.diags.is_empty(),
        "unexpected diags: {:?}",
        report.diags
    );
}

#[test]
fn modules_visibility_and_coherence() {
    // 1. Multi-module program that succeeds (`m__name` mangling, `use m;`, `use m::{...};`, `pub fn` -> Core W `pub fn`)
    let util_src = r#"
pub struct Pair: copy { pub a: Int, pub b: Int }
pub enum Choice: copy { First(Int), Second }

impl Pair {
    pub fn sum(&self) -> Int with Panic { self.a + self.b }
}

pub trait Metric {
    fn score(&self) -> Int with Panic;
}

impl Metric for Pair {
    fn score(&self) -> Int with Panic { self.a * 10 + self.b }
}

pub fn pick(c: Choice) -> Int {
    match c {
        Choice::First(x) => x,
        Choice::Second => 0,
    }
}
"#;
    let main_src = r#"
use util;
use util::{Pair, Choice, Metric};

struct Local: copy { x: Int }

impl Metric for Local {
    fn score(&self) -> Int { self.x }
}

fn total<T: copy + Metric>(v: T) -> Int with Panic {
    v.score()
}

fn run_pair(p: Pair) -> Int with Panic {
    let s1 = p.sum();
    let s2 = total(p);
    s1 + s2
}

fn main() -> Int with Panic {
    let s3 = total(Local { x: 4 });
    let s4 = util::pick(Choice::First(5));
    let q = Pair { a: 1, b: 2 };
    let s5 = q.sum();
    s3 + s4 + s5
}
"#;
    let loader = MapLoader::new(&[("util.weir", util_src)]);
    let an = crate::Analysis::new_surface("main.weir", main_src, &loader);
    if let Err(e) = an.program() {
        panic!("errors: {e:?}");
    }
    let core_text = print::program(an.program().expect("elaborated"));
    assert!(
        core_text.contains("struct Pair__util"),
        "core:\n{core_text}"
    );
    assert!(
        core_text.contains("enum Choice__util"),
        "core:\n{core_text}"
    );
    assert!(
        core_text.contains("First__util as First(Int)"),
        "core:\n{core_text}"
    );
    assert!(
        core_text.contains("pub fn pick__util"),
        "core:\n{core_text}"
    );
    assert!(
        core_text.contains("Pair__util { a: 1"),
        "core:\n{core_text}"
    );
    let report = an.report().expect("valid Core W");
    assert!(report.diags.is_empty(), "diags: {:?}", report.diags);

    // 2. Private item used across modules -> S-Name
    let priv_mod = "fn secret() -> Int { 42 }\npub fn pub_fn() -> Int { secret() }\n";
    let bad_main = "use m;\nfn main() -> Int { m::secret() }\n";
    let loader2 = MapLoader::new(&[("m.weir", priv_mod)]);
    let an2 = crate::Analysis::new_surface("main.weir", bad_main, &loader2);
    match an2.program() {
        Err(crate::Failure::Surface(errs)) => {
            assert_eq!(errs[0].rule, SRule::Name);
            assert!(errs[0].msg.contains("private"), "msg: {}", errs[0].msg);
        }
        other => panic!("expected S-Name error, got {other:?}"),
    }

    // 3. Diagnostic in a loaded module renders at `FileId::User(2)` with that module's filename and line
    let broken_mod = "pub fn ok() -> Int { 1 }\npub fn bad() -> Int {\n    unknown_call()\n}\n";
    let caller_main = "use submod;\nfn main() -> Int { submod::ok() }\n";
    let loader3 = MapLoader::new(&[("submod.weir", broken_mod)]);
    let an3 = crate::Analysis::new_surface("main.weir", caller_main, &loader3);
    match an3.program() {
        Err(crate::Failure::Surface(errs)) => {
            assert_eq!(errs[0].rule, SRule::Name);
            assert_eq!(errs[0].span.file, FileId::User(2));
            let rendered = an3.sources().show(&errs[0]).to_string();
            assert!(
                rendered.starts_with("submod.weir:3:5: error[S-Name]:"),
                "rendered: {rendered}"
            );
        }
        other => panic!("expected Surface error in submod.weir, got {other:?}"),
    }

    // 4. S-Coherence: orphan impl outside both trait's and type's module
    let m_a = "pub trait Tr { fn f(&self) -> Int; }\n";
    let m_b = "pub struct Foreign: copy { v: Int }\n";
    let orphan_main = "use a::Tr;\nuse b::Foreign;\nimpl Tr for Foreign { fn f(&self) -> Int { 0 } }\nfn main() -> Int { 0 }\n";
    let loader4 = MapLoader::new(&[("a.weir", m_a), ("b.weir", m_b)]);
    let an4 = crate::Analysis::new_surface("main.weir", orphan_main, &loader4);
    match an4.program() {
        Err(crate::Failure::Surface(errs)) => {
            assert_eq!(errs[0].rule, SRule::Coherence);
        }
        other => panic!("expected S-Coherence error, got {other:?}"),
    }
}

#[test]
fn root_items_unseen_from_other_modules() {
    // The root module's items keep their bare Core W names: a module that does not import one
    // must not reach it by writing that name (decision 5310).
    let m = "pub fn f() -> Int { helper() }\npub fn g() -> Int { let x = Dot; 0 }\n";
    let main = "use m;\nenum Shape { Dot }\nfn helper() -> Int { 1 }\nfn main() -> Int { m::f() +% m::g() +% helper() }\n";
    let an = crate::Analysis::new_surface("main.weir", main, &MapLoader::new(&[("m.weir", m)]));
    match an.program() {
        Err(crate::Failure::Surface(errs)) => {
            let shown: Vec<String> = (errs.iter())
                .map(|e| an.sources().show(e).to_string())
                .collect();
            assert_eq!(errs.len(), 2, "{shown:?}");
            assert!(
                shown[0].starts_with("m.weir:1:21: error[S-Name]: unknown function `helper`"),
                "{shown:?}"
            );
            assert!(
                shown[1].starts_with("m.weir:2:29: error[S-Name]: `Dot` is not in scope"),
                "{shown:?}"
            );
        }
        other => panic!("expected S-Name in m.weir, got {other:?}"),
    }
}

#[test]
fn own_variant_shadows_a_root_item_of_its_name() {
    // `Dot` resolves in `m` to `m`'s own variant: the entry's `Dot` beside it is no fallback
    // (decision 5310), so `m` constructs its own `Shape::Dot`.
    let m = "pub enum Shape { Dot }\npub fn k() -> Int { let s = Dot; 1 }\n";
    let main = "use m;\nenum Mark { Dot }\nfn main() -> Int { let a = Dot; m::k() }\n";
    let an = crate::Analysis::new_surface("main.weir", main, &MapLoader::new(&[("m.weir", m)]));
    if let Err(e) = an.program() {
        panic!("expected the program to lower, got {e:?}");
    }
}

#[test]
fn match_reports_each_error_once() {
    // An unknown variant, and the body of a `_` arm covering two variants.
    for arms in ["E::Nope => 1, _ => 2", "E::A => 1, _ => nope"] {
        let src = format!(
            "enum E {{ A, B, C }}\nfn f(e: E) -> Int {{ match e {{ {arms} }} }}\nfn main() -> Int {{ 0 }}\n"
        );
        let an = crate::Analysis::new_surface("main.weir", &src, &MapLoader::new(&[]));
        match an.program() {
            Err(crate::Failure::Surface(errs)) => {
                let rules: Vec<_> = errs.iter().map(|e| e.rule).collect();
                assert_eq!(rules, [SRule::Name], "{arms}: {errs:?}");
            }
            other => panic!("{arms}: expected one S-Name, got {other:?}"),
        }
    }
}

/// The case files compare (rule, line) sets, so they cannot see a diagnostic reported twice.
#[test]
fn item_errors_reported_once() {
    // An effect's type parameters are lowered once; an unsolved closure parameter is judged
    // at the first `finish_block` after it, not at each later clause's.
    let bound = "effect E<T: Nope> { fn get() -> Int; }\nfn main() -> Int { 0 }\n";
    let unsolved = "effect E { fn a() -> Int; fn b() -> Int; }\n\
                    handler H for E { fn a() { let f = |x| 1; 0 } fn b() { 1 } }\n\
                    fn main() -> Int { 0 }\n";
    for (src, rule) in [(bound, SRule::Name), (unsolved, SRule::Type)] {
        let rules: Vec<SRule> = surface_rules(src, &[])
            .into_iter()
            .map(|(r, _)| r)
            .collect();
        assert_eq!(rules, [rule], "{src}");
    }
}

/// A local or parameter named like a built-in or prelude function is `{name}__` in Core W, its
/// origins and `requires` paths with it, and messages name it as written.
#[test]
fn locals_named_like_builtins() {
    let src = "fn first(slice: &[u8]) -> &{slice} [u8] with Panic { &slice[..1] }\n\
               fn pick(coin: usize, n: usize) -> usize requires coin < n { coin }\n\
               struct Tok: linear { n: Int }\n\
               fn eat(t: Tok) -> Int { let n = t.n; discard t; n }\n\
               fn main() -> Int with Panic {\n\
               \x20   let b = [0u8; 4];\n\
               \x20   let str_len = first(&b);\n\
               \x20   let x = pick(str_len.len(), 2usize);\n\
               \x20   let rc = Tok { n: 1 };\n\
               \x20   let a = eat(rc);\n\
               \x20   let c = eat(rc);\n\
               \x20   0\n\
               }\n";
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    let core = print::program(an.program().expect("elaborated"));
    for want in [
        "(slice__: &Slice u8) -> &{slice__} Slice u8 { slice[Panic](slice__, 0usize, 1usize) }",
        "(coin__: usize, n: usize) -> usize requires coin__ < n { coin__ }",
        "let str_len__ = ",
        "pick(bytes_len(str_len__), 2usize)",
        "let rc__ = ",
    ] {
        assert!(core.contains(want), "missing `{want}` in:\n{core}");
    }
    let report = an.report().expect("valid Core W");
    let msgs: Vec<String> = (report.diags.iter())
        .map(|d| d.message(an.sources()))
        .collect();
    // A message about a call names the callee's parameters as written, too.
    assert!(
        matches!(msgs.as_slice(), [entry, moved]
            if entry.contains("requires `coin < n`") && moved == "use of moved value `rc`"),
        "{msgs:?}\n{core}"
    );
}

/// The `S-` rules of `main_src` (modules from `mods`), in report order.
fn surface_rules(main_src: &str, mods: &[(&str, &str)]) -> Vec<(SRule, String)> {
    let an = crate::Analysis::new_surface("main.weir", main_src, &MapLoader::new(mods));
    match an.program() {
        Err(crate::Failure::Surface(errs)) => {
            (errs.iter()).map(|e| (e.rule, e.msg.clone())).collect()
        }
        _ => Vec::new(),
    }
}

#[test]
fn module_consts_resolve_by_path_and_visibility() {
    // `m::N` and `use m::N` in expressions, `[u8; N]` types, `[0u8; N]` repeats, fact terms and
    // `&b[..]`'s end all name `N__m`, whose value Core W computes (decision 471).
    let m = "pub const CAP: usize = 8;\nconst SECRET: Int = 3;\n\
             pub fn fill(b: &mut [u8; CAP], i: usize) requires i < CAP { b.set(i, 1u8); }\n\
             pub fn secret() -> Int { SECRET }\n";
    let main_src = "use m;\nuse m::CAP;\n\
                    fn main() -> usize with Panic {\n\
                    \x20   let b = [0u8; m::CAP];\n\
                    \x20   let c: [u8; CAP] = [0u8; CAP];\n\
                    \x20   m::fill(&mut b, 0usize);\n\
                    \x20   let t = &c[..];\n\
                    \x20   b.len() + t.len() + CAP\n\
                    }\n";
    let loader = MapLoader::new(&[("m.weir", m)]);
    let an = crate::Analysis::new_surface("main.weir", main_src, &loader);
    let core = print::program(an.program().expect("elaborated"));
    for want in [
        "pub const CAP__m: usize = 8usize;",
        "let c: Array[CAP__m] u8 = array_repeat(0u8, CAP__m);",
        "requires i < CAP__m",
        "slice[Panic](array_view(&c), 0usize, CAP__m)",
    ] {
        assert!(core.contains(want), "missing `{want}` in:\n{core}");
    }
    let report = an.report().expect("valid Core W");
    assert!(report.diags.is_empty(), "diags: {:?}", report.diags);

    let mods = [("m.weir", m)];
    let private = surface_rules("use m;\nfn main() -> Int { m::SECRET }\n", &mods);
    assert!(
        matches!(private.as_slice(), [(SRule::Name, msg)] if msg.contains("private")),
        "{private:?}"
    );
    // A value spelled like a module's `const` in scope: Core W cannot see it (the `const` is
    // `CAP__m`), so elaboration reports it.
    let shadow = surface_rules(
        "use m::CAP;\nfn main() -> usize { let CAP = 2usize; CAP }\n",
        &mods,
    );
    assert!(
        matches!(shadow.as_slice(), [(SRule::Name, msg)] if msg.contains("named like the const")),
        "{shadow:?}"
    );
    let not_const = surface_rules(
        "fn f() -> Int { 1 }\nfn main() -> Int { let b: [u8; f] = [0u8; 2]; 0 }\n",
        &[],
    );
    assert!(
        matches!(not_const.as_slice(), [(SRule::Name, msg)] if msg.contains("not a `const`")),
        "{not_const:?}"
    );
    let local_len = surface_rules(
        "fn main() -> Int { let n = 4usize; let a = [0u8; n]; 0 }\n",
        &[],
    );
    assert!(
        matches!(local_len.as_slice(), [(SRule::Type, _)]),
        "{local_len:?}"
    );
}

#[test]
fn inherent_consts_resolve_across_modules_by_visibility() {
    // `m::T::N` and `T::N` through `use m::T` name the Core W `const` `T__m__N`; a private one is
    // `S-Name` outside `m`.
    let m = "pub struct T: forget copy { pub v: Int }\n\
             impl T { pub const ONE: T = T { v: 1 }; const SECRET: Int = 3; }\n";
    let main_src = "use m;\nuse m::T;\n\
                    fn main() -> Int { m::T::ONE.v +% T::ONE.v }\n";
    let loader = MapLoader::new(&[("m.weir", m)]);
    let an = crate::Analysis::new_surface("main.weir", main_src, &loader);
    let core = print::program(an.program().expect("elaborated"));
    assert!(core.contains("pub const T__m__ONE: T__m"), "{core}");
    let report = an.report().expect("valid Core W");
    assert!(report.diags.is_empty(), "diags: {:?}", report.diags);

    let mods = [("m.weir", m)];
    for src in [
        "use m::T;\nfn main() -> Int { T::SECRET }\n",
        "use m;\nfn main() -> Int { m::T::SECRET }\n",
    ] {
        let private = surface_rules(src, &mods);
        assert!(
            matches!(private.as_slice(), [(SRule::Name, msg)] if msg.contains("private")),
            "{src}: {private:?}"
        );
    }
}

/// An error node with no error standing once every body is lowered is reported, never
/// elaborated as `()` in a program that checks (`Report::account_error_nodes`); one an error
/// accounts for adds nothing.
#[test]
fn error_node_without_error_is_reported() {
    let mut report = super::env::report::Report::default();
    report.account_error_nodes();
    assert!(!report.has_errors());
    report.error_node(sp(3, 9));
    report.account_error_nodes();
    report.account_error_nodes();
    let errors = report.finish().errors.expect_err("one error");
    assert!(
        matches!(errors.as_slice(), [e] if e.span == sp(3, 9) && e.msg.starts_with("internal error")),
        "{errors:?}"
    );
}

/// A `match` peeks at its scrutinee, lowering it twice, only where an arm needs its type
/// (`pattern::needs_type`): a bare `Some` or `None` is the prelude's, so it needs none unless
/// some enum declares a variant of that name (surface.md §11 "Variant names"); another shared
/// variant (`Ty::Unit`) changes nothing. Counted as the peeks `f` adds to the program without
/// it (the prelude's surface items peek too).
#[test]
fn match_peeks_only_where_an_arm_needs_the_type() {
    let peeks = |decls: &str, f: &str| {
        let src = format!("{decls}{f}fn main() -> Int {{ 0 }}\n");
        super::expr::PEEKS.with(|p| p.set(0));
        let an = crate::Analysis::new_surface("main.weir", &src, &MapLoader::new(&[]));
        assert!(an.program().is_ok(), "{src}");
        super::expr::PEEKS.with(|p| p.get())
    };
    let f = "fn f(o: Option<Int>) -> Int { match o { Some(x) => x, None => 0 } }\n";
    let added = |decls: &str| peeks(decls, f) - peeks(decls, "");
    let counts = [
        added(""),
        added("enum Ty { Unit, Named(Int) }\n"),
        added("enum Reply { Some, Ok }\n"),
    ];
    assert_eq!(counts, [0, 0, 1]);
}

/// A chain of index receivers, `v[0].g(0)[0].g(1)…`, and one of index steps through fields,
/// `v[0].kids[0]…kids[0].bump()`: each link adds the same count of peeks and of `recv_use`
/// trials (`BodyLowerer::seen` keeps what a look and a trial found), and its lowerings grow by a
/// count that grows by the same step a link, quadratic in the chain. Looking again at every inner
/// link grew them by a factor (four a receiver link at the base of decision 12615's review, 18 s
/// to check ten links); a trial run again for each look above its link, or one trial nested in
/// another, grows the trials. Link by link from three, so a regression fails while its chain is
/// short.
#[test]
fn a_chain_of_index_links_is_peeked_per_link() {
    let counts = |body: String| {
        let src = format!(
            "use std::buf::{{Buf}};\n\
             struct N {{ k: usize, kids: Buf<N> }}\n\
             impl N {{\n\
                 fn g(&mut self, x: usize) -> &mut Buf<N> {{ self.k = self.k +% x; &mut self.kids }}\n\
                 fn bump(&mut self) {{ self.k = self.k +% 1 }}\n\
                 fn get(&self) -> usize {{ self.k }}\n\
             }}\n\
             fn main() -> usize with Alloc, Panic {{\n\
                 let v: Buf<N> = Buf::new();\n\
                 {body}\n\
             }}\n"
        );
        let counters = [
            &super::expr::PEEKS,
            &super::expr::TRIALS,
            &super::expr::LOWERS,
        ];
        for c in counters {
            c.with(|n| n.set(0));
        }
        let an = crate::Analysis::new_surface("main.weir", &src, &MapLoader::new(&[]));
        assert!(an.program().is_ok(), "{src}");
        counters.map(|c| c.with(|n| n.get()))
    };
    let calls = |n: usize| {
        let links: String = (1..n).map(|i| format!("[0].g({i})")).collect();
        counts(format!("let r = v[0].g(0){links};\nr.len()"))
    };
    let fields = |n: usize| {
        let p = format!("v[0]{}", ".kids[0]".repeat(n - 1));
        counts(format!("{p}.bump();\n{p}.k = 3;\n{p}.k += 3;\n{p}.get()"))
    };
    for chain in [&calls as &dyn Fn(usize) -> [usize; 3], &fields] {
        let [mut last, now] = [chain(3), chain(4)];
        // Per link: the peeks' and trials' growth, and the growth of the lowerings' growth.
        let mut step = [now[0] - last[0], now[1] - last[1], now[2] - last[2]];
        let mut lowers_bend = None;
        last = now;
        for n in 5..=16 {
            let now = chain(n);
            let grew = [now[0] - last[0], now[1] - last[1], now[2] - last[2]];
            let what = format!(
                "counts (peeks, trials, lowerings) at {} and {n} links: {last:?}, {now:?}",
                n - 1
            );
            assert_eq!(grew[..2], step[..2], "{what}");
            let bend = grew[2] - step[2];
            assert_eq!(*lowers_bend.get_or_insert(bend), bend, "{what}");
            (last, step) = (now, grew);
        }
    }
}

/// `seen` keeps a fact by `SeenKey`, which compares no tree: two expressions of one kind at one
/// span, as an elaboration builds them (`v[__b1]` beside `v[i]`, `**p` over `*p`), differing in
/// a name, a field, an operand, an operator, a mutability, a bound or a method, get two keys, so
/// neither takes the other's view or receiver use; an operand lowered already gets none.
#[test]
fn seen_keys_tell_apart_expressions_at_one_span() {
    use ast::ExprKind as K;
    let sp = |lo: u32| Span {
        lo,
        hi: 40,
        ..Span::default()
    };
    let at = |lo: u32, kind: K| ast::Expr { kind, span: sp(lo) };
    let name = |lo: u32, s: &str| {
        at(
            lo,
            K::Name(ast::Ident {
                name: s.into(),
                span: sp(lo),
            }),
        )
    };
    let ident = |s: &str| ast::Ident {
        name: s.into(),
        span: sp(9),
    };
    let b = |e: ast::Expr| Box::new(e);
    let index = |base, index| {
        at(
            0,
            K::Index {
                base: b(base),
                index,
            },
        )
    };
    let range = |lo: Option<ast::Expr>, hi: Option<ast::Expr>| ast::IndexArg::Range {
        lo: lo.map(b),
        hi: hi.map(b),
    };
    let call = |recv, m: &str| {
        at(
            0,
            K::MethodCall {
                recv: b(recv),
                method: ident(m),
                targs: None,
                args: vec![],
            },
        )
    };
    let pairs = [
        (name(0, "v"), name(0, "w")),
        (
            at(0, K::Field(b(name(1, "p")), ident("f"))),
            at(0, K::Field(b(name(1, "p")), ident("g"))),
        ),
        (
            at(0, K::Field(b(name(1, "p")), ident("f"))),
            at(0, K::Field(b(name(2, "p")), ident("f"))),
        ),
        (
            at(0, K::Unary(ast::UnOp::Deref, b(name(1, "p")))),
            at(0, K::Unary(ast::UnOp::Deref, b(name(0, "p")))),
        ),
        (
            at(0, K::Unary(ast::UnOp::Deref, b(name(1, "p")))),
            at(0, K::Unary(ast::UnOp::Neg, b(name(1, "p")))),
        ),
        (
            at(0, K::Borrow(false, b(name(1, "p")))),
            at(0, K::Borrow(true, b(name(1, "p")))),
        ),
        (
            at(0, K::Borrow(false, b(name(1, "p")))),
            at(0, K::Borrow(false, b(name(2, "p")))),
        ),
        (
            index(name(1, "v"), ast::IndexArg::Elem(b(name(3, "i")))),
            index(name(1, "v"), ast::IndexArg::Elem(b(name(4, "i")))),
        ),
        (
            index(name(1, "v"), ast::IndexArg::Elem(b(name(3, "i")))),
            index(name(2, "v"), ast::IndexArg::Elem(b(name(3, "i")))),
        ),
        (
            index(name(1, "v"), range(Some(name(3, "i")), None)),
            index(name(1, "v"), range(None, Some(name(3, "i")))),
        ),
        (
            index(name(1, "v"), range(None, None)),
            index(name(2, "v"), range(None, None)),
        ),
        (call(name(1, "r"), "a"), call(name(1, "r"), "b")),
        (call(name(1, "r"), "a"), call(name(2, "r"), "a")),
    ];
    for (x, y) in &pairs {
        let (kx, ky) = (super::expr::SeenKey::of(x), super::expr::SeenKey::of(y));
        assert!(kx.is_some(), "{x:?}");
        assert_ne!(kx, ky, "{x:?} and {y:?}");
    }
    let x = name(0, "v");
    assert_eq!(
        super::expr::SeenKey::of(&x),
        super::expr::SeenKey::of(&x.clone())
    );
    assert_eq!(super::expr::SeenKey::of(&at(0, K::Lowered(0))), None);
}

/// A buffer held by a shared borrow is reborrowed `&mut *b` for a mutable view, so Core W
/// reports the write through `&`, and passed as it is for a shared one (`BodyLowerer::buf_view`).
#[test]
fn buf_view_reborrows_a_shared_buffer_only_to_write() {
    let src = "use std::buf::{Buf};\n\
               fn poke(b: &Buf<Int>) -> Int with Panic { let r = &mut b[0]; *r = 2; b[0] }\n\
               fn main() -> Int { 0 }\n";
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    let core = print::program(an.program().expect("elaborated"));
    assert!(
        core.contains("index_mut_checked<Int>[Panic](&mut *b, 0usize)"),
        "{core}"
    );
    assert!(
        core.contains("index_checked<Int>[Panic](b, 0usize)"),
        "{core}"
    );
}

/// Each position of a program's own item that names a std item reaches it (decision 11040,
/// `Demand`): a `const` in a fact term, a function in an extern's body, an effect in a `fn`
/// type's capabilities, in a `bound` item, in a capability's row bound. Each program names its
/// std item there alone, and the item is in the elaborated program.
#[test]
fn each_name_position_reaches_its_std_item() {
    let cases = [
        (
            "use std::io::{READ_BUFFER};\n\
             fn small(n: usize) -> usize requires n < READ_BUFFER { n }\n\
             fn main() -> Int { 0 }\n",
            "READ_BUFFER__std__io",
        ),
        (
            "use std::path::{is_separator};\n\
             extern \"C\" fn slash(c: u8) -> Bool { is_separator(c) }\n\
             fn main() -> Int { if slash(47u8) { 1 } else { 0 } }\n",
            "is_separator__std__path",
        ),
        (
            "use std::rand::{Random};\n\
             fn keep(f: fn() -> u64 with Random) -> Int { 0 }\n\
             fn main() -> Int { 0 }\n",
            "Random__std__rand",
        ),
        (
            "use std::rand::{Random};\n\
             limit quiet = names only {Random} ground {heap};\n\
             fn calm() -> Int within quiet { 0 }\n\
             fn main() -> Int { calm() }\n",
            "Random__std__rand",
        ),
        (
            "use std::rand::{Random};\n\
             effect Note { fn note(x: Int); }\n\
             fn tell(x: Int) with Note row {names except {Random} ground {}} { note(x) }\n\
             fn main() -> Int { 0 }\n",
            "Random__std__rand",
        ),
    ];
    for (src, item) in cases {
        let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
        let prog = match an.program() {
            Ok(p) => p,
            Err(e) => panic!("{src}: {}", an.sources().show(e)),
        };
        assert!(
            prog.items().any(|i| i.name() == Some(item)),
            "{src}: `{item}` is left out"
        );
        // Checked without a lookup of a left-out item, whatever the verdict.
        an.report().expect("checked");
    }
}

/// A lookup of a std item the program does not reach, left out of it (decision 11040), is an
/// internal error naming the item, never an unknown name: a reach that misses an edge fails
/// loudly, wherever the check looks the item up.
#[test]
fn a_lookup_of_an_unreached_item_panics_naming_it() {
    let src = "use std::buf::{Buf};\nfn main() {}\n";
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    let prog = an.program().expect("elaborated");
    let buf = "Buf__std__buf";
    assert!(prog.unreached.names.contains(buf), "{:?}", prog.unreached);
    assert!(prog.structs.iter().all(|s| s.name != buf));
    let idx = crate::check::Index::new(prog);
    let lookup = || idx.struct_decl(buf).is_some();
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(lookup))
        .expect_err("a lookup of an unreached item panics");
    let msg = failed
        .downcast_ref::<String>()
        .expect("a formatted message");
    assert!(msg.contains("`Buf__std__buf`"), "{msg}");
}

/// What the declaration passes do not take of std is named left out as what the reach cuts
/// (decision 11181): an empty program takes nothing, so a trait impl's handler, numbered and
/// named by its type's path (`Eq__std__cmp__Reverse__std__cmp`) or its lowered type (`Int`),
/// and the members of a type nothing takes are named in `Program::unreached`.
#[test]
fn what_the_declarations_leave_out_is_named_unreached() {
    let an = crate::Analysis::new_surface("main.weir", "fn main() {}\n", &MapLoader::new(&[]));
    let prog = an.program().expect("elaborated");
    for name in [
        "Eq__std__cmp__Reverse__std__cmp",
        "Eq__std__cmp__Int",
        "Hasher__std__cmp__new",
        "Buf__std__buf__push",
        "Order__std__cmp",
    ] {
        assert!(prog.unreached.names.contains(name), "`{name}` is not named");
    }
}

/// A form the lowerer turns into a call of std takes what it calls with no name of it written
/// (decision 11181, `materialise::SUGAR`): a tuple comparison `std::cmp`'s `Eq` and its impl
/// for `Tuple2`, a range value `std::iter`'s range, a tuple `std::tuple`'s `Tuple2`, a
/// closure-trait bound and a closure literal `std::fun`'s `Fn1`, and a closure-trait bound
/// alone, whose `Fn` is a keyword, `Fn0` (tests/rust-oracle/moves/
/// borrow-closures-instead-of-move--1.weir was an internal error).
#[test]
fn a_form_takes_what_it_calls_with_no_name_written() {
    for (src, item) in [
        (
            "fn main() -> Int { if (1, 2) == (1, 2) { 1 } else { 0 } }\n",
            "Eq__std__cmp",
        ),
        ("fn main() -> Int { let r = 0..3; 0 }\n", "Range__std__iter"),
        (
            "fn main() -> Int { let t = (1, 2); 0 }\n",
            "Tuple2__std__tuple",
        ),
        (
            "fn apply<F: Fn(Int) -> Int>(f: F) -> Int { 0 }\n\
             fn main() -> Int { apply(|x: Int| x +% 1) }\n",
            "Fn1__std__fun",
        ),
        (
            "fn takes<F: Fn()>(f: F) {}\nfn main() -> Int { 0 }\n",
            "Fn0__std__fun",
        ),
    ] {
        let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
        let prog = an.program().expect("elaborated");
        let kept = (prog.items()).any(|i| i.name() == Some(item));
        assert!(kept, "{src}: `{item}` is not kept");
    }
}

/// A pattern naming a `const` takes what the literal's does, for every type a pattern compares
/// and every way one names a `const`, in a program that writes nothing else reaching std: a
/// `Str`'s and a `&[u8]`'s test is `std::cmp`'s `==`.
#[test]
fn a_constant_pattern_takes_what_its_literal_does() {
    let mut types = vec![
        ("Int", "7", "-1"),
        ("char", "'a'", "'b'"),
        ("Bool", "true", "false"),
        ("Str", "\"a\"", "\"b\""),
        ("&[u8]", "b\"a\"", "b\"b\""),
    ];
    let ints = [
        "i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize",
    ];
    types.extend(ints.map(|t| (t, "7", "1")));
    let forms = [
        "fn f(x: T) -> Int { match x { C => 1, _ => 0 } }",
        "fn f(x: T) -> Int { match x { C | D => 1, _ => 0 } }",
        "fn f(x: T) -> Int { match x { y @ C => 1, _ => 0 } }",
        "fn f(x: T) -> Int { match &x { C => 1, _ => 0 } }",
        "fn f(x: T) -> Int { if x is C { 1 } else { 0 } }",
        "fn f(x: T) -> Int { let C = x else { return 0 }; 1 }",
        "fn f(x: T) -> Int { if let C = x { 1 } else { 0 } }",
        "fn f(x: T) -> Int { while let C = x { return 1 } 0 }",
        "fn f(x: T) -> Int { match Some(x) { Some(C) => 1, _ => 0 } }",
        "fn f(x: T) -> Int { let o = Some(x); match &o { Some(C) => 1, _ => 0 } }",
        "fn f(x: T) -> Int { let p = Pr { a: x, n: 1 }; match p { Pr { a: C, n } => n, _ => 0 } }",
        "fn f(x: T) -> Int { let a = [x, x]; match &a { [C, _] => 1, _ => 0 } }",
        "fn f(x: T) -> Int { match x { b::E => 1, _ => 0 } }",
        "fn f(x: T) -> Int { match x { S::G => 1, _ => 0 } }",
        "fn f(x: T) -> Int { const L: T = V; match x { L => 1, _ => 0 } }",
    ];
    for (ty, v, w) in types {
        for form in forms {
            let src = format!(
                "use b;\nconst C: T = V;\nconst D: T = W;\nstruct Pr: copy {{ a: T, n: Int }}\n\
                 struct S {{}}\nimpl S {{ const G: T = V; }}\n{form}\n\
                 fn main() -> Int {{ f(V) }}\n"
            );
            let put = |s: &str| {
                s.replace(": T", &format!(": {ty}"))
                    .replace("V;", &format!("{v};"))
                    .replace("W;", &format!("{w};"))
                    .replace("f(V)", &format!("f({v})"))
            };
            let (src, module) = (put(&src), put("pub const E: T = V;\n"));
            let loader = MapLoader::new(&[("b.weir", &module)]);
            let an = crate::Analysis::new_surface("main.weir", &src, &loader);
            if let Err(e) = an.program() {
                panic!("{src}{e:?}");
            }
        }
    }
}

/// A block's `const` has an item name no module's item has: `N` in a function beside module
/// `b0`'s `N`, whose name is `N__b0`.
#[test]
fn a_block_const_is_named_apart_from_every_modules_items() {
    let loader = MapLoader::new(&[("b0.weir", "pub const N: Int = 1;\n")]);
    let src = "use b0;\nfn main() -> Int {\n    const N: Int = 2;\n    N +% b0::N\n}\n";
    let an = crate::Analysis::new_surface("main.weir", src, &loader);
    an.program().expect("elaborated");
}

/// A form Core W makes itself writes no sugar key (`lazy::trigger`), and the program
/// elaborates without what the key would take: a comparison with an integer, negated, `char`,
/// float or `Bool` literal operand, a parenthesis that is no tuple (a call's, a grouping in an
/// expression or a type, a variant pattern's), and a `for` over a range, a counted loop.
#[test]
fn a_form_core_w_makes_takes_nothing() {
    let src = "fn f(c: char, b: Bool, y: f64) -> Int {\n    let n = 0;\n    \
               for i in 0..3 { n = i };\n    \
               if (n) < -1 || c == 'a' || b != true || y >= 1.5 || n <= 2 { 1 } else { n }\n}\n\
               fn g(x: (Int), o: Option<Int>) -> Int {\n    \
               match o {\n        Some(y) => y,\n        None => x,\n    }\n}\n\
               fn main() -> Int { f('b', false, 0.5) }\n";
    let (root, errors) = crate::surface::read::parse::parse(crate::syntax::FileId::ENTRY, src);
    assert!(errors.is_empty(), "{errors:?}");
    let mut written = crate::surface::lazy::Written::default();
    crate::surface::lazy::written(&root, src, &[], &mut written);
    assert!(written.triggers.is_empty(), "{:?}", written.triggers);
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    an.program().expect("elaborated");
}

/// A std struct with private fields only, built outside its module, names its constructors in
/// the error (`Decls::constructors`), though the program writes none of their names: a struct
/// with a private field takes its `pub` receiver-less methods (decision 11181).
#[test]
fn a_private_struct_names_its_constructors() {
    let src = "use std::cmp::{Hasher};\nfn main() {\n    let h = Hasher { state: 0u64 };\n}\n";
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    let Err(crate::Failure::Surface(errors)) = an.program() else {
        panic!("rejected by elaboration");
    };
    assert!(
        (errors.iter()).any(|e| e.msg.ends_with("are private; call `Hasher::new`")),
        "{errors:?}"
    );
}

/// An effect parameter takes `std::effect`'s glue names though the handler's clause names
/// neither (`lazy::trigger`): the parse sweep's mutant of
/// tests/surface/reject/R-generic-handler-instance-bound.weir, `forward` misspelt, is rejected
/// by name, never an internal error.
#[test]
fn an_effect_parameter_takes_the_glue_names() {
    let src = "use std::effect::{Op};\neffect Log<T> {\n    fn note(n: T);\n}\n\
               handler Traced<E: effect>: shared for E with E portable {\n    \
               fn _<A, R>(op: Op, args: A) -> R {\n        forwa_d(args)\n    }\n}\n\
               handler Quiet(tag: Int) for Log<Int> {\n    fn note(x) {\n        ()\n    }\n}\n\
               fn main() -> Int {\n    with Quiet(0) {\n        \
               with Traced::<Log<Int>> { note(1) }\n    };\n    0\n}\n";
    let an = crate::Analysis::new_surface("main.weir", src, &MapLoader::new(&[]));
    let Err(crate::Failure::Surface(errors)) = an.program() else {
        panic!("rejected by elaboration");
    };
    assert!(errors.iter().all(|e| e.rule == SRule::Name), "{errors:?}");
}
