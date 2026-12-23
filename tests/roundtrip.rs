//! The printer is the parser's inverse: `print::program` output reparses to the same AST
//! (spans and ids aside), prints identically again, and checks to the same verdict and rules.
//! Covers every corpus case, every ```weir block of docs/core-examples.md, the prelude, and random
//! expressions, types and entry facts (`requires`; precedence and parenthesisation the corpus may
//! never exercise); and `weir elaborate`'s text of every surface program the tree accepts, which
//! reparses to the elaborated items.

mod common;

use std::collections::BTreeMap;
use std::path::Path;

use hegel::TestCase;
use hegel::generators as gs;
use weir::Analysis;
use weir::check::Rule;
use weir::package::FsLoader;
use weir::print;
use weir::surface::{LoadOptions, NoFiles};
use weir::syntax::{
    BinOp, Block, BoundDecl, BoundExpr, BoundNames, BoundRowAtom, BoundTerm, CapArg, CapArgKind,
    CapParam, Count, DynHolds, Edges, Expr, ExprKind, FactConst, FactOp, FactTerm, FieldInit,
    FileId, FloatTy, FnTy, GroundSpec, Guard, Inside, IntTy, Kind, Len, MatchArm, MatchMode, Moved,
    Mutability, NewInit, OriginPath, Param, Program, RegionClass, Require, Sign, SourceMap, Span,
    Stmt, Ty, VariantPat,
};
use weir::syntax::{Ground, GroundAtom};

/// `Debug` of an AST with every `Span { … }`, `ExprId { … }`, `BlockId { … }` and item node
/// count blanked, so two trees compare equal exactly when they differ only in positions and id
/// numbering. Scrubbing the rendering keeps the comparison complete for AST fields added later.
fn erased(ast: &impl std::fmt::Debug) -> String {
    let s = format!("{ast:?}");
    let mut out = String::with_capacity(s.len());
    let mut rest = s.as_str();
    while let Some(at) = rest.find(" {") {
        let head = &rest[..at];
        match ["Span", "ExprId", "BlockId", "ItemNodes"]
            .into_iter()
            .find(|n| head.ends_with(n))
        {
            Some(n) => {
                let close = rest[at..]
                    .find('}')
                    .expect("a Span's or an id's Debug closes");
                out.push_str(&head[..at - n.len()]);
                out.push_str("Id");
                rest = &rest[at + close + 1..];
            }
            None => {
                out.push_str(&rest[..at + 2]);
                rest = &rest[at + 2..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// The rules the analysis reports, with multiplicity; lines move when a program is reprinted.
fn rules(an: &Analysis) -> BTreeMap<Rule, usize> {
    let mut m = BTreeMap::new();
    for d in &an.report().expect("parses").diags {
        *m.entry(d.rule).or_insert(0) += 1;
    }
    m
}

/// `src` parsed as file `file` named `name` into `p` and `sm`; the rendered error otherwise.
fn parse_into(
    p: &mut Program,
    sm: &mut SourceMap,
    file: FileId,
    name: &str,
    src: &str,
) -> Result<(), String> {
    weir::syntax::parse_into(p, sm, file, name, src).map_err(|e| sm.show(&e).to_string())
}

/// `src` alone parsed as file `file` named `name`.
fn parse(file: FileId, name: &str, src: &str) -> Result<Program, String> {
    let (mut p, mut sm) = (Program::default(), SourceMap::default());
    parse_into(&mut p, &mut sm, file, name, src).map(|()| p)
}

/// Why the program `a1` loaded fails to round-trip through the printer, if it does; its printed
/// text otherwise.
fn roundtrip(a1: &Analysis) -> Result<String, String> {
    let p1 =
        (a1.program()).map_err(|e| format!("original does not parse: {}", a1.sources().show(e)))?;
    let s = print::program(p1);
    let a2 = Analysis::new("printed.w", &s);
    let p2 = (a2.program()).map_err(|e| {
        let sm = a2.sources();
        format!("printed program does not parse: {}\n{s}", sm.show(e))
    })?;
    if erased(&p1) != erased(&p2) {
        return Err(format!("reparsed AST differs; printed:\n{s}"));
    }
    let again = print::program(p2);
    if again != s {
        return Err(format!("printing is not idempotent:\n{s}\n---\n{again}"));
    }
    let (r1, r2) = (rules(a1), rules(&a2));
    if r1 != r2 {
        return Err(format!("verdict changed: {r1:?} -> {r2:?}; printed:\n{s}"));
    }
    Ok(s)
}

/// The ```weir blocks of docs/core-examples.md, named by their opening line.
fn examples() -> Vec<(String, String)> {
    (common::examples_md_programs(&common::examples_md()).into_iter())
        .map(|p| (format!("examples.md:{}", p.line), p.src))
        .collect()
}

fn all_cases() -> Vec<(String, String)> {
    let ex_files = common::example_files("w").into_iter().map(|f| {
        let name = format!("examples/{}", f.file_name().unwrap().to_string_lossy());
        let src = std::fs::read_to_string(f).expect("read example");
        (name, src)
    });
    common::programs()
        .into_iter()
        .map(|p| (p.name, p.src))
        .chain(examples())
        .chain(ex_files)
        .collect()
}

/// Every corpus case and example round-trips (`roundtrip`).
#[test]
fn corpus_and_examples_roundtrip() {
    let cases = all_cases();
    assert!(cases.len() > 600, "corpus and examples found");
    let failures: Vec<String> = common::par_map(&cases, |(name, src)| {
        let an = Analysis::new("src.w", src);
        roundtrip(&an).err().map(|e| format!("{name}: {e}"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// Each item of `p` in a file `keep` admits, erased, sorted: the program without the order its
/// files and the printer give it. A row atom the surface wrote bare has no binder or bound of its
/// own to point at (`CapParam::binder`, `BoundDecl::span`), where its text writes them; and a
/// type parameter whose surface bound is only its impl's `drops` has a span and nothing to write.
fn items(p: &Program, keep: impl Fn(FileId) -> bool) -> Vec<String> {
    const UNBOUNDED: &str = "TypeBoundDecl { sort: Type, destr: None, copy: false, \
        portable: false, fix: false, owned: false, drops: None, reflect: None, canon: [], span: ";
    let mut out: Vec<String> = (p.items())
        .filter(|i| keep(i.span().file))
        .map(|i| {
            erased(&i)
                .replace("binder: None", "binder: Some(Id)")
                .replace("], span: None }", "], span: Some(Id) }")
                .replace(&format!("{UNBOUNDED}Some(Id)"), &format!("{UNBOUNDED}None"))
        })
        .collect();
    out.sort();
    out
}

/// The programs whose text is also checked, the largest of each kind.
const CHECKED: [&str; 5] = [
    "selfhost/lex.weir",
    "selfhost/roundtrip.weir",
    "wgrep/main.weir",
    "examples/wc.weir",
    "examples/kvd.weir",
];

/// Why the text `weir elaborate` prints for the surface program `name` of the tree at `root` is
/// not the program it elaborated, if it is not: it reparses to the same items and prints
/// identically again, and one of `CHECKED` is accepted.
fn elaborated_text_reparses(root: &Path, name: &str) -> Result<(), String> {
    let path = root.join(name);
    let src = std::fs::read_to_string(&path).expect("read program");
    let opts = LoadOptions {
        library: !src.contains("fn main("),
        ..LoadOptions::default()
    };
    let an = Analysis::load(&path.to_string_lossy(), &src, &FsLoader, opts);
    let p1 = (an.program()).map_err(|e| format!("no program: {}", an.sources().show(e)))?;
    let s = print::program(p1);
    let back = Analysis::load("elaborated.w", &s, &NoFiles, opts);
    let p2 = (back.program())
        .map_err(|e| format!("its text does not parse: {}", back.sources().show(e)))?;
    let own = |f| f != FileId::Prelude;
    let (mut a, b) = (items(p1, own), items(p2, own));
    if a.len() != b.len() {
        // The modules every surface program loads are left out of a text that names none of
        // their items (`print::program`).
        a = items(p1, |f| own(f) && !p1.implicit_files.contains(&f));
    }
    if a.len() != b.len() {
        return Err(format!("{} items read back as {}", a.len(), b.len()));
    }
    if let Some((a, b)) = a.iter().zip(&b).find(|(a, b)| a != b) {
        let same = |(x, y): &(char, char)| x == y;
        let at = a.chars().zip(b.chars()).take_while(same).count();
        let near =
            |s: &str| -> String { s.chars().skip(at.saturating_sub(200)).take(400).collect() };
        let (a, b) = (near(a), near(b));
        return Err(format!("an item reads back as another:\n{a}\n{b}"));
    }
    if print::program(p2) != s {
        return Err("its text prints back differently".into());
    }
    if CHECKED.contains(&name) {
        let diags = &back.report().expect("parses").diags;
        if let Some(d) = diags.first() {
            return Err(format!("its text is refused: {}", back.sources().show(d)));
        }
    }
    Ok(())
}

/// `weir elaborate`'s text of every surface program the tree accepts is that program: what a
/// reader of Core W, the self-hosted one included, is given is what the checker judged.
#[test]
fn elaborated_surface_programs_reparse() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = common::surface_example_files();
    for dir in ["tests/surface/accept", "tests/std", "selfhost", "wgrep"] {
        files.extend(common::case_files_ext(root, dir, "weir"));
    }
    let names: Vec<String> = (files.iter())
        .map(|f| {
            f.strip_prefix(root)
                .expect("in the tree")
                .display()
                .to_string()
        })
        .collect();
    assert!(names.len() > 1000, "programs found: {}", names.len());
    assert!(CHECKED.iter().all(|c| names.iter().any(|n| n == c)));
    let failures: Vec<String> = common::par_map(&names, |name| {
        let e = elaborated_text_reparses(root, name).err()?;
        Some(format!("{name}: {e}"))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn prelude_roundtrips() {
    let prelude = |src: &str| parse(FileId::Prelude, weir::syntax::PRELUDE_NAME, src);
    let p1 = prelude(weir::prelude::PRELUDE).expect("prelude parses");
    let s = print::prelude(&p1);
    let p2 = prelude(&s).unwrap_or_else(|e| panic!("printed prelude does not parse: {e}\n{s}"));
    assert_eq!(erased(&p1), erased(&p2), "printed:\n{s}");
    assert_eq!(print::prelude(&p2), s);
}

/// The parser admits only an earlier effect as a parent, but a mutated AST (the fuzzer's
/// `item-rename` giving two effects one name) can make inclusion a cycle: printing it ends, each
/// effect printed once (decision 1481).
#[test]
fn effect_parent_cycle_prints() {
    let src = "effect A { tail op a() -> Unit; }\neffect B : A { tail op b() -> Unit; }\n";
    let mut p = parse(FileId::USER, "cycle.w", src).expect("parses");
    p.effects[0].parents = vec![weir::syntax::EffectParent {
        name: "B".to_string(),
        span: p.effects[1].parents[0].span,
        ops: 0,
    }];
    let s = print::program(&p);
    assert_eq!(s.matches("effect ").count(), 2, "printed:\n{s}");
}

/// `syntax::fill_values` overwrites every value an earlier fill wrote (`comptime`'s rounds fill
/// one parse again and again): over every case and example declaring a `const`, filling from no
/// values, from other values and back to none gives what filling the unvalued parse gives,
/// compared whole (`Debug`, positions and ids included).
#[test]
fn filled_values_do_not_depend_on_earlier_fills() {
    use std::sync::Arc;
    use weir::syntax::{ConstEval, ConstTable, ConstValue, Frozen};
    let parse = |src: &str| {
        let (mut p, mut sm) = (Program::default(), SourceMap::default());
        let prelude = (weir::prelude::PRELUDE, weir::syntax::PRELUDE_NAME);
        weir::syntax::parse_into(&mut p, &mut sm, FileId::Prelude, prelude.1, prelude.0)
            .expect("prelude parses");
        weir::syntax::parse_into(&mut p, &mut sm, FileId::USER, "t.w", src).ok()?;
        weir::syntax::fill_homes(&mut p);
        Some(p)
    };
    // Integer and `Bool` `const`s get values from `k` on; any other none.
    let table = |p: &Program, k: i128| -> ConstTable {
        (p.consts.iter().enumerate())
            .map(|(i, c)| {
                let value = match &c.ty {
                    Ty::Fixed(_) | Ty::Int => Some(Frozen::Int(k + i as i128)),
                    Ty::Bool => Some(Frozen::Bool(true)),
                    _ => None,
                };
                let eval = match value {
                    Some(value) => ConstEval::Value(Arc::new(ConstValue {
                        ty: c.ty.clone(),
                        value,
                    })),
                    None => ConstEval::Failed(None),
                };
                (c.name.clone(), eval)
            })
            .collect()
    };
    let filled = |p: &Program, values: &ConstTable| {
        let mut p = p.clone();
        weir::syntax::fill_values(&mut p, values);
        p
    };
    let mut seen = 0;
    for (name, src) in all_cases() {
        let Some(bare) = parse(&src) else {
            continue;
        };
        if bare.consts.is_empty() {
            continue;
        }
        seen += 1;
        let (a, b) = (table(&bare, 7), table(&bare, 40));
        for (from, to) in [
            (ConstTable::new(), &a),
            (a.clone(), &b),
            (b.clone(), &ConstTable::new()),
        ] {
            let got = filled(&filled(&bare, &from), to);
            let want = filled(&bare, to);
            assert_eq!(format!("{got:?}"), format!("{want:?}"), "{name}");
        }
        let none = filled(&bare, &ConstTable::new());
        assert_eq!(format!("{none:?}"), format!("{bare:?}"), "{name}");
    }
    assert!(seen > 15, "cases declaring a `const` found: {seen}");
}

// ---------------------------------------------------------------- random expressions and types

fn mk(kind: ExprKind) -> Expr {
    Expr {
        kind,
        span: Default::default(),
        id: Default::default(),
    }
}

fn blk(stmts: Vec<Stmt>, tail: Option<Expr>) -> Block {
    Block {
        stmts,
        tail: tail.map(Box::new),
        span: Default::default(),
        end: Default::default(),
        id: Default::default(),
    }
}

fn pick<T: Clone>(tc: &TestCase, xs: &[T]) -> T {
    xs[tc.draw(gs::integers::<usize>().max_value(xs.len() - 1))].clone()
}

/// Words the grammar tests somewhere: a name spelled so prints raw where its place would read
/// the word (`r#if`), so any name may be any of them.
const WORDS: &[&str] = &[
    "requires",
    "ensures",
    "uninit",
    "true",
    "false",
    "if",
    "else",
    "with",
    "discard",
    "forget",
    "destroy",
    "event",
    "loop",
    "for",
    "in",
    "return",
    "break",
    "continue",
    "shield",
    "within",
    "unsafe",
    "par",
    "resume",
    "cancel",
    "abort",
    "dyn",
    "new",
    "match",
    "comptime",
    "type_name",
    "fn",
    "move",
    "mut",
    "let",
    "on_abort",
    "canon",
    "out",
    "held",
    "keep",
    "reserve",
    "portable",
    "names",
    "any",
    "only",
    "except",
    "ground",
    "edges",
    "captures",
    "variants",
    "fields",
    "name",
    "index",
    "Int",
    "Group",
    "Atomic",
    "Array",
    "Box",
    "Pool",
    "u8",
    "as",
    "const",
    "region",
];

/// One of `names`, or any of `WORDS`.
fn word(tc: &TestCase, names: &[&str]) -> String {
    match tc.draw(gs::booleans()) {
        true => pick(tc, names).to_string(),
        false => pick(tc, WORDS).to_string(),
    }
}

fn name(tc: &TestCase) -> String {
    // `B` an uppercase name, which needs parentheses before `{`.
    word(tc, &["a", "b", "x", "B"])
}

fn region(tc: &TestCase) -> String {
    word(tc, &["_", "r", "home", "heap"])
}

fn cap_arg(tc: &TestCase) -> CapArg {
    let kind = match tc.draw(gs::integers::<u8>().max_value(2)) {
        0 => CapArgKind::Name(word(tc, &["c", "t"])),
        1 => CapArgKind::Region(name(tc), weir::syntax::RegionCap::Alloc),
        _ => CapArgKind::Region(name(tc), weir::syntax::RegionCap::Free),
    };
    CapArg {
        kind,
        span: Span::default(),
    }
}

fn many<T>(tc: &TestCase, max: usize, mut f: impl FnMut() -> T) -> Vec<T> {
    let n = tc.draw(gs::integers::<usize>().max_value(max));
    (0..n).map(|_| f()).collect()
}

fn param(tc: &TestCase, depth: u32) -> Param {
    Param {
        name: name(tc),
        ty: tc.draw(gen_ty(depth)),
        held: false,
        keep: false,
        group: None,
        mutable: false,
        out: false,
        span: Span::default(),
        ty_span: Span::default(),
    }
}

/// A declared origin: a parameter path, optionally naming an element range (`[lo]` as the
/// sugar for `[lo..lo + 1]`, or any `[lo..hi]`).
fn origin(tc: &TestCase) -> OriginPath {
    let n = 1 + tc.draw(gs::integers::<usize>().max_value(1));
    let path = (0..n).map(|_| word(tc, &["v", "w", "i"])).collect();
    let range = if tc.draw(gs::booleans()) {
        None
    } else {
        let lo = fact_term(tc, false);
        let hi = if tc.draw(gs::booleans()) {
            FactTerm {
                path: lo.path.clone(),
                offset: lo.offset + 1,
                consts: lo.consts.clone(),
            }
        } else {
            fact_term(tc, false)
        };
        Some((lo, hi))
    };
    OriginPath { path, range }
}

/// A type in the parser's normal form: `Budget` rows sorted and deduplicated, with `Alloc` and
/// `Free` carrying a region; continuation kinds suspending. A `fn` type's result may end in a
/// `fn` type whose limit slot is open, which the printer parenthesises where this type's limit
/// or `portable` would reach it.
#[hegel::composite]
fn gen_ty(tc: &TestCase, depth: u32) -> Ty {
    let leaf = tc.draw(gs::integers::<u8>().max_value(if depth == 0 { 6 } else { 23 }));
    let sub = |tc: &TestCase| Box::new(tc.draw(gen_ty(depth - 1)));
    match leaf {
        0 => Ty::Unit,
        1 => Ty::Int,
        15 if tc.draw(gs::booleans()) => Ty::Float(pick(tc, &FloatTy::ALL)),
        15 => Ty::Fixed(pick(tc, &IntTy::ALL)),
        2 if tc.draw(gs::booleans()) => Ty::Bool,
        2 => Ty::Char,
        3 => Ty::Str,
        4 => Ty::Never,
        5 => {
            let home = tc.draw(gs::booleans()).then(|| region(tc).into());
            let args = if depth > 0 && tc.draw(gs::booleans()) {
                many(tc, 2, || tc.draw(gen_ty(depth - 1)))
            } else {
                Vec::new()
            };
            Ty::Named(word(tc, &["Link", "S", "Option"]).into(), home, args)
        }
        6 => Ty::Owner(
            RegionClass::Arena,
            tc.draw(gs::booleans()).then(|| region(tc)),
            Vec::new(),
        ),
        7 => Ty::Boxed(region(tc), sub(tc)),
        8 => Ty::RRef(region(tc), sub(tc)),
        19 => Ty::Gen(region(tc), sub(tc)),
        9 => {
            let mut origs = vec![origin(tc)];
            origs.extend(many(tc, 2, || origin(tc)));
            let origs = if tc.draw(gs::booleans()) {
                None
            } else {
                Some(origs)
            };
            Ty::Borrow(Mutability::of(tc.draw(gs::booleans())), sub(tc), origs)
        }
        10 => Ty::Rc(
            pick(tc, &[Count::Plain, Count::Atomic]),
            region(tc),
            sub(tc),
        ),
        21 => Ty::Ptr(region(tc), sub(tc)),
        11 => Ty::Cont(sub(tc), pick(tc, &[Kind::Linear, Kind::Once])),
        12 => Ty::Queue(sub(tc), pick(tc, &[Kind::Linear, Kind::Once])),
        13 => Ty::Owner(
            RegionClass::Tracked,
            tc.draw(gs::booleans()).then(|| region(tc)),
            many(tc, 2, || tc.draw(gen_ty(depth - 1))),
        ),
        20 => Ty::Owner(
            RegionClass::Pool,
            tc.draw(gs::booleans()).then(|| region(tc)),
            many(tc, 2, || tc.draw(gen_ty(depth - 1))),
        ),
        16 => Ty::Waker,
        17 => {
            if tc.draw(gs::booleans()) {
                Ty::Atomic(sub(tc))
            } else {
                Ty::Mutex(sub(tc))
            }
        }
        18 => Ty::Slots(sub(tc), pick(tc, &[Kind::Linear, Kind::Once])),
        22 => {
            let n = tc.draw(gs::integers::<u64>().max_value(64));
            match tc.draw(gs::integers::<u8>().max_value(2)) {
                0 => Ty::Array(Len::Lit(n), Box::new(Ty::Fixed(IntTy::U8))),
                1 => Ty::u8_slice(),
                _ => Ty::Array(Len::Lit(n), sub(tc)),
            }
        }
        23 => {
            let ps = many(tc, 2, || tc.draw(gen_ty(depth - 1)));
            let limit = tc.draw(gs::booleans()).then(|| gen_bound(tc));
            let port = tc.draw(gs::booleans());
            let ret = tc.draw(gen_ty(depth - 1));
            Ty::Fn(Box::new(FnTy {
                rparams: Vec::new(),
                caps: Vec::new(),
                params: ps,
                ret,
                limit,
                portable: port,
            }))
        }
        14 => Ty::Dyn(
            region(tc),
            Mutability::of(tc.draw(gs::booleans())),
            DynHolds::of(tc.draw(gs::booleans())),
            Box::new(FnTy {
                rparams: Vec::new(),
                caps: dyn_caps(tc),
                params: many(tc, 2, || tc.draw(gen_ty(depth - 1))),
                ret: tc.draw(gen_ty(depth - 1)),
                limit: None,
                portable: false,
            }),
        ),
        24.. => unreachable!("drawn at most 23"),
    }
}

/// A bound expression: one or two terms, each a bound's name or components, at least one.
fn gen_bound(tc: &TestCase) -> BoundExpr {
    let term = |tc: &TestCase| {
        if tc.draw(gs::booleans()) {
            return BoundTerm::Named(word(tc, &["realtime", "quiet"]));
        }
        let effects = |tc: &TestCase| many(tc, 2, || word(tc, &["Alloc", "Log"]));
        let names = match tc.draw(gs::integers::<u8>().max_value(3)) {
            0 => None,
            1 => Some(BoundNames::Any),
            2 => Some(BoundNames::Only(effects(tc))),
            _ => Some(BoundNames::Except(effects(tc))),
        };
        let ground = tc.draw(gs::booleans()).then(|| GroundSpec {
            except: tc.draw(gs::booleans()),
            atoms: (GroundAtom::ALL.into_iter())
                .filter(|_| tc.draw(gs::booleans()))
                .fold(Ground::NONE, Ground::with),
        });
        let edges =
            (names.is_none() && ground.is_none() || tc.draw(gs::booleans())).then(|| Edges {
                a: tc.draw(gs::booleans()),
                s: tc.draw(gs::booleans()),
            });
        BoundTerm::Parts {
            names,
            ground,
            edges,
        }
    };
    let mut terms = vec![term(tc)];
    if tc.draw(gs::booleans()) {
        terms.push(term(tc));
    }
    BoundExpr { terms }
}

/// A `dyn` closure's capability parameters, as `fn[c̄]` writes them: named binders over a
/// non-root effect or a region-serving `Alloc`, each bounded or not.
fn dyn_caps(tc: &TestCase) -> Vec<CapParam> {
    many(tc, 2, || {
        let (name, effect) = pick(tc, &[("l", "Log"), ("g", "Ys"), ("a", "Alloc")]);
        CapParam {
            name: name.to_string(),
            effect: effect.to_string(),
            region: (effect == "Alloc").then(|| region(tc)),
            bound: match tc.draw(gs::integers::<u8>().max_value(3)) {
                0 => BoundDecl {
                    row: Some(bound_row(tc)),
                    span: Some(Span::default()),
                    ..BoundDecl::default()
                },
                1 => BoundDecl {
                    kinds: vec![(word(tc, &["op"]), pick(tc, &[Kind::Tail, Kind::Once]))],
                    inside: vec![Inside::Name(word(tc, &["c"])), Inside::Captures],
                    span: Some(Span::default()),
                    ..BoundDecl::default()
                },
                _ => BoundDecl::default(),
            },
            span: Span::default(),
            binder: Some(Span::default()),
            effect_args: Vec::new(),
            reserve: false,
        }
    })
}

fn gen_block(tc: &TestCase, depth: u32) -> Block {
    let stmts = many(tc, 2, || match tc.draw(gs::integers::<u8>().max_value(2)) {
        0 => Stmt::Let {
            name: name(tc),
            ty: tc.draw(gs::booleans()).then(|| tc.draw(gen_ty(1))),
            ty_span: Span::default(),
            init: tc.draw(gen_expr(depth)),
            span: Span::default(),
        },
        1 => Stmt::Expr(tc.draw(gen_expr(depth))),
        _ => Stmt::Expr(assign(tc, depth)),
    });
    let tail = match tc.draw(gs::integers::<u8>().max_value(2)) {
        0 => None,
        1 => Some(tc.draw(gen_expr(depth))),
        _ => Some(assign(tc, depth)),
    };
    blk(stmts, tail)
}

fn assign(tc: &TestCase, depth: u32) -> Expr {
    let lhs = tc.draw(gen_expr(depth));
    let rhs = tc.draw(gen_expr(depth));
    mk(ExprKind::Assign(Box::new(lhs), Box::new(rhs)))
}

fn field_inits(tc: &TestCase, depth: u32) -> Vec<FieldInit> {
    elements(tc, depth)
        .into_iter()
        .map(|value| FieldInit {
            name: word(tc, &["f", "g"]),
            span: Span::default(),
            value,
        })
        .collect()
}

/// The elements of a list: any expressions, or comparisons side by side, whose `<` and `>` a
/// parser could take for a type list's (`f(a < b, c > (d))`).
fn elements(tc: &TestCase, depth: u32) -> Vec<Expr> {
    match tc.draw(gs::booleans()) {
        true => many(tc, 4, || comparison(tc, depth)),
        false => many(tc, 2, || tc.draw(gen_expr(depth))),
    }
}

/// A comparison of short operands: a name, or an operand that ends in one, before the operator;
/// after it a name or what starts with a bracket or a brace.
fn comparison(tc: &TestCase, depth: u32) -> Expr {
    let var = || Box::new(mk(ExprKind::Var(name(tc))));
    let left = match tc.draw(gs::integers::<u8>().max_value(4)) {
        0 => Box::new(mk(ExprKind::Binary(BinOp::WrapAdd, var(), var()))),
        1 => Box::new(mk(ExprKind::Field(var(), word(tc, &["f"])))),
        2 => Box::new(mk(ExprKind::Deref(var(), Vec::new()))),
        _ => var(),
    };
    let right = match tc.draw(gs::integers::<u8>().max_value(5)) {
        0 => Box::new(mk(ExprKind::Unit)),
        1 => Box::new(mk(ExprKind::ArrayLit(vec![*var()]))),
        2 => Box::new(mk(ExprKind::Block(gen_block(tc, depth.min(1))))),
        3 => {
            let sum = mk(ExprKind::Binary(BinOp::WrapAdd, var(), var()));
            Box::new(mk(ExprKind::Binary(BinOp::WrapMul, Box::new(sum), var())))
        }
        _ => var(),
    };
    let op = pick(tc, &[BinOp::Lt, BinOp::Gt, BinOp::Eq]);
    mk(ExprKind::Binary(op, left, right))
}

/// A well-formed expression (no assignment as an operand) of nesting at most `depth`.
#[hegel::composite]
fn gen_expr(tc: &TestCase, depth: u32) -> Expr {
    let leaves = 9;
    let choice = tc.draw(gs::integers::<u8>().max_value(if depth == 0 { leaves - 1 } else { 47 }));
    let sub = |tc: &TestCase| Box::new(tc.draw(gen_expr(depth - 1)));
    let d = depth.saturating_sub(1);
    mk(match choice {
        0 => ExprKind::Unit,
        1 => match tc.draw(gs::integers::<u8>().max_value(2)) {
            0 => ExprKind::Int(tc.draw(gs::integers::<i64>().min_value(0))),
            1 => ExprKind::IntLit(tc.draw(gs::integers::<u64>()), Some(pick(tc, &IntTy::ALL))),
            _ => {
                let int = tc.draw(gs::integers::<u32>());
                let frac = tc.draw(gs::integers::<u16>());
                let exp = tc.draw(gs::integers::<i8>().min_value(-30).max_value(30));
                let text = match tc.draw(gs::integers::<u8>().max_value(2)) {
                    0 => format!("{int}.{frac}"),
                    1 => format!("{int}e{exp}"),
                    _ => format!("{int}.{frac}E{exp}"),
                };
                let suffix = tc.draw(gs::booleans()).then(|| pick(tc, &FloatTy::ALL));
                ExprKind::FloatLit(text.into(), suffix)
            }
        },
        2 if tc.draw(gs::booleans()) => ExprKind::Bool(tc.draw(gs::booleans())),
        2 => ExprKind::Char(pick(
            tc,
            &['a', '\'', '\\', '\n', '\0', 'é', '\u{10FFFF}', '😀'],
        )),
        3 => ExprKind::Str(pick(tc, &["", "s", "a b"]).to_string()),
        4 | 5 => ExprKind::Var(name(tc)),
        6 => ExprKind::Discard(name(tc)),
        7 => ExprKind::Destroy {
            caps: tc.draw(gs::booleans()).then(|| many(tc, 2, || cap_arg(tc))),
            var: name(tc),
        },
        8 => ExprKind::Cancel(name(tc)),
        9..=15 => {
            let op = pick(
                tc,
                &[
                    BinOp::WrapAdd,
                    BinOp::WrapSub,
                    BinOp::WrapMul,
                    BinOp::Lt,
                    BinOp::Gt,
                    BinOp::Le,
                    BinOp::Ge,
                    BinOp::Eq,
                ],
            );
            ExprKind::Binary(op, sub(tc), sub(tc))
        }
        16 | 17 => ExprKind::Field(sub(tc), word(tc, &["f", "g"])),
        18 => ExprKind::Borrow(Mutability::of(tc.draw(gs::booleans())), sub(tc)),
        19 => ExprKind::Deref(sub(tc), Vec::new()),
        20 | 21 => ExprKind::Call {
            callee: word(
                tc,
                &[
                    "f",
                    "g",
                    "Some",
                    "None",
                    "bit_and",
                    "bit_or",
                    "bit_xor",
                    "bit_not",
                    "shl",
                    "shr",
                    "shl_proved",
                    "shr_proved",
                    "div",
                    "rem",
                    "from",
                    "try_from",
                ],
            ),
            targs: if tc.draw(gs::booleans()) {
                many(tc, 2, || (tc.draw(gen_ty(1)), Span::default()))
            } else {
                Vec::new()
            },
            caps: many(tc, 2, || cap_arg(tc)),
            args: elements(tc, d),
        },
        22 => ExprKind::Perform {
            cap: word(tc, &["c", "t"]),
            op: word(tc, &["op", "f"]),
            args: elements(tc, d),
        },
        23 | 24 => ExprKind::If(sub(tc), gen_block(tc, d), gen_block(tc, d)),
        // An `else if` chain: the else block holds only an `if`.
        25 => {
            let inner = mk(ExprKind::If(sub(tc), gen_block(tc, d), gen_block(tc, d)));
            ExprKind::If(sub(tc), gen_block(tc, d), blk(Vec::new(), Some(inner)))
        }
        26 => ExprKind::Block(gen_block(tc, d)),
        27 => ExprKind::OnAbort(
            sub(tc),
            if tc.draw(gs::booleans()) {
                Guard::Block(gen_block(tc, d))
            } else {
                Guard::Canonical(name(tc), Span::default())
            },
        ),
        28 => ExprKind::Closure {
            rparams: Vec::new(),
            caps: Vec::new(),
            params: many(tc, 2, || param(tc, 1)),
            ret: tc.draw(gen_ty(1)),
            body: gen_block(tc, d),
            moves: many(tc, 2, || Moved {
                name: name(tc),
                span: Span::default(),
                guard: match tc.draw(gs::integers::<u8>().max_value(2)) {
                    0 => None,
                    1 => Some(Guard::Block(gen_block(tc, d))),
                    _ => Some(Guard::Canonical(name(tc), Span::default())),
                },
            }),
        },
        29 => {
            let fields = field_inits(tc, d);
            // A literal of no fields starts uppercase.
            let name = match fields.is_empty() {
                true => pick(tc, &["S", "Link"]).to_string(),
                false => word(tc, &["S", "Link", "s"]),
            };
            let targs = if tc.draw(gs::booleans()) {
                many(tc, 2, || (tc.draw(gen_ty(1)), Span::default()))
            } else {
                Vec::new()
            };
            ExprKind::StructLit(name, targs, fields)
        }
        30 if tc.draw(gs::booleans()) => ExprKind::New {
            cap: cap_arg(tc),
            name: String::new(),
            targs: Vec::new(),
            init: NewInit::Value(Box::new(tc.draw(gen_expr(d)))),
        },
        30 => {
            let variant = tc.draw(gs::booleans());
            ExprKind::New {
                cap: cap_arg(tc),
                name: if variant { "Some" } else { "S" }.into(),
                targs: if tc.draw(gs::booleans()) {
                    many(tc, 2, || (tc.draw(gen_ty(1)), Span::default()))
                } else {
                    Vec::new()
                },
                init: match (variant, tc.draw(gs::booleans())) {
                    (false, _) => NewInit::Struct(field_inits(tc, d)),
                    (true, true) => NewInit::Variant(Some(elements(tc, d))),
                    (true, false) => NewInit::Variant(None),
                },
            }
        }
        31 => ExprKind::With {
            cap: word(tc, &["c", "h"]),
            handler: word(tc, &["H", "Nursery"]),
            handler_span: Span::default(),
            targs: if tc.draw(gs::booleans()) {
                many(tc, 2, || (tc.draw(gen_ty(1)), Span::default()))
            } else {
                Vec::new()
            },
            caps: many(tc, 2, || cap_arg(tc)),
            args: elements(tc, d),
            body: gen_block(tc, d),
        },
        32 => ExprKind::Activate {
            region: name(tc),
            body: gen_block(tc, d),
        },
        34 => ExprKind::Loop(
            tc.draw(gs::booleans())
                .then(|| pick(tc, &["l", "outer"]).to_string()),
            gen_block(tc, d),
        ),
        35 => match tc.draw(gs::booleans()) {
            true => ExprKind::Shield(gen_block(tc, d)),
            false => ExprKind::Within(gen_bound(tc), gen_block(tc, d)),
        },
        44 => ExprKind::Unsafe(gen_block(tc, d)),
        36 => ExprKind::Event(sub(tc)),
        37 => ExprKind::Resume(name(tc), sub(tc)),
        38 => ExprKind::Par {
            cap: name(tc),
            cap_span: Span::default(),
            var: name(tc),
            n: sub(tc),
            body: gen_block(tc, d),
        },
        39 => {
            let mode = pick(
                tc,
                &[
                    MatchMode::Value,
                    MatchMode::Borrow(Mutability::Shared),
                    MatchMode::Borrow(Mutability::Mut),
                ],
            );
            // `match &e` parses as a by-borrow match only of a place.
            let scrutinee = match mode {
                MatchMode::Borrow(_) => Box::new(mk(ExprKind::Var(name(tc)))),
                MatchMode::Value => sub(tc),
            };
            ExprKind::Match {
                mode,
                scrutinee,
                arms: many(tc, 2, || {
                    // An arm with several variants binds only `_`.
                    let several = tc.draw(gs::booleans());
                    let names: &[&str] = if several { &["_"] } else { &["a", "b", "_"] };
                    let pats = (0..1 + usize::from(several))
                        .map(|_| {
                            let binders =
                                many(tc, 2, || (pick(tc, names).to_string(), Span::default()));
                            VariantPat {
                                variant: word(tc, &["V", "W"]),
                                variant_span: Span::default(),
                                has_parens: !binders.is_empty() || tc.draw(gs::booleans()),
                                binders,
                            }
                        })
                        .collect();
                    MatchArm {
                        pats,
                        body: match tc.draw(gs::booleans()) {
                            true => comparison(tc, d),
                            false => tc.draw(gen_expr(d)),
                        },
                        span: Span::default(),
                    }
                }),
            }
        }
        40 => ExprKind::Abort(sub(tc)),
        41 => ExprKind::Return(tc.draw(gs::booleans()).then(|| sub(tc))),
        42 => ExprKind::Break(
            tc.draw(gs::booleans())
                .then(|| pick(tc, &["l", "outer"]).to_string()),
            tc.draw(gs::booleans()).then(|| sub(tc)),
        ),
        43 => ExprKind::Hole(
            pick(tc, &["h", "todo"]).to_string(),
            tc.draw(gs::booleans())
                .then(|| (tc.draw(gen_ty(1)), Span::default())),
        ),
        45 => ExprKind::Continue(
            tc.draw(gs::booleans())
                .then(|| pick(tc, &["l", "outer"]).to_string()),
        ),
        46 => ExprKind::For {
            label: tc
                .draw(gs::booleans())
                .then(|| pick(tc, &["l", "outer"]).to_string()),
            var: name(tc),
            var_span: Span::default(),
            lo: sub(tc),
            hi: sub(tc),
            inclusive: tc.draw(gs::booleans()),
            body: gen_block(tc, d),
        },
        47 => ExprKind::Dyn {
            cap: cap_arg(tc),
            mutability: Mutability::of(tc.draw(gs::booleans())),
            holds: DynHolds::of(tc.draw(gs::booleans())),
            closure: Box::new(mk(ExprKind::Closure {
                rparams: Vec::new(),
                caps: dyn_caps(tc),
                params: many(tc, 2, || param(tc, 1)),
                ret: tc.draw(gen_ty(1)),
                body: gen_block(tc, d),
                moves: Vec::new(),
            })),
        },
        33 => {
            let mut es = elements(tc, d);
            if es.is_empty() {
                es.push(tc.draw(gen_expr(d)));
            }
            ExprKind::ArrayLit(es)
        }
        48.. => unreachable!("drawn at most 47"),
    })
}

/// `e` reparsed as the tail of a function body.
fn reparse_expr(e: &Expr) -> Result<Expr, String> {
    let mut prog = parse(FileId::USER, "expr.w", "fn main() -> Int {}\n")?;
    prog.fns[0].body = blk(Vec::new(), Some(e.clone()));
    let src = print::item_text(weir::syntax::ItemRef::Fn(&prog.fns[0]));
    let mut prog = parse(FileId::USER, "expr.w", &src).map_err(|err| format!("{err}\n{src}"))?;
    let f = prog.fns.pop().expect("one fn");
    match (f.body.stmts.is_empty(), f.body.tail) {
        (true, Some(t)) => Ok(*t),
        _ => Err(format!("not a lone tail expression:\n{src}")),
    }
}

#[hegel::test(test_cases = 1000)]
fn printed_expressions_reparse_to_themselves(tc: TestCase) {
    let e = tc.draw(gen_expr(4));
    let back = reparse_expr(&e).unwrap_or_else(|err| panic!("{err}"));
    assert_eq!(erased(&back), erased(&e), "printed:\n{}", print::expr(&e));
}

#[test]
fn an_array_of_one_name_before_a_block_is_not_read_as_a_reflected_literal() {
    let var = |v: &str| mk(ExprKind::Var(v.into()));
    let one = |e: Expr| Box::new(mk(ExprKind::ArrayLit(vec![e])));
    let empty = || blk(Vec::new(), None);
    // `{ [b] }` reads as the start of `[v] { [f]: e }`, `{}` as `[v] {}`.
    let array_tail = || blk(Vec::new(), Some(*one(var("b"))));
    let for_ = |hi: Box<Expr>, inclusive, body| ExprKind::For {
        label: None,
        var: "a".into(),
        var_span: Span::default(),
        lo: Box::new(mk(ExprKind::Unit)),
        hi,
        inclusive,
        body,
    };
    let x = Box::new(var("x"));
    let gt = mk(ExprKind::Binary(BinOp::Gt, x, one(var("b"))));
    let cases = [
        for_(one(var("a")), false, empty()),
        for_(one(var("a")), true, array_tail()),
        for_(one(mk(ExprKind::Bool(false))), false, empty()),
        for_(Box::new(gt), false, empty()),
        ExprKind::If(one(var("a")), empty(), empty()),
        ExprKind::Match {
            mode: MatchMode::Value,
            scrutinee: one(var("a")),
            arms: Vec::new(),
        },
        ExprKind::Par {
            cap: "th".into(),
            cap_span: Span::default(),
            var: "i".into(),
            n: one(var("a")),
            body: array_tail(),
        },
    ];
    for kind in cases {
        let e = mk(kind);
        let back = reparse_expr(&e).unwrap_or_else(|err| panic!("{err}"));
        assert_eq!(erased(&back), erased(&e), "printed:\n{}", print::expr(&e));
    }
}

#[test]
fn a_comparison_inside_the_right_operand_of_a_less_than_is_not_a_type_list() {
    let unit = || Box::new(mk(ExprKind::Unit));
    let inner = mk(ExprKind::Binary(BinOp::Gt, unit(), unit()));
    let e = mk(ExprKind::Binary(
        BinOp::Lt,
        Box::new(mk(ExprKind::Var("a".into()))),
        Box::new(inner),
    ));
    let back = reparse_expr(&e).unwrap_or_else(|err| panic!("{err}"));
    assert_eq!(erased(&back), erased(&e), "printed:\n{}", print::expr(&e));
}

#[test]
fn a_dereferenced_path_into_an_array_literal_is_not_read_as_capabilities() {
    let array = mk(ExprKind::ArrayLit(vec![mk(ExprKind::Unit)]));
    let e = mk(ExprKind::Deref(
        Box::new(mk(ExprKind::Field(Box::new(array), "f".into()))),
        Vec::new(),
    ));
    let back = reparse_expr(&e).unwrap_or_else(|err| panic!("{err}"));
    assert_eq!(erased(&back), erased(&e), "printed:\n{}", print::expr(&e));
}

#[hegel::test(test_cases = 500)]
fn printed_types_reparse_to_themselves(tc: TestCase) {
    let t = tc.draw(gen_ty(3));
    let mut prog = parse(FileId::USER, "ty.w", "fn main(p: Int) -> Unit {}\n").expect("parses");
    prog.fns[0].params[0].ty = t.clone();
    let src = print::item_text(weir::syntax::ItemRef::Fn(&prog.fns[0]));
    let prog = parse(FileId::USER, "ty.w", &src).unwrap_or_else(|err| panic!("{err}\n{src}"));
    let back = &prog.fns[0].params[0].ty;
    // Modulo spans: a `dyn` type's capability parameters carry their binders' positions.
    assert_eq!(erased(back), erased(&t), "printed: {src}");
}

/// A program naming each item, parameter and local by any word of the grammar, written raw: it
/// is the tree of the same program under plain names, and its printed text is that tree again.
/// Each type stands before each word that may follow one, where a `const` item's keyword does
/// not (`fn() -> const portable`).
#[hegel::test(test_cases = 500)]
fn programs_named_by_words_reparse_to_themselves(tc: TestCase) {
    let template = "\
struct n0: forget copy { n8: Int }
enum n1: forget { n2(n0), n3 }
effect n4 { tail op n9(n10: n0) -> n0 ensures result.n8 < n10.n8; }
limit n5 = ground {};
pub const n6: Int = 1;
#[inline]
fn n7(n10: fn() -> n0 portable, n11: fn(n0) -> n0 within n5) -> n0 within n5 requires n12 < 1 { n10 }
pub fn n13(n10: &n0) -> &{n10} n0 requires n10.n8 < n6 { n10 }
const fn n14(n10: Array[n6] n0) -> n0 ensures n10 < n6 { n7(n10, n10) }
handler n15[n12: n4](n10: n0) for n4 { tail n9(n11: n0) { n11 } }
const n16: n0 = n0 { n8: n6 };
";
    // Neither a built-in type's name, which no item may take, nor two items of one name.
    let words: Vec<&str> = (WORDS.iter().copied())
        .filter(|w| !weir::syntax::TYPE_KEYWORDS.contains(w))
        .collect();
    let mut names: Vec<&str> = Vec::new();
    while names.len() < 17 {
        let from = tc.draw(gs::integers::<usize>().max_value(words.len() - 1));
        let free = (0..words.len()).map(|k| words[(from + k) % words.len()]);
        let next = free.into_iter().find(|w| !names.contains(w));
        names.push(next.expect("more words than names"));
    }
    // From the last, so `n1` is not read in `n10`.
    let named = |text: &str, form: &dyn Fn(usize) -> (String, String)| {
        (0..names.len()).rev().fold(text.to_string(), |t, k| {
            let (from, to) = form(k);
            t.replace(&from, &to)
        })
    };
    let src = named(template, &|k| (format!("n{k}"), format!("r#{}", names[k])));
    let want = named(
        &erased(&parse(FileId::USER, "plain.w", template).expect("parses")),
        &|k| (format!("\"n{k}\""), format!("\"{}\"", names[k])),
    );
    let prog = parse(FileId::USER, "raw.w", &src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    assert_eq!(erased(&prog), want, "written:\n{src}");
    let text = print::program(&prog);
    let back = parse(FileId::USER, "back.w", &text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(erased(&back), want, "printed:\n{text}");
}

/// An item's limit and its return type, which may end in a `fn` type whose own limit slot is
/// open: the printer parenthesises such a return type when the item has a limit, so the `within`
/// it writes after it is the item's (owner answer 1). An inline hint, any or none, prints on
/// its own line before the item and reads back.
#[hegel::test(test_cases = 500)]
fn printed_fn_items_reparse_to_themselves(tc: TestCase) {
    let mut prog = parse(FileId::USER, "item.w", "fn f() -> Unit {}\n").expect("parses");
    let mut f = prog.fns.pop().expect("one fn");
    f.ret = tc.draw(gen_ty(3));
    f.limit = tc.draw(gs::booleans()).then(|| gen_bound(&tc));
    f.inline = tc
        .draw(gs::booleans())
        .then(|| pick(&tc, weir::syntax::InlineHint::ALL));
    let src = print::item_text(weir::syntax::ItemRef::Fn(&f));
    let back = parse(FileId::USER, "item.w", &src).unwrap_or_else(|err| panic!("{err}\n{src}"));
    let g = &back.fns[0];
    assert_eq!(
        (erased(&g.ret), erased(&g.limit), g.inline),
        (erased(&f.ret), erased(&f.limit), f.inline),
        "printed: {src}"
    );
}

/// A clause's inline hint, any or none on each clause of a handler, prints on its own line
/// before the clause and reads back on the same clause.
#[hegel::test(test_cases = 200)]
fn printed_clause_hints_reparse_to_themselves(tc: TestCase) {
    let src = "effect E { tail op a() -> Int; fallible op b() -> Int; once op c() -> Unit; }\n\
               handler H for E { tail a() { 1 } fallible b() { 2 } once c() cont k { resume k(()) } }\n";
    let mut prog = parse(FileId::USER, "h.w", src).expect("parses");
    let mut h = prog.handlers.pop().expect("one handler");
    for c in &mut h.clauses {
        c.inline = tc
            .draw(gs::booleans())
            .then(|| pick(&tc, weir::syntax::InlineHint::ALL));
    }
    let text = print::item_text(weir::syntax::ItemRef::Handler(&h));
    let effect = src.lines().next().expect("the effect line");
    let printed = format!("{effect}\n{text}\n");
    let back =
        parse(FileId::USER, "h.w", &printed).unwrap_or_else(|err| panic!("{err}\n{printed}"));
    let hints =
        |h: &weir::syntax::HandlerDecl| h.clauses.iter().map(|c| c.inline).collect::<Vec<_>>();
    assert_eq!(hints(&back.handlers[0]), hints(&h), "printed: {printed}");
}

/// A `dyn` type's `fn` takes no `within` and no `portable` (R-Dyn), so those ending a `fn` type
/// whose result is a `dyn` box are the outer `fn` type's: the parser once gave them to the
/// box's `fn` and rejected the printed type (found by `printed_types_reparse_to_themselves`).
#[test]
fn within_and_portable_after_a_dyn_are_the_enclosing_fn_types() {
    for (t, limit) in [
        ("fn() -> Box[_] dyn fn() -> Unit portable", false),
        (
            "fn() -> Box[_] dyn fn() -> Unit within quiet portable",
            true,
        ),
    ] {
        let src = format!("fn main(p: {t}) -> Unit {{}}\n");
        let prog = parse(FileId::USER, "ty.w", &src).unwrap_or_else(|err| panic!("{err}\n{src}"));
        let back = &prog.fns[0].params[0].ty;
        let Ty::Fn(f) = back else {
            panic!("not a `fn` type: {back}")
        };
        assert!(f.portable && f.limit.is_some() == limit, "{back}");
        let Ty::Dyn(_, _, _, d) = &f.ret else {
            panic!("not a `dyn` result: {back}")
        };
        assert!(
            !d.portable && d.limit.is_none() && matches!(d.ret, Ty::Unit),
            "{back}"
        );
        assert_eq!(back.to_string(), t);
    }
}

/// A `.w` file's text names each import as its `use` binds it, but only where the text holds a
/// name: a string, a byte string, a label and a hole spelling an import's Core W name keep it,
/// and a character or a numeric literal does not end the scan early. The printer once renamed
/// every matching word, literals included, so the reprinted program changed its values.
#[test]
fn import_names_are_restored_only_in_identifiers() {
    let src = r#"use std::buf::{Buf, Buf::capacity as bcap, Buf::is_empty as empty};
fn f(b: &Buf<Int>) -> usize {
    let s = "Buf__std__buf \"bcap\" Buf__std__buf__capacity\\";
    let y = b"Buf__std__buf__is_empty\\";
    let q = '"';
    let e = '\'';
    let n = 0x1fu8;
    let h: Bool = ?Buf__std__buf;
    loop 'Buf__std__buf { break 'Buf__std__buf; };
    if empty(b) { 0usize } else { bcap(b) }
}
"#;
    let printed = roundtrip(&Analysis::new("aliases.w", src)).unwrap_or_else(|e| panic!("{e}"));
    for kept in [
        r#""Buf__std__buf \"bcap\" Buf__std__buf__capacity\\""#,
        r#"b"Buf__std__buf__is_empty\\""#,
        "'\"'",
        "?Buf__std__buf",
        "loop 'Buf__std__buf {",
        "break 'Buf__std__buf;",
        "fn f(b: &Buf<Int>",
        "if empty(b) { 0usize } else { bcap(b) }",
    ] {
        assert!(printed.contains(kept), "`{kept}` not in:\n{printed}");
    }
}

/// `r#w` is the name `w` wherever a name stands, prints with its `r#` only where the bare word
/// would be read as something else, and is quoted plainly in a message; a name a `use` binds raw
/// leaves the bare word its meaning.
#[test]
fn a_raw_identifier_is_a_name_and_no_word() {
    let src = r#"use std::buf::{Buf, Buf::capacity as r#copy};
const r#fn: Int = 3;
struct Group: forget copy { r#requires: Int, r#if: Int }
fn r#loop(r#x: Int, g: r#Group) -> Int { if r#x < r#fn { r#x } else { g.r#if } }
fn main() -> Int {
    let r#match = Group { r#requires: 1, r#if: 2 };
    let done: Unit = (r#match.r#if = 4);
    r#match.r#requires +% r#loop(5, r#match)
}
fn room(b: &Buf<Int>) -> usize { r#copy(b) }
"#;
    let printed = roundtrip(&Analysis::new("raw.w", src)).unwrap_or_else(|e| panic!("{e}"));
    for line in [
        "use std::buf::{Buf, Buf::capacity as r#copy};",
        "const r#fn: Int = 3;",
        "struct Group: forget copy {",
        "    r#requires: Int,",
        "    if: Int,",
        "fn loop(x: Int, g: r#Group) -> Int {",
        "    let match = Group { r#requires: 1, if: 2 };",
        "    let done: Unit = (r#match.if = 4);",
        "    r#match.r#requires +% r#loop(5, r#match)",
        "-> usize { r#copy(b) }",
    ] {
        assert!(printed.contains(line), "`{line}` not in:\n{printed}");
    }
    let bad = "fn main() -> Int { let r#if = \"s\"; r#if +% 1 }\n";
    let an = Analysis::new("raw.w", bad);
    let msgs: Vec<&str> = (an.report().expect("parses").diags.iter())
        .map(|d| d.msg.as_str())
        .collect();
    assert!(
        !msgs.is_empty() && msgs.iter().all(|m| !m.contains("r#")),
        "{msgs:?}"
    );
}

/// `type_name<` starts the built-in's call, so a literal of a generic struct so named is raw,
/// where the literal of a plain one is not.
#[test]
fn a_generic_literal_named_as_a_built_in_is_raw() {
    let src = "struct r#type_name<T>: forget { x: T }
fn main() -> Int {
    let a = r#type_name<Int> { x: 1 };
    a.x
}
";
    let printed = roundtrip(&Analysis::new("raw.w", src)).unwrap_or_else(|e| panic!("{e}"));
    let line = "let a = r#type_name<Int> { x: 1 };";
    assert!(printed.contains(line), "`{line}` not in:\n{printed}");
}

/// Each `dyn[c]` box is one nesting level (syntax.md "Lexical"): the parser once read the boxed
/// operand outside the bound, so a long enough chain of boxes overflowed the stack where any
/// other chain is `nesting too deep`. Half the bound in boxes stays under it and meets the
/// closure check; the bound's worth is past it. On a thread of `weir`'s own stack, whatever the
/// harness's.
#[test]
fn dyn_boxes_count_against_the_nesting_bound() {
    let max = weir::syntax::MAX_NESTING as usize;
    let error = |boxes: usize| {
        let src = format!(
            "fn main() -> Unit {{ let b = {}|x: Int| -> Int {{ x }}; }}\n",
            "dyn[a] ".repeat(boxes)
        );
        let parsed = std::thread::Builder::new()
            .stack_size(weir::STACK_BYTES)
            .spawn(move || parse(FileId::USER, "dyn.w", &src).map(drop))
            .expect("parser thread starts")
            .join()
            .expect("parser does not panic");
        parsed.expect_err("a box of a box is no closure literal")
    };
    let under = error(max / 2);
    assert!(under.contains("boxes a closure literal"), "{under}");
    let past = error(max);
    assert!(past.contains("nesting too deep"), "{past}");
}

/// A fact term; with `consts`, it may add or subtract `N` and `M`, which the program declares,
/// up to three times in all.
fn fact_term(tc: &TestCase, consts: bool) -> FactTerm {
    let k = if consts {
        tc.draw(gs::integers::<usize>().max_value(3))
    } else {
        0
    };
    let consts = (0..k)
        .map(|_| FactConst {
            sign: pick(tc, &[Sign::Plus, Sign::Minus]),
            name: pick(tc, &["N", "M"]).into(),
            value: None,
        })
        .collect();
    let offset = i128::from(tc.draw(gs::integers::<i64>().min_value(-20).max_value(20)));
    if tc.draw(gs::booleans()) {
        return FactTerm {
            path: Vec::new(),
            offset,
            consts,
        };
    }
    let n = 1 + tc.draw(gs::integers::<usize>().max_value(2));
    let path = (0..n).map(|_| word(tc, &["i", "j", "v", "len"])).collect();
    FactTerm {
        path,
        offset,
        consts,
    }
}

fn require(tc: &TestCase) -> Require {
    Require {
        lhs: fact_term(tc, true),
        op: pick(
            tc,
            &[
                FactOp::Lt,
                FactOp::Le,
                FactOp::Gt,
                FactOp::Ge,
                FactOp::Eq,
                FactOp::Ne,
            ],
        ),
        rhs: fact_term(tc, true),
        span: Span::default(),
    }
}

#[hegel::test(test_cases = 500)]
fn printed_requires_reparse_to_themselves(tc: TestCase) {
    let mut atoms = vec![require(&tc)];
    atoms.extend(many(&tc, 2, || require(&tc)));
    let consts = "const N: Int = 3;\nconst M: Int = 4;\n";
    let main = "fn main(i: Int, j: Int, v: Int) -> Unit {}\n";
    let mut f = (parse(FileId::USER, "req.w", main)
        .expect("parses")
        .fns
        .pop())
    .expect("one fn");
    f.requires = atoms.clone();
    let src = format!(
        "{consts}{}\n",
        print::item_text(weir::syntax::ItemRef::Fn(&f))
    );
    let prog = parse(FileId::USER, "req.w", &src).unwrap_or_else(|err| panic!("{err}\n{src}"));
    assert_eq!(
        erased(&prog.fns[0].requires),
        erased(&atoms),
        "parsed: {src}"
    );
    roundtrip(&Analysis::new("req.w", &src)).unwrap_or_else(|e| panic!("{e}"));
}

/// A capability bound's `row {…}`: effect and ground atom names and wildcards in bound words
/// (`names any|except {…}`, then `ground [except] {…}` or none), as R-Bound prints and
/// declares them (decision 5780).
fn bound_row(tc: &TestCase) -> Vec<BoundRowAtom> {
    many(tc, 3, || {
        if tc.draw(gs::booleans()) {
            return BoundRowAtom::Name(word(tc, &["Log", "Signal", "halt", "heap"]));
        }
        let except = tc
            .draw(gs::booleans())
            .then(|| many(tc, 2, || word(tc, &["Log", "Stdout"])));
        let ground = tc.draw(gs::booleans()).then(|| GroundSpec {
            except: tc.draw(gs::booleans()),
            atoms: (GroundAtom::ALL.into_iter())
                .filter(|_| tc.draw(gs::booleans()))
                .fold(Ground::NONE, Ground::with),
        });
        BoundRowAtom::Rest { except, ground }
    })
}

#[hegel::test(test_cases = 500)]
fn printed_bound_rows_reparse_to_themselves(tc: TestCase) {
    let p = CapParam {
        name: "c".to_string(),
        effect: "Log".to_string(),
        region: None,
        bound: BoundDecl {
            row: Some(bound_row(&tc)),
            span: Some(Span::default()),
            ..BoundDecl::default()
        },
        span: Span::default(),
        binder: Some(Span::default()),
        effect_args: Vec::new(),
        reserve: false,
    };
    let src = format!("fn f[{p:#}]() -> Unit {{}}\n");
    let prog = parse(FileId::USER, "row.w", &src).unwrap_or_else(|err| panic!("{err}\n{src}"));
    assert_eq!(
        erased(&prog.fns[0].caps[0].bound.row),
        erased(&p.bound.row),
        "parsed: {src}"
    );
}

/// The surface spelling of a `fn` type (`SurfaceTy`, what messages and hover print) reparses to
/// a type of the same shape: each `fn` type of a chain keeps its own limit, `portable` and row,
/// the printer parenthesising a result where that type would take what follows it. Each level
/// is drawn with or without `within nodiv`, `portable` and a row `Panic`, written in Core W with
/// every result in parentheses so the drawn shape is the parsed one.
#[hegel::test(test_cases = 300)]
fn surface_printed_fn_types_reparse_to_their_shape(tc: TestCase) {
    use weir::surface::read::{ast, parse as sparse};
    let depth = tc.draw(gs::integers::<usize>().min_value(1).max_value(3));
    let levels: Vec<(bool, bool, bool)> = (0..depth)
        .map(|_| {
            let b = || tc.draw(gs::booleans());
            (b(), b(), b())
        })
        .collect();
    let mut core = "Int".to_string();
    for &(limit, portable, row) in levels.iter().rev() {
        core = format!(
            "fn{}() -> ({core}){}{}",
            if row { "[p: Panic]" } else { "" },
            if limit { " within nodiv" } else { "" },
            if portable { " portable" } else { "" }
        );
    }
    let src = format!("limit nodiv = ground {{ halt }};\nfn main(p: {core}) -> Unit {{}}\n");
    let prog = parse(FileId::USER, "ty.w", &src).unwrap_or_else(|err| panic!("{err}\n{src}"));
    let printed = weir::syntax::SurfaceTy(&prog.fns[0].params[0].ty).to_string();
    let text = format!("fn f(p: {printed}) {{}}\n");
    let (root, errors) = sparse::parse(FileId::USER, &text);
    assert!(errors.is_empty(), "{errors:?}\nprinted: {printed}");
    let file = sparse::build(FileId::USER, &text, &root).expect("builds");
    let ast::ItemKind::Fn(f) = &file.items[0].kind else {
        panic!("a fn");
    };
    let mut ty = f.params[0].ty.as_ref().expect("typed");
    for (k, &(limit, portable, row)) in levels.iter().enumerate() {
        let ast::TyKind::Fn {
            ret,
            row: r,
            limit: l,
            portable: p,
            ..
        } = &ty.kind
        else {
            panic!("level {k} is no `fn` type: {printed}");
        };
        assert_eq!(
            (l.is_some(), p.is_some(), !r.is_empty()),
            (limit, portable, row),
            "level {k} of {printed} (from {core})"
        );
        if k + 1 < levels.len() {
            ty = ret.as_deref().expect("a result");
        }
    }
}
