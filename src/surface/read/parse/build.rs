//! Builds the typed surface AST (`ast::File`) from a lossless CST (`cst::Node`) with no errors.
//! Here the `Builder`, its token and node helpers and the types (parameters, bounds, rows, fact
//! terms); the items (`item.rs`) call them and the expressions (`expr.rs`), which call them too.
//! A type reaches an expression (an array's length written in place) through `expr`.

mod chain;
mod expr;
mod item;

use super::super::ast::*;
use super::super::cst::{Child, Node, SyntaxKind};
use super::super::lex::{Sym, Token, TokenKind};
use super::starts_upper;
use crate::surface::{SRule, SurfaceError};
use crate::syntax::{
    Abi, BoundAttr, BoundDecl, BoundOptIn, BoundRowAtom, CapArg, CapArgKind, Count, Destr, Edges,
    FactOp, FactTerm, FileId, FloatTy, GroundSpec, HERE, InlineHint, Inside, IntTy, Kind,
    RegionCap, Sign, Span,
};

/// The typed view of `root`, the tree of `src`, or an `S-Name` per identifier containing `__`,
/// which elaboration reserves for the names it generates (surface.md §2): no later pass checks a
/// name for it. The message quotes the identifier from the source (`HERE`), since a message's
/// words that look like generated names are renamed to what they stand for.
pub fn build(file: FileId, src: &str, root: &Node) -> Result<File, Vec<SurfaceError>> {
    let mut reserved = Vec::new();
    root.each_token(&mut |t| {
        let name = match t.kind {
            TokenKind::Ident => t.text(src),
            TokenKind::Label => &t.text(src)[1..],
            _ => return,
        };
        if name.contains("__") {
            reserved.push(SurfaceError::new(
                SRule::Name,
                t.span(file),
                format!("identifier `{HERE}` may not contain `__` (reserved for generated names)"),
            ));
        }
    });
    if !reserved.is_empty() {
        return Err(reserved);
    }
    let builder = Builder::new(file, src);
    let built = builder.file(root, Bodies::Parse);
    let malformed = builder.malformed.into_inner();
    match malformed.is_empty() {
        true => Ok(built),
        false => Err(malformed),
    }
}

/// `build` of a tree of the embedded std, which holds no reserved identifier (tests/std.rs
/// checks each file with `build`): its every program skips the scan. `bodies` is how `root`
/// was parsed (`parse_tokens`), `numbers` what a build of less than the whole file numbers what it
/// lifts by.
pub fn build_std(
    file: FileId,
    src: &str,
    root: &Node,
    bodies: Bodies,
    numbers: Option<Numbers>,
) -> File {
    Builder::of_std(file, src, numbers).file(root, bodies)
}

/// A reached std item and its lifted constants. `index` counts written items, not `use` lines,
/// so a `const _` has the same name as in a whole-file build; `numbers` as `build_std`'s.
pub fn build_std_item(
    file: FileId,
    src: &str,
    node: &Node,
    index: usize,
    numbers: Numbers,
) -> (Item, Vec<Item>) {
    let builder = Builder::of_std(file, src, Some(numbers));
    let item = builder.item(node, index);
    (item, builder.lifted.into_inner())
}

/// The number of the `const` lifted at a place, in a build of its whole file.
pub type Numbers<'a> = &'a dyn std::ops::Fn(u32) -> usize;

/// Where each `const` of the std file parsed whole as `root` is lifted, and its number.
pub fn std_numbers(src: &str, root: &Node) -> Vec<(u32, usize)> {
    let builder = Builder::of_std(FileId::OUTSIDE, src, None);
    builder.file(root, Bodies::Parse);
    builder.numbered.into_inner()
}

/// A string literal's text without its quotes.
fn unquote(lit: &str) -> &str {
    &lit[1..lit.len() - 1]
}

struct Builder<'s> {
    file: FileId,
    src: &'s str,
    /// What numbers what is lifted where less than the whole file is built (`build_std`).
    numbers: Option<Numbers<'s>>,
    /// Where each `const` was lifted, and its number.
    numbered: std::cell::RefCell<Vec<(u32, usize)>>,
    /// The `const` items expressions written in place elaborate to, in the order met
    /// (`lift_const`).
    lifted: std::cell::RefCell<Vec<Item>>,
    /// The `const`s of the blocks being built, innermost last: each one's name as written and
    /// the name its item takes (`block_consts_in`).
    block_consts: std::cell::RefCell<Vec<(String, String)>>,
    /// How many `const`s blocks of the file have declared.
    block_const_count: std::cell::Cell<usize>,
    /// The `S-Inline` errors of the hints met (`hint`).
    refused: std::cell::RefCell<Vec<SurfaceError>>,
    /// The `S-Parse` errors of built-in types written with arguments they do not take.
    malformed: std::cell::RefCell<Vec<SurfaceError>>,
    /// The built-in types' names an item or an import of the file takes (`hidable_type`).
    hidden: std::cell::RefCell<Vec<String>>,
    /// The comparison chains' locals named so far (`__cmpN`, chain.rs).
    cmp_temps: std::cell::Cell<usize>,
}

/// What the roots of a clause's fact terms may name (surface.md §2); any other root starts the
/// constant part.
struct FactScope<'a> {
    /// A parameter or `self`; in an `invariant`, a field.
    value: &'a dyn std::ops::Fn(&str) -> bool,
    /// Whether `result` names the result: in `ensures`.
    result: bool,
    /// The names the chain's guard binds.
    payload: &'a [&'a Ident],
    /// The item's type parameters, which no constant reads.
    tparam: &'a dyn std::ops::Fn(&str) -> bool,
}

impl FactScope<'_> {
    /// Whether the clause binds `name`: a guard's name, a value or `result`.
    fn binds(&self, name: &str) -> bool {
        self.payload.iter().any(|p| p.name == name)
            || (self.value)(name)
            || (self.result && name == "result")
    }

    /// The place `e` reads when it is one rooted at a name the scope binds: `x`, `x.f`, `x.0`,
    /// and `x.len()` as the field path `x.len`.
    fn place(&self, e: &Expr) -> Option<Place> {
        match &e.kind {
            ExprKind::Name(id) => {
                // A guard's names are the innermost binders.
                let root = if self.payload.iter().any(|p| p.name == id.name) {
                    PlaceRoot::Payload(id.clone())
                } else if (self.value)(&id.name) {
                    PlaceRoot::Value(id.clone())
                } else if self.result && id.name == "result" {
                    PlaceRoot::Result(id.span)
                } else {
                    return None;
                };
                Some(Place {
                    root,
                    fields: Vec::new(),
                })
            }
            ExprKind::Field(inner, f) => {
                let mut p = self.place(inner)?;
                p.fields.push(f.clone());
                Some(p)
            }
            ExprKind::MethodCall {
                recv,
                method,
                targs: None,
                args,
            } if method.name == "len" && args.is_empty() => {
                let mut p = self.place(recv)?;
                p.fields.push(method.clone());
                Some(p)
            }
            _ => None,
        }
    }
}

impl<'s> Builder<'s> {
    fn new(file: FileId, src: &'s str) -> Self {
        Builder {
            file,
            src,
            numbers: None,
            numbered: Default::default(),
            lifted: Default::default(),
            refused: Default::default(),
            malformed: Default::default(),
            hidden: Default::default(),
            block_consts: Default::default(),
            block_const_count: Default::default(),
            cmp_temps: Default::default(),
        }
    }

    /// The builder of a file of the embedded std, or of an item of one.
    fn of_std(file: FileId, src: &'s str, numbers: Option<Numbers<'s>>) -> Self {
        Builder {
            numbers,
            ..Self::new(file, src)
        }
    }

    /// The number of what is lifted at `at`, the `count`th of its kind built.
    fn number(&self, at: Span, count: usize) -> usize {
        let k = self.numbers.map_or(count, |of| of(at.lo));
        self.numbered.borrow_mut().push((at.lo, k));
        k
    }

    /// The inline hint member `n` is written with (surface.md §3), when it takes one: `refusal`
    /// is why it takes none, the end of an `S-Inline` message naming what it is and why native
    /// code compiles no call of it. Each hint refused, each after the first and each of no
    /// known form is an `S-Inline` error at its attribute.
    fn hint(&self, n: &Node, refusal: Option<&str>) -> Hint {
        let mut taken: Hint = None;
        for (_, a) in n.attrs(self.src).filter(|(k, _)| k.is_hint()) {
            let at = a.span(self.file);
            let written = a.text(self.src);
            let written = written.trim();
            let form = (a.tokens().skip(2))
                .take_while(|t| t.kind != TokenKind::Sym(Sym::RBracket))
                .map(|t| self.text(t))
                .collect::<String>();
            let err = |msg: String| SurfaceError::new(SRule::Inline, at, msg);
            let e = match (InlineHint::from_name(&form), taken, refusal) {
                (None, ..) => err(format!(
                    "`{written}` is no inline hint: write `#[inline]` (a hint to inline its calls), `#[inline(always)]` (inline every call), `#[inline(never)]` (inline none) or `#[cold]` (seldom called)"
                )),
                (Some(_), Some((first, _)), _) => err(format!(
                    "`{written}` after `#[{}]`: a function, method or clause takes one inline hint",
                    first.name()
                )),
                (Some(_), None, Some(why)) => err(format!("`{written}` on {why}")),
                (Some(h), None, None) => {
                    taken = Some((h, at));
                    continue;
                }
            };
            self.refused.borrow_mut().push(e);
        }
        taken
    }

    fn text(&self, t: &Token) -> &'s str {
        t.text(self.src)
    }

    fn ident_tok(&self, t: &Token) -> Ident {
        Ident {
            name: self.text(t).to_string(),
            span: t.span(self.file),
        }
    }

    fn label_tok(&self, t: &Token) -> Ident {
        let text = self.text(t);
        Ident {
            name: text.strip_prefix('\'').unwrap_or(text).to_string(),
            span: t.span(self.file),
        }
    }

    fn ident_toks(&self, n: &Node) -> Vec<Ident> {
        n.tokens()
            .filter(|t| t.kind == TokenKind::Ident)
            .map(|t| self.ident_tok(t))
            .collect()
    }

    /// A `QualName` node: its segments, the last one the item's name.
    fn qual_name(&self, n: &Node) -> QualName {
        let mut module = self.ident_toks(n);
        let name = module.pop().expect("a path has a segment");
        QualName { module, name }
    }

    fn qual_names_in(&self, n: &Node) -> Vec<QualName> {
        (n.child_nodes_of(SyntaxKind::QualName))
            .map(|p| self.qual_name(p))
            .collect()
    }

    fn first_qual_name(&self, n: &Node) -> QualName {
        self.qual_name(
            n.child_node(SyntaxKind::QualName)
                .expect("the parser wrote a path"),
        )
    }

    fn first_ident(&self, n: &Node) -> Ident {
        n.tokens()
            .find(|t| t.kind == TokenKind::Ident)
            .map(|t| self.ident_tok(t))
            .expect("expected identifier token")
    }

    /// Whether `n` has the keyword `k` among its direct tokens.
    fn has_kw(&self, n: &Node, k: &str) -> bool {
        n.tokens()
            .any(|t| t.kind == TokenKind::Kw && self.text(t) == k)
    }

    /// The control kind among `n`'s direct keyword tokens.
    fn kind_kw(&self, n: &Node) -> Option<(Kind, Span)> {
        n.tokens()
            .filter(|t| t.kind == TokenKind::Kw)
            .find_map(|t| Some((Kind::from_name(self.text(t))?, t.span(self.file))))
    }

    /// The loop label of `n` (`'a: loop`, `break 'a`), when written.
    fn label_in(&self, n: &Node) -> Option<Ident> {
        n.tokens()
            .find(|t| t.kind == TokenKind::Label)
            .map(|t| self.label_tok(t))
    }

    /// The `for<r, …>` region binders of a `fn` type or closure `n`.
    fn rparams_in(&self, n: &Node) -> Vec<Ident> {
        n.child_node(SyntaxKind::FnRParams)
            .map_or_else(Vec::new, |rp| self.ident_toks(rp))
    }

    fn bound_expr(&self, n: &Node) -> BoundExpr {
        let terms = (n.child_nodes())
            .filter_map(|t| match t.kind {
                SyntaxKind::QualName => Some(BoundTerm::Named(self.qual_name(t))),
                SyntaxKind::BoundParts => Some(self.bound_parts(t)),
                _ => None,
            })
            .collect();
        BoundExpr {
            terms,
            span: n.span(self.file),
        }
    }

    fn bound_parts(&self, n: &Node) -> BoundTerm {
        let names = n.child_node(SyntaxKind::BoundNames).map(|c| {
            let names = self.qual_names_in(c);
            if self.has_kw(c, "only") {
                BoundNames::Only(names)
            } else if self.has_kw(c, "except") {
                BoundNames::Except(names)
            } else {
                BoundNames::Any
            }
        });
        let ground = n
            .child_node(SyntaxKind::BoundGround)
            .map(|c| self.ground_spec(c));
        let edges = n.child_node(SyntaxKind::Edges).map(|e| self.edges(e));
        BoundTerm::Parts {
            names,
            ground,
            edges,
        }
    }

    /// A `BoundGround` node: `ground [except] {atom, …}`.
    fn ground_spec(&self, c: &Node) -> GroundSpec {
        let atoms = (c.tokens())
            .filter(|t| t.kind == TokenKind::Kw)
            .filter_map(|t| crate::syntax::GroundAtom::from_name(self.text(t)))
            .fold(crate::syntax::Ground::NONE, crate::syntax::Ground::with);
        GroundSpec {
            except: self.has_kw(c, "except"),
            atoms,
        }
    }

    /// The `const` expression `e` written in place elaborates to (surface.md §10): `len__k`, a
    /// `usize`, or `fact__k`, of `e`'s type, the file's `k`th, an item of the file's module, so
    /// `e` is read at module scope; its name.
    fn lift_const(&self, e: Expr, from: LiftedFrom, shown: String) -> Ident {
        let span = e.span;
        // A fact's `const` is named at no text, so navigation from a name inside `e` reaches
        // that name's declaration; a length's name stands in an expression, where errors point.
        let (prefix, at, ty) = match from {
            LiftedFrom::Len => {
                let usize = Ty {
                    kind: TyKind::Fixed(IntTy::Usize),
                    span,
                };
                ("len", span, Some(usize))
            }
            LiftedFrom::Fact { .. } => {
                let at = Span {
                    hi: span.lo,
                    ..span
                };
                ("fact", at, None)
            }
            LiftedFrom::Check | LiftedFrom::Block => unreachable!("written, not lifted"),
            LiftedFrom::Default => unreachable!("a default is lifted by `field_default`"),
        };
        let name = Ident {
            name: format!(
                "{prefix}__{}",
                self.number(span, self.lifted.borrow().len())
            ),
            span: at,
        };
        self.push_lifted(name, ty, e, span, Lifted { shown, from })
    }

    /// The `const` the field `field` of `owner`, a struct `S` or a variant `E__0V`, written
    /// `field: ty = e`, lifts `e` to (surface.md §3): `default__S__0f`, of the field's type, an
    /// item of the file's module, so `e` is read at module scope. Named at no text, as a fact's
    /// is, and from its owner and field, so a file's numbering of its other lifted `const`s does
    /// not move it.
    fn field_default(&self, owner: &str, field: &Ident, ty: Option<Ty>, e: Expr) -> Ident {
        let name = Ident {
            // The digit separates trailing and leading underscores (`A_.b` vs `A._b`).
            name: format!("default__{owner}__0{}", field.name),
            span: Span {
                hi: e.span.lo,
                ..e.span
            },
        };
        let shown = self.shown(e.span);
        let from = LiftedFrom::Default;
        // The item spans its type, the field's, and `e`.
        let span = Span {
            lo: ty.as_ref().map_or(e.span.lo, |t| t.span.lo),
            ..e.span
        };
        self.push_lifted(name, ty, e, span, Lifted { shown, from })
    }

    /// Adds the lifted `const` `name: ty = e`, spanning `span`, to the file; its name.
    fn push_lifted(
        &self,
        name: Ident,
        ty: Option<Ty>,
        e: Expr,
        span: Span,
        lifted: Lifted,
    ) -> Ident {
        let c = Const {
            name: name.clone(),
            ty,
            init: e,
            span,
            lifted: Some(lifted),
        };
        self.lifted.borrow_mut().push(Item {
            public: false,
            test: None,
            kind: ItemKind::Const(c),
            span,
        });
        name
    }

    /// The `const` an in-place length `e` elaborates to (`lift_const`).
    fn len_const(&self, e: Expr) -> Ident {
        let shown = self.shown(e.span);
        self.lift_const(e, LiftedFrom::Len, shown)
    }

    /// Brings the `const`s of block `n` into scope, each in the whole of it, as an item's name
    /// is; how many were in scope before, which `end_block_consts` goes back to.
    fn block_consts_in(&self, n: &Node) -> usize {
        let mut scope = self.block_consts.borrow_mut();
        let outer = scope.len();
        for c in n.child_nodes_of(SyntaxKind::Const) {
            let Ident { name, span } = self.first_ident(c);
            if name == "_" {
                continue;
            }
            // A second one of the block's takes the first's item name, declared twice.
            let core = match scope[outer..].iter().find(|(n, _)| *n == name) {
                Some((_, core)) => core.clone(),
                None => {
                    let k = self.block_const_count.get();
                    self.block_const_count.set(k + 1);
                    let k = self.number(span, k);
                    // No module's name starts with a digit, so none's item is spelled so.
                    format!("{name}__{k}b")
                }
            };
            scope.push((name, core));
        }
        outer
    }

    fn end_block_consts(&self, outer: usize) {
        self.block_consts.borrow_mut().truncate(outer);
    }

    /// `id`, a value read or bound, under the item name of the innermost block's `const` it is
    /// the name of. A binder so named is one named like a `const`, which W-Name refuses.
    fn const_name(&self, id: Ident) -> Ident {
        let scope = self.block_consts.borrow();
        match scope.iter().rev().find(|(n, _)| *n == id.name) {
            Some((_, core)) => Ident {
                name: core.clone(),
                span: id.span,
            },
            None => id,
        }
    }

    /// The `const` at statement `n` of a block, as an item of the file.
    fn block_const(&self, n: &Node) {
        let mut name = self.const_name(self.first_ident(n));
        let shown = self.first_ident(n).name;
        let from = match name.name == "_" {
            true => {
                let k = self.block_const_count.get();
                self.block_const_count.set(k + 1);
                name.name = format!("check__{}b", self.number(name.span, k));
                LiftedFrom::Check
            }
            false => LiftedFrom::Block,
        };
        let c = self.const_item(n, name, Some(Lifted { shown, from }));
        self.push_lifted(c.name, c.ty, c.init, c.span, c.lifted.expect("lifted"));
    }

    /// The source at `span`, each run of whitespace one space.
    fn shown(&self, span: Span) -> String {
        let text = &self.src[span.lo as usize..span.hi as usize];
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// The facts of a `requires` or `invariant` clause, `&&` and `,` alike.
    fn facts(&self, clause: Option<&Node>, scope: &FactScope) -> Vec<Fact> {
        (clause.into_iter())
            .flat_map(|c| c.child_nodes_of(SyntaxKind::FactAtom))
            .flat_map(|a| self.fact(a, scope))
            .collect()
    }

    /// The chains of an `ensures` clause whose terms may read the values `value` names; no
    /// constant reads a type parameter `tparam` names.
    fn ensures(
        &self,
        clause: Option<&Node>,
        value: &dyn std::ops::Fn(&str) -> bool,
        tparam: &dyn std::ops::Fn(&str) -> bool,
    ) -> Vec<EnsureChain> {
        let chains = (clause.into_iter()).flat_map(|c| c.child_nodes_of(SyntaxKind::FactChain));
        chains
            .map(|ch| {
                let guard = (ch.child_node(SyntaxKind::FactGuard))
                    .and_then(|g| g.child_node(SyntaxKind::Pattern))
                    .map(|p| self.pattern(p));
                let mut payload = Vec::new();
                if let Some(g) = &guard {
                    g.binders(&mut payload);
                }
                let scope = FactScope {
                    value,
                    result: true,
                    payload: &payload,
                    tparam,
                };
                let facts = (ch.child_nodes_of(SyntaxKind::FactAtom))
                    .flat_map(|a| self.fact(a, &scope))
                    .collect();
                EnsureChain { guard, facts }
            })
            .collect()
    }

    /// The facts of atom `n`: `a op b`; one per adjacent pair of a chain `a op b op c …`, each
    /// at its pair's span; `x >= lo` and `x < hi` (`x <= hi` for `..=`) of `x in lo..hi`, both
    /// at the atom's span.
    fn fact(&self, n: &Node, scope: &FactScope) -> Vec<Fact> {
        let nodes: Vec<&Node> = n.child_nodes_of(SyntaxKind::FactTerm).collect();
        // Each term once: a term may lift a `const` (`lift_const`).
        let terms: Vec<Term> = nodes.iter().map(|t| self.term(t, scope)).collect();
        let mut ops = n.tokens().filter_map(|t| match t.kind {
            TokenKind::Sym(Sym::Lt) => Some(FactOp::Lt),
            TokenKind::Sym(Sym::Le) => Some(FactOp::Le),
            TokenKind::Sym(Sym::Gt) => Some(FactOp::Gt),
            TokenKind::Sym(Sym::Ge) => Some(FactOp::Ge),
            TokenKind::Sym(Sym::EqEq) => Some(FactOp::Eq),
            TokenKind::Sym(Sym::Ne) => Some(FactOp::Ne),
            // `x in lo..=hi`'s upper bound is inclusive.
            TokenKind::Sym(Sym::DotDot) => Some(FactOp::Lt),
            TokenKind::Sym(Sym::DotDotEq) => Some(FactOp::Le),
            _ => None,
        });
        if n.tokens().any(|t| t.kind == TokenKind::Kw) {
            let span = n.span(self.file);
            let [x, lo, hi] = <[Term; 3]>::try_from(terms).unwrap();
            return vec![
                Fact {
                    lhs: x.clone(),
                    op: FactOp::Ge,
                    rhs: lo,
                    span,
                },
                Fact {
                    lhs: x,
                    op: ops.next().unwrap(),
                    rhs: hi,
                    span,
                },
            ];
        }
        (ops.enumerate())
            .map(|(i, op)| Fact {
                lhs: terms[i].clone(),
                op,
                rhs: terms[i + 1].clone(),
                span: Span {
                    hi: nodes[i + 1].span(self.file).hi,
                    ..nodes[i].span(self.file)
                },
            })
            .collect()
    }

    /// An origin range's bound: `path + offset`, or an integer literal alone (negative with a
    /// `-`).
    fn origin_term(&self, n: &Node) -> FactTerm {
        let path: Vec<String> = n
            .tokens()
            .filter(|t| t.kind == TokenKind::Ident)
            .map(|t| self.text(t).to_string())
            .collect();
        let magnitude = n.tokens().find_map(|t| match t.kind {
            TokenKind::Int(v, _) => Some(i128::from(v)),
            _ => None,
        });
        let minus = n.child_node(SyntaxKind::FactSign).is_some()
            || n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Minus));
        let offset = magnitude.map_or(0, |v| if minus { -v } else { v });
        FactTerm {
            path,
            offset,
            consts: Vec::new(),
        }
    }

    /// Fact term `n` split (surface.md §2) at its `+`, `-` and unary `-`, parenthesised or not:
    /// a place rooted at a name `scope` binds read once with a plus sign, integers summed, and
    /// each other operand alone a signed `const`: one named by its path, or the `fact__k` it
    /// lifts to.
    fn term(&self, n: &Node, scope: &FactScope) -> Term {
        let e = self.expr(n.child_nodes().next().expect("a term holds an expression"));
        let mut term = Term::default();
        self.split(n, e, Sign::Plus, scope, &mut term);
        term
    }

    fn split(&self, n: &Node, e: Expr, sign: Sign, scope: &FactScope, term: &mut Term) {
        let span = e.span;
        let k = match e.kind {
            ExprKind::Binary(BinOp::Add, a, b) => {
                self.split(n, *a, sign, scope, term);
                return self.split(n, *b, sign, scope, term);
            }
            ExprKind::Binary(BinOp::Sub, a, b) => {
                self.split(n, *a, sign, scope, term);
                return self.split(n, *b, sign.times(Sign::Minus), scope, term);
            }
            ExprKind::Unary(UnOp::Neg, a) => {
                return self.split(n, *a, sign.times(Sign::Minus), scope, term);
            }
            ExprKind::Int(v, _) => {
                term.offset += sign.apply(i128::from(v));
                return;
            }
            kind => {
                let e = Expr { kind, span };
                if sign == Sign::Plus
                    && term.place.is_none()
                    && let Some(p) = scope.place(&e)
                {
                    term.place = Some(p);
                    return;
                }
                self.term_const(n, e, scope)
            }
        };
        term.consts.push((sign, k));
    }

    /// Operand `e` of term `n`'s constant part: a `const` path but a built-in type's member
    /// (`u64::MAX`), which is an expression; a name no constant reads; else lifted.
    fn term_const(&self, n: &Node, e: Expr, scope: &FactScope) -> TermConst {
        match e.kind {
            ExprKind::Name(id) if scope.binds(&id.name) => TermConst::Unreachable(id),
            ExprKind::Name(id) => TermConst::Named(vec![id]),
            ExprKind::Path(mut path) if (scope.tparam)(&path[0].name) => {
                TermConst::Unreachable(path.swap_remove(0))
            }
            ExprKind::Path(path) if !super::type_word(&path[0].name) => TermConst::Named(path),
            kind => {
                let e = Expr { kind, span: e.span };
                let mut unreachable = Vec::new();
                self.unreachable_in(n, e.span, scope, &mut unreachable);
                let shown = self.shown(e.span);
                TermConst::Lifted(self.lift_const(e, LiftedFrom::Fact { unreachable }, shown))
            }
        }
    }

    /// The spans within `at` of `n`'s names that no constant reads: the clause's binders and
    /// the item's type parameters.
    fn unreachable_in(&self, n: &Node, at: Span, scope: &FactScope, out: &mut Vec<Span>) {
        n.each_token(&mut |t| {
            let s = t.span(self.file);
            let name = self.text(t);
            if t.kind == TokenKind::Ident
                && at.lo <= s.lo
                && s.hi <= at.hi
                && (scope.binds(name) || (scope.tparam)(name))
            {
                out.push(s);
            }
        });
    }

    fn recv(&self, n: &Node) -> Recv {
        let has_amp = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Amp));
        let has_mut = self.has_kw(n, "mut");
        let kind = match (has_amp, has_mut) {
            (false, _) => RecvKind::Value,
            (true, false) => RecvKind::Shared,
            (true, true) => RecvKind::Mut,
        };
        Recv {
            kind,
            span: n.span(self.file),
        }
    }

    fn param(&self, n: &Node) -> Param {
        self.param_named(self.const_name(self.first_ident(n)), n)
    }

    /// The parameter `n`, named `name`: its own name, or the one its pattern is bound from.
    fn param_named(&self, name: Ident, n: &Node) -> Param {
        let inner = n.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
        // `name: &out T`: the `&` and `out` tokens are direct children of the fn parameter.
        let out = self.has_kw(n, "out");
        let ty = match inner {
            Some(t) if out => {
                let span = t.span;
                Some(Ty {
                    kind: TyKind::Borrow {
                        mutable: true,
                        ty: Box::new(t),
                        origins: None,
                    },
                    span,
                })
            }
            other => other,
        };
        Param {
            name,
            ty,
            out,
            // `mut name: T` on a handler field: its first token (R-SharedState).
            mutable: (n.tokens().next())
                .is_some_and(|t| t.kind == TokenKind::Kw && self.text(t) == "mut"),
            // `pub name: T` on a struct field (surface.md §11).
            public: self.has_kw(n, "pub"),
            // A struct field's `= e`, lifted by `struct_decl`.
            default: None,
            span: n.span(self.file),
        }
    }

    fn tparams_in(&self, n: &Node) -> Vec<TParam> {
        let Some(tps) = n.child_node(SyntaxKind::TParams) else {
            return Vec::new();
        };
        tps.child_nodes_of(SyntaxKind::TParam)
            .map(|tp| self.tparam(tp))
            .collect()
    }

    fn tparam(&self, n: &Node) -> TParam {
        let name = self.first_ident(n);
        let kind = if !super::starts_upper(&name.name) {
            TParamKind::Region
        } else {
            TParamKind::Type(self.bounds_in(n))
        };
        let default = n.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
        TParam {
            name,
            kind,
            default,
            span: n.span(self.file),
        }
    }

    /// The bounds of a type parameter or a `where` predicate `n`, in order.
    fn bounds_in(&self, n: &Node) -> Vec<TBound> {
        let mut bounds = Vec::new();
        for ch in n.child_nodes() {
            match ch.kind {
                SyntaxKind::TBound => {
                    let id = ch.tokens().next().map(|t| self.ident_tok(t)).unwrap();
                    let b = match (Destr::from_name(&id.name), id.name.as_str()) {
                        (Some(d), _) => TBound::Destr(d, id.span),
                        (None, "copy") => TBound::Copy(id.span),
                        (None, "portable") => TBound::Portable(id.span),
                        (None, "fix") => TBound::Fix(id.span),
                        (None, "owned") => TBound::Owned(id.span),
                        // An effect parameter, `E: effect`, which `handler_decl` takes apart.
                        (None, "effect") => continue,
                        (None, w) => unreachable!("the parser admits no bound `{w}`"),
                    };
                    bounds.push(b);
                }
                SyntaxKind::DropsBound => {
                    let atoms = self.qual_names_in(ch);
                    bounds.push(TBound::Drops(atoms, ch.span(self.file)));
                }
                SyntaxKind::TraitBound => {
                    let tr = self.first_qual_name(ch);
                    let args = self.targs_in(ch).unwrap_or_default();
                    let assoc = (ch.child_node(SyntaxKind::TArgs).into_iter())
                        .flat_map(|ta| ta.child_nodes_of(SyntaxKind::AssocArg))
                        .map(|a| {
                            let ty = self.ty(a.child_node(SyntaxKind::Ty).unwrap());
                            (self.first_ident(a), ty)
                        })
                        .collect();
                    bounds.push(TBound::Trait(tr, args, assoc));
                }
                SyntaxKind::FnBound => {
                    // `Fn(A, B) -> R` is `Fn2<A, B, R>`; no `-> R` is `-> Unit`.
                    let kw = (ch.tokens().find(|t| t.kind == TokenKind::Kw))
                        .expect("`Fn` opens the bound");
                    let has_arrow = ch.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Arrow));
                    let mut args: Vec<Ty> = (ch.child_nodes_of(SyntaxKind::Ty))
                        .map(|t| self.ty(t))
                        .collect();
                    let arity = args.len() - usize::from(has_arrow);
                    let at = kw.span(self.file);
                    if !has_arrow {
                        args.push(Ty {
                            kind: TyKind::Unit,
                            span: at,
                        });
                    }
                    let tr = Ident {
                        name: format!("Fn{arity}"),
                        span: at,
                    };
                    bounds.push(TBound::Trait(QualName::bare(tr), args, Vec::new()));
                }
                SyntaxKind::ReflectBound => bounds.push(TBound::Reflect {
                    structs_only: self.has_kw(ch, "struct"),
                    traits: self.qual_names_in(ch),
                    span: ch.span(self.file),
                }),
                _ => {}
            }
        }
        bounds
    }

    pub(super) fn row_in(&self, n: &Node) -> Vec<RowAtom> {
        let Some(r) = n.child_node(SyntaxKind::Row) else {
            return Vec::new();
        };
        let with = r
            .tokens()
            .next()
            .expect("a row starts at `with`")
            .span(self.file);
        let mut atoms: Vec<RowAtom> = Vec::new();
        // The spaces since the last token, while no line break or comment is among them.
        let mut gap = None;
        for c in &r.children {
            match c {
                // A row's nodes are its atoms.
                Child::Node(a) => {
                    let mut atom = self.row_atom(a, with);
                    atom.gap = gap.take();
                    atoms.push(atom);
                }
                Child::Token(t) if t.kind == TokenKind::Trivia => {
                    let spaces = self.text(t).chars().all(|c| c == ' ' || c == '\t');
                    gap = spaces.then(|| t.span(self.file));
                }
                Child::Token(t) => {
                    gap = None;
                    if t.kind == TokenKind::Sym(Sym::Comma)
                        && let Some(last) = atoms.last_mut()
                    {
                        last.comma = Some(t.span(self.file));
                    }
                }
            }
        }
        atoms
    }

    /// A row's atom `n`, the row's `with` at `with`; its comma is the row's to set.
    fn row_atom(&self, n: &Node, with: Span) -> RowAtom {
        let name = (n.tokens().find(|t| t.kind == TokenKind::Ident)).map(|t| self.ident_tok(t));
        let atom = self.first_qual_name(n);
        let targs = self.targs_in(n).unwrap_or_default();
        let region = n
            .child_node(SyntaxKind::Region)
            .map(|r| self.region_node(r));
        let bound = n
            .child_node(SyntaxKind::BoundDecl)
            .map(|b| self.bound_decl(b))
            .unwrap_or_default();
        let reserve = (n.tokens()).any(|t| t.kind == TokenKind::Kw && self.text(t) == "reserve");
        RowAtom {
            name,
            atom,
            targs,
            region,
            bound,
            reserve,
            span: n.span(self.file),
            with,
            gap: None,
            comma: None,
            by: None,
        }
    }

    /// `within B` among `n`'s children: a function's limit, or one a site refuses.
    fn within_in(&self, n: &Node) -> Option<Within> {
        let at = n
            .tokens()
            .find(|t| t.kind == TokenKind::Kw && self.text(t) == "within")?;
        Some(Within {
            at: at.span(self.file),
            expr: self.bound_expr(n.child_node(SyntaxKind::BoundExpr)?),
        })
    }

    fn bound_decl(&self, n: &Node) -> BoundDecl {
        let kinds = n
            .child_nodes_of(SyntaxKind::BoundOpKind)
            .map(|ok| {
                let op = self.first_ident(ok).name;
                let k = Kind::from_name(self.text(ok.tokens().last().unwrap())).unwrap();
                (op, k)
            })
            .collect();
        let mut attrs = Vec::new();
        let mut opt_in = Vec::new();
        for t in n.tokens() {
            if t.kind == TokenKind::Ident {
                if let Some(x) = BoundOptIn::ALL
                    .into_iter()
                    .find(|x| x.keyword() == self.text(t))
                {
                    opt_in.push(x);
                } else if let Some(x) = BoundAttr::ALL
                    .into_iter()
                    .find(|x| x.keyword() == self.text(t))
                {
                    attrs.push(x);
                }
            }
        }
        let row = n.child_node(SyntaxKind::BoundRow).map(|r| {
            (r.children.iter())
                .filter_map(|c| match c {
                    Child::Token(t) if t.kind == TokenKind::Ident => {
                        Some(BoundRowAtom::Name(self.ident_tok(t).name))
                    }
                    Child::Node(w) if w.kind == SyntaxKind::BoundParts => Some(self.row_rest(w)),
                    _ => None,
                })
                .collect()
        });
        let inside = n
            .child_node(SyntaxKind::BoundInside)
            .map(|r| {
                (self.ident_toks(r).into_iter())
                    .map(|id| Inside::of(&id.name))
                    .collect()
            })
            .unwrap_or_default();
        BoundDecl {
            kinds,
            attrs,
            opt_in,
            row,
            inside,
            span: Some(n.span(self.file)),
        }
    }

    /// A row's wildcard (`bound_row_atom`): `names any|except {E, …} [ground [except] {…}]`.
    fn row_rest(&self, n: &Node) -> BoundRowAtom {
        let names = n.child_node(SyntaxKind::BoundNames);
        let except = (names.filter(|c| self.has_kw(c, "except")))
            .map(|c| self.ident_toks(c).into_iter().map(|id| id.name).collect());
        let ground = n
            .child_node(SyntaxKind::BoundGround)
            .map(|c| self.ground_spec(c));
        BoundRowAtom::Rest { except, ground }
    }

    fn region_node(&self, n: &Node) -> Region {
        let id = self.first_ident(n);
        Region {
            name: id.name,
            span: id.span,
        }
    }

    fn targs_in(&self, n: &Node) -> Option<Vec<Ty>> {
        n.child_node(SyntaxKind::TArgs).map(|ta| {
            ta.child_nodes_of(SyntaxKind::Ty)
                .map(|t| self.ty(t))
                .collect()
        })
    }

    /// The path of `n`'s own names, a `const`'s where a type's length reads one.
    fn const_path(&self, n: &Node) -> Vec<Ident> {
        let mut path = self.ident_toks(n);
        if path.len() == 1 {
            path = path.into_iter().map(|id| self.const_name(id)).collect();
        }
        path
    }

    /// A vector type's `<T, N>`: its lane type and its lane count, a literal or a `const` path.
    fn lanes(&self, ta: &Node) -> Option<(Ty, ByteLen)> {
        let lane = self.ty(ta.child_node(SyntaxKind::Ty)?);
        let lit = ta.tokens().find_map(|t| match &t.kind {
            TokenKind::Int(v, _) => Some(ByteLen::Lit(*v)),
            _ => None,
        });
        let path = self.const_path(ta);
        let lanes = lit.or_else(|| (!path.is_empty()).then_some(ByteLen::Const(path)))?;
        Some((lane, lanes))
    }

    fn ty(&self, n: &Node) -> Ty {
        let span = n.span(self.file);
        // `()`, `(T)`, `(A, B, …)`.
        if n.tokens()
            .next()
            .is_some_and(|t| t.kind == TokenKind::Sym(Sym::LParen))
        {
            let mut elems: Vec<Ty> = n
                .child_nodes_of(SyntaxKind::Ty)
                .map(|t| self.ty(t))
                .collect();
            let comma = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Comma));
            let kind = match elems.len() {
                0 => TyKind::Unit,
                1 if !comma => return elems.pop().expect("one type"),
                _ => TyKind::Tuple(elems),
            };
            return Ty { kind, span };
        }
        if n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Bang)) {
            return Ty {
                kind: TyKind::Never,
                span,
            };
        }
        // A `dyn` type's `+ &` marker is no reference.
        if !self.has_kw(n, "dyn") && n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Amp)) {
            let mutable = self.has_kw(n, "mut");
            let origins = n.child_node(SyntaxKind::OriginList).map(|ol| {
                ol.child_nodes_of(SyntaxKind::OriginPath)
                    .map(|p| {
                        let mut terms = p.child_nodes_of(SyntaxKind::OriginTerm);
                        let range = terms.next().map(|lo| {
                            let lo = self.origin_term(lo);
                            let hi = terms.next().map_or_else(
                                || FactTerm {
                                    offset: lo.offset + 1,
                                    ..lo.clone()
                                },
                                |hi| self.origin_term(hi),
                            );
                            (lo, hi)
                        });
                        Origin {
                            path: self.ident_toks(p),
                            range,
                        }
                    })
                    .collect()
            });
            let inner = self.ty(n.child_node(SyntaxKind::Ty).unwrap());
            return Ty {
                kind: TyKind::Borrow {
                    mutable,
                    ty: Box::new(inner),
                    origins,
                },
                span,
            };
        }
        if n.tokens()
            .next()
            .is_some_and(|t| t.kind == TokenKind::Sym(Sym::LBracket))
        {
            let len = n.tokens().find_map(|t| match &t.kind {
                TokenKind::Int(v, _) => Some(ByteLen::Lit(*v)),
                _ => None,
            });
            // The element is the child type; a `const` length's path follows the `;`, and any
            // other length is an expression node, a `const` written in place.
            let names = self.const_path(n);
            let len = len.or_else(|| (!names.is_empty()).then_some(ByteLen::Const(names)));
            let len = len.or_else(|| {
                let e = n.child_nodes().find(|c| c.kind != SyntaxKind::Ty)?;
                Some(ByteLen::Const(vec![self.len_const(self.expr(e))]))
            });
            let elem = self.ty(n.child_node(SyntaxKind::Ty).unwrap());
            return Ty {
                kind: TyKind::Array(Box::new(elem), len),
                span,
            };
        }
        if n.child_node(SyntaxKind::FnRParams).is_some() || self.has_kw(n, "fn") {
            let rparams = self.rparams_in(n);
            let has_arrow = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Arrow));
            let mut tys: Vec<Ty> = n
                .child_nodes_of(SyntaxKind::Ty)
                .map(|t| self.ty(t))
                .collect();
            let ret = if has_arrow {
                tys.pop().map(Box::new)
            } else {
                None
            };
            let row = self.row_in(n);
            let limit = (n.child_node(SyntaxKind::BoundExpr)).map(|e| self.bound_expr(e));
            let portable = (n.tokens())
                .find(|t| t.kind == TokenKind::Kw && self.text(t) == "portable")
                .map(|t| t.span(self.file));
            return Ty {
                kind: TyKind::Fn {
                    rparams,
                    params: tys,
                    ret,
                    row,
                    limit,
                    portable,
                    closed: false,
                },
                span,
            };
        }
        if self.has_kw(n, "dyn") {
            let has_arrow = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Arrow));
            let mut params: Vec<Ty> = n
                .child_nodes_of(SyntaxKind::Ty)
                .map(|t| self.ty(t))
                .collect();
            let ret = if has_arrow {
                params.pop().map(Box::new)
            } else {
                None
            };
            return Ty {
                kind: TyKind::DynFn {
                    mutable: self.has_kw(n, "FnMut"),
                    borrows: n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Plus)),
                    params,
                    ret,
                    row: self.row_in(n),
                },
                span,
            };
        }
        let idents = self.ident_toks(n);
        let first = &idents[0].name;
        let region = n
            .child_node(SyntaxKind::Region)
            .map(|r| self.region_node(r));
        let kind = match self.hidable(n, first, idents.len()) {
            Some(args) => args.map_or(TyKind::Unit, |args| TyKind::Named {
                path: idents.clone(),
                args,
                region,
            }),
            None => self.built_in(n, idents, region),
        };
        Ty { kind, span }
    }

    /// The type of node `n` where its first name `first`, of `path` names, is one a file may
    /// give a type of its own (`hidable_type`): the arguments of that type, where it has; what
    /// stands in for a built-in one written with arguments it does not take, once reported;
    /// `None` for a built-in type.
    #[allow(clippy::option_option)]
    fn hidable(&self, n: &Node, first: &str, path: usize) -> Option<Option<Vec<Ty>>> {
        if !super::hidable_type(first) || path > 1 {
            return None;
        }
        let targs = n.child_node(SyntaxKind::TArgs);
        if self.hidden.borrow().iter().any(|h| h == first) {
            return Some(Some(self.targs_in(n).unwrap_or_default()));
        }
        let given = targs.map_or(0, |ta| ta.child_nodes_of(SyntaxKind::Ty).count());
        let kind = || targs.is_some_and(|ta| ta.tokens().any(|t| self.kind_token(t).is_some()));
        let form = match first {
            "Arena" | "Fd" | "Mem" | "Unit" | "Waker" if targs.is_some() => first.to_string(),
            "Cont" | "Queue" | "Slots" if given != 1 || !kind() => format!("{first}<T, once>"),
            "Arc" | "Atomic" | "Gen" | "Mutex" | "Ptr" | "Rc" | "Ref" if given != 1 => {
                format!("{first}<T>")
            }
            "Arc" | "Gen" | "Mem" | "Ptr" | "Rc" | "Ref" => return None,
            _ if n.child_node(SyntaxKind::Region).is_some() => format!("{first}` with no `in r"),
            _ => return None,
        };
        let msg = format!(
            "the built-in type `{first}` is written `{form}`; a `struct` or `enum` of the file named so hides it"
        );
        let e = SurfaceError::new(SRule::Parse, n.span(self.file), msg);
        self.malformed.borrow_mut().push(e);
        Some(None)
    }

    /// The kind token `t` names, if one.
    fn kind_token(&self, t: &Token) -> Option<Kind> {
        Kind::from_name(self.text(t))
    }

    /// The type of node `n`, a name or path `idents` that no item of the file hides.
    fn built_in(&self, n: &Node, idents: Vec<Ident>, region: Option<Region>) -> TyKind {
        let first = &idents[0].name;
        match first.as_str() {
            "Unit" => TyKind::Unit,
            "Int" => TyKind::Int,
            "Bool" => TyKind::Bool,
            "char" => TyKind::Char,
            "Str" => TyKind::Str,
            "Waker" => TyKind::Waker,
            "Fd" => TyKind::Fd,
            "Mem" => TyKind::Mem(region),
            "Arena" => TyKind::Arena,
            "Self" if idents.len() == 1 => TyKind::SelfTy,
            s if IntTy::from_name(s).is_some() => TyKind::Fixed(IntTy::from_name(s).unwrap()),
            s if FloatTy::from_name(s).is_some() => TyKind::Float(FloatTy::from_name(s).unwrap()),
            "Box" | "Ref" | "Gen" | "Ptr" => {
                let mut args = self.targs_in(n).unwrap();
                let inner = Box::new(args.remove(0));
                match first.as_str() {
                    "Box" => TyKind::Box(inner, region),
                    "Ref" => TyKind::Ref(inner, region),
                    "Ptr" => TyKind::Ptr(inner, region),
                    _ => TyKind::Gen(inner, region),
                }
            }
            "Rc" | "Arc" => {
                let mut args = self.targs_in(n).unwrap();
                let count = match first.as_str() {
                    "Rc" => Count::Plain,
                    _ => Count::Atomic,
                };
                TyKind::Rc(count, Box::new(args.remove(0)), region)
            }
            "Atomic" | "Mutex" => {
                let mut args = self.targs_in(n).unwrap();
                let inner = Box::new(args.remove(0));
                match first.as_str() {
                    "Atomic" => TyKind::Atomic(inner),
                    _ => TyKind::Mutex(inner),
                }
            }
            "Simd" | "Mask" => match n
                .child_node(SyntaxKind::TArgs)
                .and_then(|ta| self.lanes(ta))
            {
                Some((lane, lanes)) => TyKind::Simd {
                    mask: first == "Mask",
                    lane: Box::new(lane),
                    lanes,
                },
                None => TyKind::Named {
                    path: idents.clone(),
                    args: Vec::new(),
                    region,
                },
            },
            "Cont" | "Queue" | "Slots" => {
                let ta = n.child_node(SyntaxKind::TArgs).unwrap();
                let inner = Box::new(self.ty(ta.child_node(SyntaxKind::Ty).unwrap()));
                let k = ta.tokens().find_map(|t| self.kind_token(t)).unwrap();
                match first.as_str() {
                    "Cont" => TyKind::Cont(inner, k),
                    "Queue" => TyKind::Queue(inner, k),
                    _ => TyKind::Slots(inner, k),
                }
            }
            "Tracked" => TyKind::Tracked(self.targs_in(n).unwrap_or_default()),
            "Pool" => TyKind::Pool(self.targs_in(n).unwrap_or_default()),
            _ => TyKind::Named {
                args: self.targs_in(n).unwrap_or_default(),
                path: idents,
                region,
            },
        }
    }

    fn edges(&self, n: &Node) -> Edges {
        let mut e = Edges::default();
        for t in n.tokens() {
            if t.kind == TokenKind::Kw {
                match self.text(t) {
                    "A" => e.a = true,
                    "S" => e.s = true,
                    _ => {}
                }
            }
        }
        e
    }
}
