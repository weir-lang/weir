//! What is in scope at a position of a buffer besides its items, read off its lossless tree
//! alone: the locals declared before the position (each with how its declaration types it,
//! `decl::Binder`), the type parameters around it, and what `Self` is there. Completion lists
//! it; `typing` types a local by it.

use super::decl::{self, Binder};
use crate::surface::read::cst::{Node, SyntaxKind as K};
use crate::surface::read::lex::{Sym, TokenKind};

/// A local in scope: its name, how its declaration types it, the byte its scope starts at, and
/// the text of its declaration.
pub(in crate::lsp) struct Local<'a> {
    pub(in crate::lsp) name: &'a str,
    pub(in crate::lsp) binder: Binder,
    pub(super) from: u32,
    pub(in crate::lsp) written: &'a str,
}

/// What `Self` is at a position: the type of the `impl` around it, or the implementor of the
/// trait around it; each by its node's bytes.
#[derive(Clone, Copy)]
pub(super) enum SelfAt {
    Impl(u32, u32),
    Trait(u32, u32),
}

/// What is in scope at a position of the buffer besides items: the locals, outermost first,
/// the type parameters, and what `Self` is.
#[derive(Default)]
pub(in crate::lsp) struct Scope<'a> {
    pub(in crate::lsp) locals: Vec<Local<'a>>,
    pub(in crate::lsp) tparams: Vec<&'a str>,
    /// The type of the `impl` around the position, as written.
    pub(in crate::lsp) self_written: Option<&'a str>,
    pub(super) self_at: Option<SelfAt>,
}

impl<'a> Scope<'a> {
    /// The innermost local named `name` in scope at byte `at`.
    pub(in crate::lsp) fn local(&self, name: &str, at: u32) -> Option<&Local<'a>> {
        (self.locals.iter().rev()).find(|l| l.name == name && l.from <= at)
    }
}

fn bind<'a>(
    locals: &mut Vec<Local<'a>>,
    name: &'a str,
    binder: Binder,
    from: u32,
    written: &'a str,
) {
    locals.push(Local {
        name,
        binder,
        from,
        written,
    });
}

/// What is in scope at byte `offset` of `src`, whose tree is `root`.
pub(in crate::lsp) fn scope<'a>(root: &Node, src: &'a str, offset: u32) -> Scope<'a> {
    let mut scope = Scope::default();
    let mut at = Some(root);
    while let Some(n) = at {
        enter(n, src, offset, &mut scope);
        at = n
            .child_nodes()
            .find(|c| c.lo < offset && (offset < c.hi || (offset == c.hi && !decl::closed(c))));
    }
    scope
}

/// Adds what node `n`, which holds `offset`, binds before it.
fn enter<'a>(n: &Node, src: &'a str, offset: u32, scope: &mut Scope<'a>) {
    for p in (n.child_node(K::TParams).iter()).flat_map(|t| t.child_nodes_of(K::TParam)) {
        scope.tparams.extend(decl::name(p, src));
    }
    match n.kind {
        K::Impl => {
            scope.self_written = decl::impl_type(n, src);
            scope.self_at = Some(SelfAt::Impl(n.lo, n.hi));
        }
        K::Trait => scope.self_at = Some(SelfAt::Trait(n.lo, n.hi)),
        _ => {}
    }
    let binds_params = matches!(
        n.kind,
        K::Fn | K::ImplMethod | K::TraitMethod | K::Clause | K::ExprClosure
    );
    let locals = &mut scope.locals;
    // Every input is evaluated outside the scope of all of the loop bindings.
    if n.kind == K::ExprWith
        && n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Assign))
        && let Some(body) = n.child_node(K::Block).filter(|body| body.lo < offset)
        && let Some(name) = decl::name(n, src)
    {
        bind(locals, name, Binder::Unknown, body.lo, "with");
    }
    if n.kind == K::ExprFor {
        let Some(body) = n.child_node(K::Block).filter(|body| body.lo < offset) else {
            return;
        };
        for t in n.tokens().filter(|t| t.kind == TokenKind::Ident) {
            bind(locals, t.text(src), Binder::Unknown, body.lo, "for");
        }
    }
    for c in n.child_nodes().filter(|c| c.hi <= offset) {
        match c.kind {
            K::Param if binds_params => {
                if let Some(pattern) = c.child_node(K::Pattern) {
                    pattern_binders(pattern, src, c.hi, locals);
                } else if let Some(name) = decl::name(c, src) {
                    bind(locals, name, decl::param_binder(c), c.hi, name);
                }
            }
            K::Recv => {
                let recv = decl::written(c, src);
                bind(locals, "self", Binder::Recv(c.lo, c.hi), c.hi, recv);
            }
            K::StmtWith if c.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Assign)) => {
                if let Some(t) = c.tokens().find(|t| t.kind == TokenKind::Ident) {
                    bind(locals, t.text(src), Binder::Unknown, c.hi, "with");
                }
            }
            K::StmtLet => match c.child_node(K::Pattern) {
                Some(pattern) => pattern_binders(pattern, src, c.hi, locals),
                None => {
                    if let Some((name, binder)) = decl::let_binder(c) {
                        bind(locals, name.text(src), binder, c.hi, decl::written(c, src));
                    }
                }
            },
            // An `if let` or `while let` binds its pattern's names in the block after it.
            K::Pattern | K::LetCond => pattern_binders(c, src, c.hi, locals),
            _ => {}
        }
    }
    if n.kind == K::Error {
        broken_lets(n, src, locals);
    }
}

/// The `let`s of `n`, a statement that did not parse, whose initializer parsed, each in scope
/// from its initializer's end and typed by it, its `;` there or not (`let h = f()` above the
/// line being written). One after the place asked about is out of its scope by that.
fn broken_lets<'a>(n: &Node, src: &'a str, locals: &mut Vec<Local<'a>>) {
    use crate::surface::read::cst::Child;
    // The `let` being read: its name once seen, and whether its `=` was.
    let mut open: Option<(Option<&'a str>, bool)> = None;
    for c in &n.children {
        match (c, &mut open) {
            (Child::Token(t), _) if t.text(src) == "let" => open = Some((None, false)),
            // `mut`, which a `let` takes no more, is a keyword token.
            (Child::Token(t), Some((name @ None, _))) if t.kind == TokenKind::Ident => {
                *name = Some(t.text(src));
            }
            (Child::Token(t), Some((Some(_), eq))) if t.kind == TokenKind::Sym(Sym::Assign) => {
                *eq = true;
            }
            (Child::Node(e), Some((Some(name), true))) => {
                bind(locals, name, Binder::Init(e.lo, e.hi), e.hi, "let");
                open = None;
            }
            _ => {}
        }
    }
}

/// The names a pattern binds, in scope from byte `from`: each alternative or field that is one
/// lower-case name.
fn pattern_binders<'a>(pattern: &Node, src: &'a str, from: u32, locals: &mut Vec<Local<'a>>) {
    for c in pattern.child_nodes() {
        pattern_binders(c, src, from, locals);
    }
    if pattern.kind == K::PatternAlt
        && pattern.child_node(K::PatRest).is_some()
        && let Some(t) = pattern.tokens().find(|t| t.kind == TokenKind::Ident)
    {
        bind(locals, t.text(src), Binder::Unknown, from, "slice pattern");
        return;
    }
    if !matches!(pattern.kind, K::PatternAlt | K::PatField) || pattern.child_nodes().count() > 0 {
        return;
    }
    let mut tokens = pattern.tokens();
    if let (Some(t), None) = (tokens.next(), tokens.next())
        && t.kind == TokenKind::Ident
        && t.text(src).starts_with(|c: char| c.is_ascii_lowercase())
    {
        bind(
            locals,
            t.text(src),
            Binder::Unknown,
            from,
            "pattern binding",
        );
    }
}
