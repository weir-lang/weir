//! The lossless concrete syntax tree of a surface file: nodes of a kind over tokens (spans of
//! the source), trivia included.

use super::ast::ItemAttr;
use super::lex::{DocKind, Token, TokenKind};
use crate::syntax::{FileId, ItemId, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyntaxKind {
    File,
    Use,
    UseList,
    /// `as name` after an imported item or module.
    UseAlias,
    Item,
    /// An attribute before an item or a member (`ast::ItemAttr`): `#[test]`, `#[builtin]`,
    /// `#[on_abort = f]`, `#[inline]`, `#[inline(always)]` or `#[inline(never)]`.
    ItemAttr,
    /// `#[builtin] type Name<…>;`: a built-in type's declaration.
    BuiltinType,
    Effect,
    /// `default battr+` of an effect: the bound its bare capability atoms take.
    EffectDefault,
    Op,
    OpParam,
    /// `limit NAME = BEXPR;` (effect-bounds.md §4.2).
    LimitItem,
    /// `row Name = atoms;`: its atoms a `Row` whose first token is `=`.
    RowItem,
    /// A bound expression: terms joined by `+`, each a `QualName` (a `limit` item) or a
    /// `BoundParts`.
    BoundExpr,
    /// Written components of a bound, at least one: `BoundNames`, `BoundGround`, `Edges`.
    BoundParts,
    /// `names any`, `names only {E, …}` or `names except {E, …}`.
    BoundNames,
    /// `ground [except] {atom, …}`.
    BoundGround,
    Struct,
    /// `[pub] ty`, one field of a tuple struct, `struct N(pub A, B);`: the field `_i` of its place.
    TupleField,
    Attr,
    /// `unsafe portable(T, …)` among a struct's attributes (U3): the type parameters it names.
    UnsafePortable,
    /// `align(N)` among a struct's or enum's attributes (systems.md §19).
    AlignAttr,
    DropGlue,
    Enum,
    Variant,
    Fn,
    Recv,
    Param,
    Extern,
    ExternRow,
    /// `link "sym"` in an extern's row's place (W-Link).
    ExternLink,
    /// `[extern] static NAME: ty [link "sym"];`
    Static,
    /// `const NAME: ty = e;`
    Const,
    Handler,
    HandlerAttr,
    /// `in c` after a handler's effect: the capability whose region an `Alloc`/`Free` handler serves.
    HandlerServes,
    Clause,
    Finally,
    /// `..c`, a handler's last item: the ops it writes no clause for go to capability `c`.
    Forward,
    Trait,
    TraitMethod,
    Impl,
    /// `H<σ̄>` after `impl`: a named generic impl.
    ImplName,
    ImplTrait,
    /// `= H` ending an `impl` without a body: the canonical impl is named impl `H`.
    ImplAlias,
    ImplMethod,
    /// `type X;` in a trait, `type X = U;` in an impl: an associated type.
    AssocType,
    /// `row E;` in a trait: its associated row, which each impl fixes (closure rows).
    AssocRow,
    /// `X = U` among a trait bound's arguments: an associated type bound.
    AssocArg,
    TParams,
    TParam,
    TBound,
    DropsBound,
    TraitBound,
    /// `Fn(τ̄) [-> τ]`: a closure trait bound, `FnK<τ̄, τ>`.
    FnBound,
    /// `reflect [struct] [(Tr, …)]`.
    ReflectBound,
    Row,
    RowAtom,
    /// `name` or `m::name`, `a::b::name`: an effect, trait, handler or bound named where only an
    /// item can be (a row, a bound, `for`, an effect's parents, a bound's `names`).
    QualName,
    /// `requires` and its comma-separated atoms.
    Requires,
    /// `ensures` and its comma-separated atoms.
    Ensures,
    /// `where` and its comma-separated predicates.
    Where,
    /// `X::A: bounds`, one predicate of a `where`.
    WherePred,
    /// `invariant` after a struct's attributes and its comma-separated atoms.
    Invariant,
    /// `term op term`, one comparison.
    FactAtom,
    /// One comma-separated item of `ensures`: an optional guard and its `&&`-joined atoms.
    FactChain,
    /// `V(pat) =>` before an `ensures` chain: its atoms speak of the payload of variant `V`.
    FactGuard,
    /// A fact term: an expression at additive precedence.
    FactTerm,
    /// An origin range's bound: `path ± int` or an integer.
    OriginTerm,
    /// The `-` of a negative integer literal origin term.
    FactSign,
    BoundDecl,
    BoundOpKind,
    BoundRow,
    /// `inside(x, …)` of a bound: the names inside the parentheses.
    BoundInside,
    Region,
    Ty,
    TArgs,
    OriginList,
    OriginPath,
    FnRParams,
    /// `edges {A, S}`: a bound's edges component.
    Edges,
    Block,
    StmtLet,
    StmtWith,
    StmtExpr,
    Expr,
    ExprUnit,
    ExprLit,
    /// `f"…{e}…"`: its `Interp` piece tokens, each hole's expression between two.
    ExprInterp,
    ExprName,
    ExprPath,
    ExprCall,
    ExprMethodCall,
    ExprField,
    ExprStructLit,
    /// `..e`, last in a struct literal's braces.
    StructBase,
    ExprNew,
    ExprUnary,
    ExprBorrow,
    ExprBinary,
    /// `a..b` or `a..=b`, a range value.
    ExprRange,
    /// `x in lo..hi` or `x in lo..=hi`: whether `x` lies in the range (its `..` is its own token).
    ExprIn,
    /// `e is p`: whether `e` matches the pattern `p`, which binds nothing.
    ExprIs,
    /// `a ?? b`: the payload of an `Option`, else `b`.
    ExprCoalesce,
    ExprTry,
    ExprIndex,
    IndexArg,
    /// `[x; n]`, a repeat.
    ExprArray,
    /// `[a, b, …]`, a list.
    ExprArrayList,
    ExprAssign,
    ExprIf,
    ExprMatch,
    ExprLoop,
    ExprWhile,
    /// `let pattern = [&[mut]] scrutinee`: the condition of an `if let` or a `while let`.
    LetCond,
    ExprFor,
    /// `comptime for x in <FieldDomain> { … }`.
    ExprFieldLoop,
    /// `variants::<T>()`, `fields::<T>()` or `v.fields()`.
    FieldDomain,
    /// `x.[f]`.
    ExprReflectField,
    /// `T { [f]: e }` or `[v] { [f]: e }`.
    ExprReflectLit,
    /// `comptime match [&[mut]] x { [v](p) => e }`.
    ExprReflectMatch,
    ExprBlock,
    ExprWrapping,
    ExprShield,
    /// `within BEXPR { … }`.
    ExprWithin,
    /// `unsafe { … }`.
    ExprUnsafe,
    ExprWith,
    ExprClosure,
    /// `move(x, y on_abort g)` before a closure's parameters.
    MoveList,
    /// One entry of a `MoveList`: a name and an optional `on_abort` `Guard`.
    MoveEntry,
    /// `dyn [mut] closure`.
    ExprDyn,
    ExprOnAbort,
    ExprDestroy,
    ExprForget,
    ExprDiscard,
    ExprResume,
    ExprCancel,
    ExprPar,
    ExprReturn,
    ExprBreak,
    ExprContinue,
    ExprHole,
    ExprParen,
    /// `(a, b, …)`: a tuple of two or more expressions (a trailing `,` allowed).
    ExprTuple,
    FieldInit,
    CapArgs,
    CapArg,
    Args,
    Arm,
    /// `if e` of a `match` arm.
    ArmGuard,
    /// A pattern: one `PatternAlt`, or several separated by `|`.
    Pattern,
    /// One alternative: `_`, a literal, a binder, a variant with argument `Pattern`s, or a
    /// struct with `PatField`s.
    PatternAlt,
    /// `f` or `f: p` of a struct pattern.
    PatField,
    /// `..` of an array pattern, its rest, or `..[n]`, a segment of `n` elements: a `Pattern`
    /// of its own, or under the `PatternAlt` of `x @ ..` or `x @ ..[n]`.
    PatRest,
    Guard,
    /// A body a declarations parse (`parse::Bodies::Skip`) keeps unparsed: its tokens, `{`
    /// through the matching `}`, as the lexer gave them.
    Skipped,
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Child {
    Node(Node),
    Token(Token),
}

/// A tree node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub kind: SyntaxKind,
    pub children: Vec<Child>,
    pub lo: u32,
    pub hi: u32,
}

impl Node {
    pub fn new(kind: SyntaxKind, children: Vec<Child>, lo: u32, hi: u32) -> Self {
        Self {
            kind,
            children,
            lo,
            hi,
        }
    }

    pub fn span(&self, file: FileId) -> Span {
        Span {
            file,
            item: ItemId::FILE,
            lo: self.lo,
            hi: self.hi,
        }
    }

    /// Concatenates the text in `src` of every token in the subtree in order.
    pub fn text(&self, src: &str) -> String {
        let mut out = String::new();
        self.each_token(&mut |t| out.push_str(t.text(src)));
        out
    }

    pub fn child_nodes(&self) -> impl Iterator<Item = &Node> {
        self.children.iter().filter_map(|c| match c {
            Child::Node(n) => Some(n),
            Child::Token(_) => None,
        })
    }

    pub fn child_node(&self, kind: SyntaxKind) -> Option<&Node> {
        self.child_nodes().find(|n| n.kind == kind)
    }

    pub fn child_nodes_of(&self, kind: SyntaxKind) -> impl Iterator<Item = &Node> {
        self.child_nodes().filter(move |n| n.kind == kind)
    }

    /// All non-trivia, non-EOF direct child tokens.
    pub fn tokens(&self) -> impl DoubleEndedIterator<Item = &Token> {
        self.children.iter().filter_map(|c| match c {
            Child::Token(t) if !t.is_trivia() && t.kind != TokenKind::Eof => Some(t),
            _ => None,
        })
    }

    /// The `///` lines the parser placed before this member's first token other than its
    /// attributes' (surface.md §15), in order: its doc comment's tokens, written before its
    /// attributes, between them or after them.
    pub fn doc_tokens(&self) -> impl Iterator<Item = &Token> {
        (self.children.iter())
            .map_while(|c| match c {
                Child::Token(t) if t.is_trivia() => Some(Some(t)),
                Child::Node(n) if n.kind == SyntaxKind::ItemAttr => Some(None),
                _ => None,
            })
            .flatten()
            .filter(|t| t.kind == TokenKind::Doc(DocKind::Outer))
    }

    /// The attributes this member is written with (`SyntaxKind::ItemAttr` children), each with
    /// its kind as `src` names it; one the parser took for no kind is left out.
    pub fn attrs<'n>(&'n self, src: &'n str) -> impl Iterator<Item = (ItemAttr, &'n Node)> {
        (self.child_nodes_of(SyntaxKind::ItemAttr))
            .filter_map(move |a| Some((ItemAttr::from_name(a.tokens().nth(2)?.text(src))?, a)))
    }

    /// Whether this member is written with attribute `a`.
    pub fn has_attr(&self, src: &str, a: ItemAttr) -> bool {
        self.attrs(src).any(|(k, _)| k == a)
    }

    /// The `//!` lines of a file's tree before its first `use` or item: its module doc's tokens.
    pub fn module_doc_tokens(&self) -> impl Iterator<Item = &Token> {
        (self.children.iter())
            .map_while(|c| match c {
                Child::Token(t) => Some(t),
                Child::Node(_) => None,
            })
            .filter(|t| t.kind == TokenKind::Doc(DocKind::Inner))
    }

    /// The doc comment of the member this node is (surface.md §15): the `///` lines the parser
    /// placed before its first token, as `doc_text` joins them; `None` without one.
    pub fn doc(&self, src: &str) -> Option<String> {
        doc_text(self.doc_tokens().map(|t| t.text(src)))
    }

    /// The module doc of a file's tree: its `//!` lines before its first `use` or item.
    pub fn module_doc(&self, src: &str) -> Option<String> {
        doc_text(self.module_doc_tokens().map(|t| t.text(src)))
    }

    /// The innermost node of a kind that takes a doc comment (`SyntaxKind::documented`) whose
    /// span holds byte `offset`.
    pub fn documented_at(&self, offset: u32) -> Option<&Node> {
        let inner = (self.child_nodes())
            .find(|n| n.lo <= offset && offset < n.hi.max(n.lo + 1))
            .and_then(|n| n.documented_at(offset));
        inner.or_else(|| {
            (self.kind.documented() && self.lo <= offset && offset < self.hi).then_some(self)
        })
    }

    /// Calls `f` on every token in the subtree, trivia included, in source order.
    pub fn each_token<'a>(&'a self, f: &mut impl FnMut(&'a Token)) {
        for c in &self.children {
            match c {
                Child::Node(n) => n.each_token(f),
                Child::Token(t) => f(t),
            }
        }
    }

    /// Calls `f` on every token in the subtree, trivia included, in source order, with the node
    /// holding it.
    pub fn each_token_in<'a>(&'a self, f: &mut impl FnMut(&'a Node, &'a Token)) {
        for c in &self.children {
            match c {
                Child::Node(n) => n.each_token_in(f),
                Child::Token(t) => f(self, t),
            }
        }
    }
}

impl SyntaxKind {
    /// Whether a node of this kind is a member a `///` comment documents (surface.md §15): an
    /// item, an op, a trait or `impl` method, a handler's clause, a struct's or a variant's field
    /// (a `Param` elsewhere has none) or an enum's variant.
    pub fn documented(self) -> bool {
        use SyntaxKind as K;
        matches!(
            self,
            K::Effect
                | K::LimitItem
                | K::RowItem
                | K::Struct
                | K::Enum
                | K::Fn
                | K::BuiltinType
                | K::Extern
                | K::Static
                | K::Handler
                | K::Trait
                | K::Impl
                | K::Const
                | K::Op
                | K::Clause
                | K::TraitMethod
                | K::ImplMethod
                | K::AssocType
                | K::AssocRow
                | K::Variant
                | K::Param
                | K::TupleField
        )
    }
}

/// Doc comment lines (`///…` or `//!…`) as one text: each without its three-character marker
/// and one space after it, joined by newlines, blank lines at either end dropped; `None` when
/// nothing is left.
pub fn doc_text<'a>(lines: impl Iterator<Item = &'a str>) -> Option<String> {
    let bodies: Vec<&str> = lines
        .map(|l| {
            let body = l.get(3..).unwrap_or("");
            body.strip_prefix(' ').unwrap_or(body).trim_end()
        })
        .collect();
    let text = bodies.join("\n");
    let text = text.trim_matches('\n');
    (!text.trim().is_empty()).then(|| text.to_string())
}
