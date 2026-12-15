//! `textDocument/completion` for `.weir` documents: a pure function of the buffer, a position, the
//! document's last analysis that elaborated and its package. Names come from the buffer's own
//! tree, which a buffer with syntax errors still has, and from the trees of the files the analysis
//! loaded, of the other modules of the package and its dependencies, and of the embedded std
//! (`units`). A receiver's type is asked of the check first, at the
//! receiver's place in the text that analysis read; where the check has none it is read off the
//! declarations (`Typer`: what a constructor, function, method or field is declared to give, a
//! literal's type), so a buffer in mid-edit completes by type where no analysis typed it.

use std::borrow::Cow;
use std::sync::LazyLock;

use super::decl::{self, Binder};
use super::modules::Package;
use super::text::Edit;
use super::typing::{self, Decl, Local, Source, Ty, Typer, ViewMethod};
use super::units::{self, Unit, UsePath};
use crate::check::Watch;
use crate::fxhash::FxSet;
use crate::stdlib::{self, Embedded};
use crate::surface::ast::Bodies;
use crate::surface::cst::{Child, Node, SyntaxKind as K};
use crate::surface::lex::{self, Sym, Token, TokenKind};
use crate::surface::parse;
use crate::syntax::{Builtin, FileId, TYPE_KEYWORDS};
use crate::{Analysis, print, query};

/// The words of the surface grammar offered where a name may start (surface.md); each is
/// highlighted by `editors/nvim/syntax/weir.vim` (`tests/lsp.rs` checks it).
pub const KEYWORDS: &[&str] = &[
    "fn", "let", "mut", "if", "else", "match", "loop", "while", "for", "in", "return", "break",
    "continue", "struct", "enum", "effect", "handler", "trait", "impl", "use", "pub", "const",
    "extern", "limit", "within", "type", "with", "where", "requires", "ensures", "self", "Self",
    "true", "false", "move", "dyn", "unsafe", "shield", "wrapping", "comptime", "resume", "cancel",
    "destroy", "discard", "forget", "finally", "cont", "on_abort", "par", "as",
];

/// The document's last analysis whose program elaborated, the user file of it the document
/// is, and what its checks answer to.
pub struct Checked<'a> {
    pub an: &'a Analysis,
    pub file: FileId,
    pub watch: Option<Watch<'a>>,
}

/// The LSP `CompletionItemKind` of each kind of name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Method = 2,
    Function = 3,
    Field = 5,
    Variable = 6,
    Class = 7,
    Interface = 8,
    Module = 9,
    Enum = 13,
    Keyword = 14,
    Reference = 18,
    EnumMember = 20,
    Constant = 21,
    Struct = 22,
    TypeParameter = 25,
}

/// One completion: the name inserted, what it names, its declaration on one line, and the `use`
/// accepting it adds when the buffer does not import it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompletionItem<'a> {
    pub label: &'a str,
    pub kind: Kind,
    pub detail: Cow<'a, str>,
    pub import: Option<Import<'a>>,
}

fn item<'a>(label: &'a str, kind: Kind, detail: impl Into<Cow<'a, str>>) -> CompletionItem<'a> {
    CompletionItem {
        label,
        kind,
        detail: detail.into(),
        import: None,
    }
}

/// The `use` that brings an item of a module the buffer does not import into its scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Import<'a> {
    /// The module, as the `use` writes it.
    pub module: UsePath<'a>,
    /// The byte of the buffer the text goes at.
    pub at: u32,
    pub how: Inserted,
}

/// Where an import's text goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inserted {
    /// Into the list of the buffer's `use` of the module: its first name, or after its last.
    IntoList { first: bool },
    /// A `use` of its own after the buffer's last `use`.
    AfterUses,
    /// A `use` of its own before the buffer's first item.
    BeforeItems,
}

impl Import<'_> {
    /// The text inserted at `at` to import `name`.
    pub fn text(&self, name: &str) -> String {
        match self.how {
            Inserted::IntoList { first: true } => name.to_string(),
            Inserted::IntoList { first: false } => format!(", {name}"),
            Inserted::AfterUses => format!("\nuse {}::{{{name}}};", self.module),
            Inserted::BeforeItems => format!("use {}::{{{name}}};\n\n", self.module),
        }
    }
}

/// The completions at byte `offset` of `source`, a `.weir` buffer, best first, from the buffer,
/// the files its analysis loaded and std (`complete_in` without a package).
pub fn complete<'a>(
    checked: Option<&Checked<'a>>,
    source: &'a str,
    offset: u32,
) -> Vec<CompletionItem<'a>> {
    complete_in(checked, None, false, source, offset).0
}

/// How many items that need a `use` a completion offers at most; past it the answer is marked
/// incomplete, so the editor asks again as the name grows and the list narrows. A hundred is
/// clangd's default (`--limit-results`): far more than an editor shows at once, and a begun
/// name a few letters long is below it in every package and std alike.
pub const IMPORTABLE_LIMIT: usize = 100;

/// The completions at byte `offset` of `source`, a `.weir` buffer of `package` when it is in
/// one, best first: after `e.` the fields and methods of `e`'s type (an effect's ops after its
/// name), none when neither the check nor the declarations give `e` a type; after `p::` the
/// modules under `p` and the `pub` items of module `p`, or the variants and associated functions
/// of type `p`; in a `use` before its first `::` the package's root modules, its dependencies'
/// aliases and `std`; elsewhere the locals in scope, the buffer's items, its imports, the
/// prelude, the built-in functions, the keywords and, once a name is begun, the `pub` items of
/// the modules it does not import, each with the `use` it needs, at most `IMPORTABLE_LIMIT` of
/// them; whether that cut any. After `#[` the attributes that may stand there (`attributes`),
/// `#[builtin]` among them in a file of std (`std`). None inside a comment or a string.
pub(super) fn complete_in<'a>(
    checked: Option<&Checked<'a>>,
    package: Option<&'a Package<'a>>,
    std: bool,
    source: &'a str,
    offset: u32,
) -> (Vec<CompletionItem<'a>>, bool) {
    let (tokens, errors) = lex::lex(FileId::ENTRY, source);
    let cx = match context(source, &tokens, offset) {
        Context::Nothing => return (Vec::new(), false),
        Context::Attr(at) => return (attributes(source, &tokens, at, std), false),
        Context::HintArg => {
            let args = [
                ("always", "hint: inline every call"),
                ("never", "hint: inline no call"),
            ];
            let items = args.into_iter().map(|(l, d)| item(l, Kind::Keyword, d));
            return (items.collect(), false);
        }
        Context::Name => use_context(source, offset).unwrap_or(Context::Name),
        cx => cx,
    };
    let (root, _) = parse::parse_tokens(FileId::ENTRY, source, tokens, errors, Bodies::Parse);
    let program = checked.map(|c| (c.an, c.file));
    let units = units::units(program, root, source, package);
    let root = units[0].root();
    let uses = units::uses(root, source);
    let scope = typing::scope(root, source, offset);
    let typer = Typer::new(program, &units, &uses, &scope);
    let mut cut = false;
    let mut items = match cx {
        Context::Nothing | Context::Attr(_) | Context::HintArg => Vec::new(),
        Context::Member(lo, hi) => members_at(&typer, checked, source, lo, hi),
        Context::Path(segments) => {
            let segments = units::unaliased(&uses, segments);
            let mut out = package.map_or_else(Vec::new, |p| submodules(p, &segments));
            out.extend(path_items(&typer, &segments));
            out
        }
        Context::Package => {
            let mut out = package.map_or_else(Vec::new, |p| submodules(p, &[]));
            out.push(item(stdlib::NAME, Kind::Module, "the standard library"));
            out
        }
        Context::Name => {
            let b = source.as_bytes();
            let end = (offset as usize).min(b.len());
            let start = ident_start(b, end);
            let mut out = names(&typer);
            if start < end && !decl::declares_at(root, source, start as u32) {
                cut = importable(&typer, &source[start..end], &mut out);
            }
            out
        }
    };
    let mut seen = FxSet::default();
    seen.reserve(items.len());
    items.retain(|i| seen.insert(i.label));
    (items, cut)
}

// ---------------------------------------------------------------- context

/// Where a completion is asked.
enum Context<'s> {
    /// In a comment, a string or a number, or after a lone `:`.
    Nothing,
    /// After `e.`: the bytes of `e`.
    Member(u32, u32),
    /// After `a::b::`: its segments.
    Path(Vec<&'s str>),
    /// In a `use` before its first `::`: a package's name.
    Package,
    /// After `#[`: an attribute's name, begun at this byte.
    Attr(u32),
    /// After `#[inline(`: the hint's argument.
    HintArg,
    Name,
}

/// What an attribute is written before, as far as the text says (`attributes`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum AttrSite {
    Item,
    ImplMember,
    TraitMember,
    Clause,
    /// An effect's op, a body, a struct's fields: no attribute stands there.
    None,
}

/// The attributes, each with what it asks, that may be written at byte `at` of `source` (its
/// tokens `tokens`), after `#[` (surface.md §3): before an item `#[test]`, the inline hints and
/// `#[on_abort = f]`, and in std `#[builtin]`; before a method or a clause the inline hints
/// (and in std `#[builtin]` before an inherent one). Where the item keyword after the attribute
/// is written, only those that keyword takes: `#[on_abort = f]` before a `struct`, `#[test]` and
/// the hints before a `fn`.
fn attributes(source: &str, tokens: &[Token], at: u32, std: bool) -> Vec<CompletionItem<'static>> {
    const OWNERS: &[&str] = &[
        "effect", "limit", "struct", "enum", "fn", "extern", "handler", "trait", "impl", "const",
    ];
    let words = |t: &Token| matches!(t.kind, TokenKind::Ident | TokenKind::Kw);
    // The item keyword owning each open `{`, outermost first.
    let mut open: Vec<Option<&str>> = Vec::new();
    let mut owner = None;
    for t in tokens.iter().filter(|t| !t.is_trivia() && t.hi <= at) {
        match t.kind {
            TokenKind::Sym(Sym::LBrace) => open.push(owner.take()),
            TokenKind::Sym(Sym::RBrace) => {
                open.pop();
                owner = None;
            }
            TokenKind::Sym(Sym::Semi) => owner = None,
            _ if words(t) && OWNERS.contains(&t.text(source)) => owner = Some(t.text(source)),
            _ => {}
        }
    }
    let site = match open.last() {
        None => AttrSite::Item,
        Some(Some("impl")) => AttrSite::ImplMember,
        Some(Some("trait")) => AttrSite::TraitMember,
        Some(Some("handler")) => AttrSite::Clause,
        Some(_) => AttrSite::None,
    };
    // The attributes written in the run around this one (a kind is written once), read from
    // `#[name` pairs: those before the opener and those after it.
    let code: Vec<&Token> = tokens.iter().filter(|t| !t.is_trivia()).collect();
    let here = code.partition_point(|t| t.lo < at);
    let mut written: Vec<&str> = Vec::new();
    let mut k = here.saturating_sub(2);
    while k >= 1 && code[k - 1].kind == TokenKind::Sym(Sym::RBracket) {
        let Some(open) = (code[..k].iter()).rposition(|t| t.kind == TokenKind::Sym(Sym::Hash))
        else {
            break;
        };
        written.extend(code.get(open + 2).map(|t| t.text(source)));
        k = open;
    }
    // The first word after the name begun at `at`: past the rest of this attribute and any
    // after it, `pub`, `const fn`'s `const` and a clause's kind.
    let mut after = (code[here..].iter())
        .copied()
        .skip_while(|t| t.lo == at)
        .peekable();
    let next = loop {
        let Some(t) = after.next() else { break None };
        match t.kind {
            TokenKind::Sym(Sym::Hash) => {
                if let Some(n) = after.nth(1) {
                    written.push(n.text(source));
                }
            }
            TokenKind::Sym(Sym::LParen | Sym::RParen | Sym::RBracket | Sym::LBracket) => {}
            // Any other token ends the search; one that is no word is no item's keyword.
            _ => {
                let w = t.text(source);
                let skip = matches!(w, "pub" | "always" | "never")
                    || crate::syntax::Kind::from_name(w).is_some()
                    || (w == "const" && after.peek().is_some_and(|n| n.text(source) == "fn"));
                if !skip {
                    break Some(w);
                }
            }
        }
    };
    // A trait's method with no body, which no hint goes before: its signature ends at `;`.
    let required = site == AttrSite::TraitMember
        && next == Some("fn")
        && (after.find(|t| matches!(t.kind, TokenKind::Sym(Sym::LBrace | Sym::Semi))))
            .is_some_and(|t| t.kind == TokenKind::Sym(Sym::Semi));
    // A word no attribute is for (`type`, `use`, `finally`) takes none; one of no item (the
    // rest of a half-written line) says nothing.
    let known = |w: &str| OWNERS.contains(&w) || matches!(w, "type" | "row" | "use" | "finally");
    let any = next.is_none_or(|w| !known(w));
    const HINTS: [(&str, &str); 3] = [
        (
            "inline",
            "hint: inline its calls where the optimiser finds it worth it",
        ),
        ("inline(always)", "hint: inline every call"),
        ("inline(never)", "hint: inline no call"),
    ];
    let builtin = ("builtin", "a compiler built-in's declaration (std)");
    let mut out: Vec<(&'static str, &'static str)> = Vec::new();
    let hints: &[(&str, &str)] = match written.contains(&"inline") || required {
        true => &[],
        false => &HINTS,
    };
    match site {
        AttrSite::Item => {
            if any || next == Some("fn") {
                out.push(("test", "a test, which `weir test` runs"));
                out.extend(hints);
            }
            if any || next == Some("struct") {
                out.push(("on_abort = ", "a linear struct's abort consumer"));
            }
            if std && (any || matches!(next, Some("fn" | "type" | "effect" | "handler"))) {
                out.push(builtin);
            }
        }
        AttrSite::ImplMember | AttrSite::TraitMember | AttrSite::Clause => {
            if any || next == Some("fn") {
                out.extend(hints);
                if std && site == AttrSite::ImplMember {
                    out.push(builtin);
                }
            }
        }
        AttrSite::None => {}
    }
    // A kind is written once an item.
    out.retain(|(label, _)| {
        let kind = label.split(['(', ' ']).next().unwrap_or(label);
        !written.contains(&kind)
    });
    (out.into_iter())
        .map(|(label, detail)| item(label, Kind::Keyword, detail))
        .collect()
}

/// The context of a name in a `use` on the position's line: its package before any `::`, its
/// module's items inside its braces; `None` on any other line.
fn use_context(source: &str, offset: u32) -> Option<Context<'_>> {
    let before = source.get(..offset as usize)?;
    let line = before[before.rfind('\n').map_or(0, |i| i + 1)..].trim_start();
    let line = line.strip_prefix("pub ").unwrap_or(line).trim_start();
    let path = line.strip_prefix("use ")?;
    Some(match path.split_once('{') {
        Some((module, _)) => {
            let segments = module.split("::").map(str::trim);
            Context::Path(segments.filter(|s| !s.is_empty()).collect())
        }
        None => Context::Package,
    })
}

fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Where the identifier ending at `end` starts.
fn ident_start(b: &[u8], end: usize) -> usize {
    let mut at = end;
    while at > 0 && is_ident(b[at - 1]) {
        at -= 1;
    }
    at
}

/// The context at byte `offset` of `source`, whose tokens are `tokens`.
fn context<'s>(source: &'s str, tokens: &[Token], offset: u32) -> Context<'s> {
    let b = source.as_bytes();
    let end = (offset as usize).min(b.len());
    let quiet = tokens.iter().any(|t| {
        let (lo, hi) = (t.lo as usize, t.hi as usize);
        let text = t.text(source);
        match t.kind {
            TokenKind::Doc(_) => lo < end && end <= hi,
            TokenKind::Trivia if text.starts_with("//") => lo < end && end <= hi,
            TokenKind::Trivia if text.starts_with("/*") => lo < end && end < hi,
            TokenKind::Str | TokenKind::ByteStr | TokenKind::Char(_) | TokenKind::Interp(_) => {
                lo < end && end < hi
            }
            TokenKind::FmtSpec => lo < end && end <= hi,
            _ => false,
        }
    });
    if quiet {
        return Context::Nothing;
    }
    let start = ident_start(b, end);
    if start >= 2 && &b[start - 2..start] == b"#[" {
        return Context::Attr(start as u32);
    }
    if b[..start].ends_with(b"#[inline(") {
        return Context::HintArg;
    }
    if start >= 2 && &b[start - 2..start] == b"::" {
        let mut segments = Vec::new();
        let mut at = start;
        while at >= 2 && &b[at - 2..at] == b"::" {
            let lo = ident_start(b, at - 2);
            if lo == at - 2 {
                return Context::Nothing;
            }
            segments.insert(0, &source[lo..at - 2]);
            at = lo;
        }
        return Context::Path(segments);
    }
    if start >= 1 && b[start - 1] == b'.' {
        if start >= 2 && b[start - 2] == b'.' {
            return Context::Name;
        }
        let mut hi = start - 1;
        while hi > 0 && b[hi - 1].is_ascii_whitespace() {
            hi -= 1;
        }
        let lo = receiver_start(b, tokens, hi);
        let number = b[lo..hi].iter().all(u8::is_ascii_digit);
        return match lo < hi && !number {
            true => Context::Member(lo as u32, hi as u32),
            false => Context::Nothing,
        };
    }
    if start >= 1 && b[start - 1] == b':' && start == end {
        return Context::Nothing;
    }
    Context::Name
}

/// Where the postfix chain ending at `end` starts: names joined by `.` and `::`, each with its
/// calls, indexings and `?`s (`a.b(c)?.d`, `m::f(x)`, `(a + b)`), or a string or byte-string
/// literal first (`b"hi".len()`); `tokens` are `b`'s.
fn receiver_start(b: &[u8], tokens: &[Token], end: usize) -> usize {
    let (mut start, mut at) = (end, end);
    loop {
        let mut link = at;
        while link > 0 && b[link - 1] == b'?' {
            link -= 1;
        }
        while link > 0 && matches!(b[link - 1], b')' | b']') {
            match opener(b, link - 1) {
                Some(open) => link = open,
                None => return start,
            }
        }
        let ending = tokens.partition_point(|t| (t.hi as usize) < link);
        if let Some(t) = tokens.get(ending).filter(|t| t.hi as usize == link)
            && matches!(t.kind, TokenKind::Str | TokenKind::ByteStr)
        {
            return t.lo as usize;
        }
        link = ident_start(b, link);
        if link == at {
            return start;
        }
        start = link;
        if link >= 1 && b[link - 1] == b'.' && !(link >= 2 && b[link - 2] == b'.') {
            at = link - 1;
        } else if link >= 2 && &b[link - 2..link] == b"::" {
            at = link - 2;
        } else {
            return start;
        }
    }
}

/// The bracket that `b[close]` closes.
fn opener(b: &[u8], close: usize) -> Option<usize> {
    let mut depth = 0usize;
    for at in (0..=close).rev() {
        match b[at] {
            b')' | b']' => depth += 1,
            b'(' | b'[' => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------- members

/// The completions after the receiver at bytes `lo..hi` of `source`: an effect's ops after its
/// name, else the members of the receiver's type, the check's first, else the one the
/// declarations give; none when neither gives one.
fn members_at<'a>(
    typer: &Typer<'_, 'a>,
    checked: Option<&Checked<'_>>,
    source: &'a str,
    lo: u32,
    hi: u32,
) -> Vec<CompletionItem<'a>> {
    let recv = &source[lo as usize..hi as usize];
    let bare = recv.bytes().all(is_ident);
    let local = typer.scope.local(recv, lo).filter(|_| bare);
    if bare && local.is_none() {
        let ops = effect_ops(typer.program, typer.units, recv, Kind::Method);
        if !ops.is_empty() {
            return ops;
        }
    }
    let exact = match local.map(|l| l.binder) {
        Some(Binder::Init(lo, hi)) => checked_type(checked, source, lo, hi),
        Some(Binder::Typed(..) | Binder::Recv(..)) => None,
        Some(Binder::Unknown) | None => checked_type(checked, source, lo, hi),
    };
    let ty = exact
        .as_deref()
        .and_then(|s| typer.checked_ty(s))
        .or_else(|| match typing::node_at(typer.root, lo, hi) {
            Some(n) => typer.type_of(n),
            // A receiver a statement that did not parse holds as tokens: a local's name.
            None => typer.local_type(recv, lo),
        });
    ty.map(|ty| members(typer, &ty)).unwrap_or_default()
}

/// A local's declaration on one line: its name and written type, else its statement, cut at
/// 80 characters.
fn local_detail<'a>(l: &Local<'a>, src: &'a str, self_written: Option<&str>) -> Cow<'a, str> {
    let text = |lo: u32, hi: u32| &src[lo as usize..hi as usize];
    match l.binder {
        Binder::Typed(lo, hi) => {
            Cow::Owned(format!("{}: {}", l.name, decl::one_line(text(lo, hi))))
        }
        Binder::Recv(lo, hi) => Cow::Owned(format!(
            "self: {}",
            decl::recv_type(text(lo, hi), self_written)
        )),
        Binder::Init(..) | Binder::Unknown => match decl::one_line(l.written) {
            Cow::Borrowed(s) => Cow::Borrowed(s.char_indices().nth(80).map_or(s, |(i, _)| &s[..i])),
            Cow::Owned(s) => Cow::Owned(s.chars().take(80).collect()),
        },
    }
}

/// The type the check gave the expression at bytes `lo..hi` of the buffer, when the text
/// `checked` read has the same expression at the place the edit since maps it to.
fn checked_type(checked: Option<&Checked<'_>>, source: &str, lo: u32, hi: u32) -> Option<String> {
    let c = checked?;
    let old = c.an.sources().text(c.file)?;
    let edit = Edit::between(old, source);
    let (a, b) = (edit.map_offset(lo, false)?, edit.map_offset(hi, false)?);
    if a >= b || old.get(a as usize..b as usize) != source.get(lo as usize..hi as usize) {
        return None;
    }
    query::editor_type(c.an, c.file, a, Some(b), c.watch).flatten()
}

/// The completion a member's node is: an item, a field, a variant, a method or an op.
fn member<'a>(n: &Node, src: &'a str) -> Option<CompletionItem<'a>> {
    let kind = match n.kind {
        K::Fn | K::Extern | K::Op => Kind::Function,
        K::ImplMethod | K::TraitMethod if n.child_node(K::Recv).is_some() => Kind::Method,
        K::ImplMethod | K::TraitMethod => Kind::Function,
        K::Struct => Kind::Struct,
        K::Enum => Kind::Enum,
        K::Effect | K::Trait => Kind::Interface,
        K::Handler => Kind::Class,
        K::Const => Kind::Constant,
        K::LimitItem => Kind::TypeParameter,
        K::Variant => Kind::EnumMember,
        K::Param => Kind::Field,
        _ => return None,
    };
    Some(item(decl::name(n, src)?, kind, decl::signature(n, src)))
}

/// The methods of `impl` node `n` that `unit`'s readers reach and `keep` keeps: every one of
/// a trait's `impl`, the `pub` ones of another file's inherent one.
fn impl_methods<'u, 'a>(
    unit: &'u Unit<'a>,
    n: &'u Node,
    keep: impl Fn(&Node) -> bool + 'u,
) -> impl Iterator<Item = CompletionItem<'a>> + 'u {
    let of_trait = n.child_node(K::ImplTrait).is_some();
    (n.child_nodes_of(K::ImplMethod))
        .filter(move |m| (of_trait || unit.visible(m)) && keep(m))
        .filter_map(|m| member(m, unit.src()))
}

/// The associated consts of `impl` node `n` that `unit`'s readers reach, as `impl_methods`.
fn impl_consts<'u, 'a>(
    unit: &'u Unit<'a>,
    n: &'u Node,
) -> impl Iterator<Item = CompletionItem<'a>> + 'u {
    let of_trait = n.child_node(K::ImplTrait).is_some();
    (n.child_nodes_of(K::Const))
        .filter(move |c| of_trait || unit.visible(c))
        .filter_map(|c| member(c, unit.src()))
}

fn has_recv(m: &Node) -> bool {
    m.child_node(K::Recv).is_some()
}

/// The methods of trait node `n` that `keep` keeps: its required and its provided ones.
fn trait_methods<'u, 'a>(
    unit: &'u Unit<'a>,
    n: &'u Node,
    keep: impl Fn(&Node) -> bool + 'u,
) -> impl Iterator<Item = CompletionItem<'a>> + 'u {
    (n.child_nodes())
        .filter(move |m| matches!(m.kind, K::TraitMethod | K::ImplMethod) && keep(m))
        .filter_map(|m| member(m, unit.src()))
}

/// The associated consts of trait node `n`.
fn trait_consts<'u, 'a>(
    unit: &'u Unit<'a>,
    n: &'u Node,
) -> impl Iterator<Item = CompletionItem<'a>> + 'u {
    (n.child_nodes_of(K::Const)).filter_map(|c| member(c, unit.src()))
}

/// The fields of struct `n` that `unit`'s readers reach.
fn fields<'u, 'a>(
    unit: &'u Unit<'a>,
    n: &'u Node,
) -> impl Iterator<Item = CompletionItem<'a>> + 'u {
    (n.child_nodes_of(K::Param))
        .filter(|f| unit.visible(f))
        .filter_map(|f| member(f, unit.src()))
}

/// A compiler-wired method of a view or array with no `impl` declaration.
fn view_method(v: ViewMethod) -> CompletionItem<'static> {
    match v {
        ViewMethod::Len => item("len", Kind::Method, "fn len(&self) -> usize"),
        ViewMethod::AsSlice => item("as_slice", Kind::Method, "fn as_slice(&self) -> &[T]"),
        ViewMethod::AsMutSlice => item(
            "as_mut_slice",
            Kind::Method,
            "fn as_mut_slice(&mut self) -> &mut [T]",
        ),
    }
}

/// The fields and methods of a value of type `ty`, from the declarations it resolves to.
fn members<'u, 'a>(typer: &Typer<'u, 'a>, ty: &Ty<'u>) -> Vec<CompletionItem<'a>> {
    let units = typer.units;
    let mut out = Vec::new();
    for s in typer.sources(ty) {
        match s {
            Source::Fields(i, n) => out.extend(fields(&units[i], n)),
            Source::Impl(i, n) => out.extend(impl_methods(&units[i], n, has_recv)),
            Source::Trait(i, n) => out.extend(trait_methods(&units[i], n, has_recv)),
            Source::RoutedFn(i, n) => {
                if let Some(mut m) = member(n, units[i].src()) {
                    m.kind = Kind::Method;
                    out.push(m);
                }
            }
            Source::ViewMethod(v) => out.push(view_method(v)),
        }
    }
    out
}

/// The ops of the effect named `name`, its parents' first, each as a completion of `kind`: a
/// declared or imported effect's, else a prelude one's. `program` is the analysis with the
/// buffer's file in it.
fn effect_ops<'a>(
    program: Option<(&Analysis, FileId)>,
    units: &[Unit<'a>],
    name: &str,
    kind: Kind,
) -> Vec<CompletionItem<'a>> {
    /// The effect `path` names in unit `from`: by a bare name, one any unit declares or
    /// imports; by a longer path, the one its last segment names in the module the rest names
    /// from `from` (`units::module_of`).
    fn effect<'u>(
        program: Option<(&Analysis, FileId)>,
        units: &'u [Unit<'_>],
        from: usize,
        path: &[&str],
    ) -> Option<(usize, &'u Node)> {
        let (last, module) = path.split_last()?;
        let effect_in = |i: usize| {
            let n = units[i].items(last).find(|n| n.kind == K::Effect)?;
            Some((i, n))
        };
        match module {
            [] => (0..units.len()).find_map(effect_in),
            _ => units::module_of(program, units, from, module).and_then(effect_in),
        }
    }
    fn declared<'a>(
        program: Option<(&Analysis, FileId)>,
        units: &[Unit<'a>],
        from: usize,
        path: &[&str],
        depth: u32,
        out: &mut Vec<CompletionItem<'a>>,
    ) -> bool {
        let Some((i, n)) = effect(program, units, from, path) else {
            return matches!(path, [name] if prelude_ops(name, out));
        };
        let u = &units[i];
        // `effect E : P + Q`: its parents, each a path written in its file.
        for q in (n.child_nodes_of(K::QualName)).filter(|_| depth < 8) {
            let idents = q.tokens().filter(|t| t.kind == TokenKind::Ident);
            let parent: Vec<&str> = idents.map(|t| t.text(u.src())).collect();
            declared(program, units, i, &parent, depth + 1, out);
        }
        out.extend(n.child_nodes_of(K::Op).filter_map(|o| member(o, u.src())));
        true
    }
    let mut out = Vec::new();
    declared(program, units, 0, &[name], 0, &mut out);
    for op in &mut out {
        op.kind = kind;
    }
    out
}

// ---------------------------------------------------------------- paths

/// The modules of `p` a `use` path continues with after `segments`: the next segment of each
/// module path under them, and before any segment each dependency's alias; the document's own
/// module is none of them.
fn submodules<'a>(p: &'a Package<'a>, segments: &[&str]) -> Vec<CompletionItem<'a>> {
    let m = p.modules;
    let own = (m.list[..m.own].iter().zip(&p.texts))
        .filter(|(_, text)| text.is_some())
        .map(|(m, _)| m.path.as_slice());
    let unsaved = p.unsaved.iter().map(|(path, _)| path.as_slice());
    let deps = (m.list[m.own..].iter()).filter(|_| !segments.is_empty());
    let deps = deps.map(|m| m.path.as_slice());
    let depth = segments.len();
    let mut seen = FxSet::default();
    let mut out: Vec<CompletionItem<'a>> = (own.chain(unsaved).chain(deps))
        .filter(|path| path.len() > depth && path.iter().zip(segments).all(|(a, b)| a == b))
        .filter(|path| seen.insert(path[depth].as_str()))
        .map(|path| item(&path[depth], Kind::Module, path[..=depth].join("::")))
        .collect();
    if segments.is_empty() {
        out.extend((m.deps.iter()).map(|d| item(d, Kind::Module, format!("dep {d}"))));
    }
    out
}

/// The completions after the path `segments`: std's modules after `std`, a module's `pub`
/// items, else the variants, associated functions and trait methods of the type it names.
fn path_items<'a>(typer: &Typer<'_, 'a>, segments: &[&'a str]) -> Vec<CompletionItem<'a>> {
    let units = typer.units;
    if segments == [stdlib::NAME] {
        return (Embedded::modules())
            .map(|(m, _)| item(m, Kind::Module, format!("{}::{m}", stdlib::NAME)))
            .collect();
    }
    if let Some(u) = units::module_unit(typer.program, units, segments) {
        return (u.root().child_nodes())
            .filter(|n| n.kind != K::Impl && u.visible(n))
            .filter_map(|n| member(n, u.src()))
            .collect();
    }
    let Some(ty) = typer.path_type(segments) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    match &ty {
        Ty::Named {
            decl: Decl::Item(i, n),
            ..
        } => {
            let u = &units[*i];
            let listed = |m: &&Node| match n.kind {
                K::Enum => m.kind == K::Variant,
                K::Trait => matches!(m.kind, K::TraitMethod | K::ImplMethod),
                _ => false,
            };
            out.extend(
                n.child_nodes()
                    .filter(listed)
                    .filter_map(|m| member(m, u.src())),
            );
        }
        Ty::Named {
            decl: Decl::Builtin,
            name,
            ..
        } => {
            let variants = (PRELUDE.enums.iter()).find(|(e, _)| e == name);
            out.extend(variants.iter().flat_map(|(_, vs)| vs.iter().cloned()));
        }
        _ => {}
    }
    for s in typer.type_sources(&ty) {
        match s {
            Source::Impl(i, n) => {
                out.extend(impl_methods(&units[i], n, |m| !has_recv(m)));
                out.extend(impl_consts(&units[i], n));
            }
            Source::Trait(i, n) => {
                out.extend(trait_methods(&units[i], n, |m| !has_recv(m)));
                out.extend(trait_consts(&units[i], n));
            }
            Source::Fields(..) | Source::RoutedFn(..) | Source::ViewMethod(..) => {}
        }
    }
    out
}

/// The enum of the prelude whose variant is named `variant` (`Option` of `Some`).
pub(super) fn prelude_enum(variant: &str) -> Option<&'static str> {
    (PRELUDE.enums.iter())
        .find(|(_, vs)| vs.iter().any(|v| v.label == variant))
        .map(|(e, _)| *e)
}

/// `name` when it names a built-in or prelude type, as the prelude's table holds it.
pub(super) fn static_type_name(name: &str) -> Option<&'static str> {
    (PRELUDE.names.iter())
        .find(|i| i.label == name && matches!(i.kind, Kind::Struct | Kind::Enum))
        .map(|i| i.label)
}

// ---------------------------------------------------------------- names

/// The names in reach where an expression, a type or an item may start.
fn names<'a>(typer: &Typer<'_, 'a>) -> Vec<CompletionItem<'a>> {
    let (units, scope) = (typer.units, typer.scope);
    let buffer = &units[0];
    let mut out: Vec<CompletionItem<'a>> = (scope.locals.iter().rev())
        .map(|l| {
            item(
                l.name,
                Kind::Variable,
                local_detail(l, buffer.src(), scope.self_written),
            )
        })
        .collect();
    out.extend(
        (scope.tparams.iter().rev()).map(|t| item(t, Kind::TypeParameter, "type parameter")),
    );
    // An effect's ops are called by their own names too.
    let with_ops = |u: &Unit<'a>, n: &Node, out: &mut Vec<CompletionItem<'a>>| {
        out.extend(member(n, u.src()));
        out.extend(n.child_nodes_of(K::Op).filter_map(|o| member(o, u.src())));
    };
    for n in buffer.root().child_nodes().filter(|n| n.kind != K::Impl) {
        with_ops(buffer, n, &mut out);
    }
    for u in typer.uses {
        let from = units::module_unit(typer.program, units, &u.module);
        for &(name, bound) in &u.names {
            let before = out.len();
            if let Some(unit) = from {
                for n in unit.items(name) {
                    with_ops(unit, n, &mut out);
                }
            }
            // An item imported by an alias is named by the alias; its ops keep their names.
            for found in out[before..].iter_mut().filter(|c| c.label == name) {
                found.label = bound;
            }
            if out.len() == before {
                let path = u.module.join("::");
                let written = match name == bound {
                    true => name.to_string(),
                    false => format!("{name} as {bound}"),
                };
                out.push(item(
                    bound,
                    Kind::Reference,
                    format!("use {path}::{{{written}}}"),
                ));
            }
        }
    }
    out.extend(PRELUDE.names.iter().cloned());
    out.extend(KEYWORDS.iter().map(|k| item(k, Kind::Keyword, "keyword")));
    out
}

/// Adds the `pub` items named from `prefix` on (in any case) of each module the buffer may
/// import and does not, each with the `use` it needs: merged into the buffer's `use` of that
/// module when it lists names, else a `use` of its own. A name `out` holds already, or one an
/// earlier module gave, is left out; past `IMPORTABLE_LIMIT` items it stops, answering `true`.
fn importable<'a>(typer: &Typer<'_, 'a>, prefix: &str, out: &mut Vec<CompletionItem<'a>>) -> bool {
    let mut taken: FxSet<&str> = out.iter().map(|i| i.label).collect();
    let mut offered = 0;
    let begun = |name: &str| {
        (name.as_bytes().get(..prefix.len()))
            .is_some_and(|b| b.eq_ignore_ascii_case(prefix.as_bytes()))
    };
    for u in typer.units {
        let Some(module) = u.path else {
            continue;
        };
        let imported = |name: &str| {
            (typer.uses.iter())
                .any(|s| s.is(module) && s.names.iter().any(|(item, _)| *item == name))
        };
        let mut at = None;
        for n in u.root().child_nodes() {
            let named = decl::name(n, u.src()).filter(|name| begun(name) && !imported(name));
            if named.is_none_or(|name| taken.contains(name)) || !u.visible(n) {
                continue;
            }
            let Some(mut found) = member(n, u.src()) else {
                continue;
            };
            if offered == IMPORTABLE_LIMIT {
                return true;
            }
            offered += 1;
            taken.insert(found.label);
            let (at, how) = *at.get_or_insert_with(|| import_at(typer, module));
            found.import = Some(Import { module, at, how });
            out.push(found);
        }
    }
    false
}

/// Where the `use` of an item of `module` goes in the buffer: into its `use` of that module that
/// lists names, else after its last `use`, else before its first item.
fn import_at(typer: &Typer<'_, '_>, module: UsePath<'_>) -> (u32, Inserted) {
    if let Some(list) = (typer.uses.iter())
        .find(|u| u.lists(module))
        .and_then(|u| u.node.child_node(K::UseList))
    {
        // Its last name or alias, if any, before its `}` and any trailing comma.
        let mut last = (list.children.iter().rev()).filter(|c| match c {
            Child::Token(t) => {
                !t.is_trivia() && !matches!(t.kind, TokenKind::Sym(Sym::Comma | Sym::RBrace))
            }
            Child::Node(_) => true,
        });
        match last.next() {
            Some(Child::Token(t)) if t.kind == TokenKind::Sym(Sym::LBrace) => {
                return (t.hi, Inserted::IntoList { first: true });
            }
            Some(Child::Token(t)) => return (t.hi, Inserted::IntoList { first: false }),
            Some(Child::Node(n)) => return (n.hi, Inserted::IntoList { first: false }),
            None => {}
        }
    }
    if let Some(last) = typer.uses.last() {
        // After the line it ends, a comment there included.
        let rest = &typer.units[0].src()[last.node.hi as usize..];
        let end = last.node.hi as usize + rest.find('\n').unwrap_or(rest.len());
        return (end as u32, Inserted::AfterUses);
    }
    let first = typer.root.child_nodes().find(|n| n.kind != K::Use);
    let at = first.and_then(|n| n.children.first()).map(|c| match c {
        Child::Token(t) => t.lo,
        Child::Node(n) => n.lo,
    });
    (
        at.unwrap_or(typer.units[0].src().len() as u32),
        Inserted::BeforeItems,
    )
}

/// What every surface file names without a `use`.
struct Prelude {
    /// The built-in types, then the prelude's effects, their ops, its types, variants and
    /// handlers, then the built-in functions.
    names: Vec<CompletionItem<'static>>,
    /// Each prelude effect's ops.
    effects: Vec<(&'static str, Vec<CompletionItem<'static>>)>,
    /// Each prelude enum's variants.
    enums: Vec<(&'static str, Vec<CompletionItem<'static>>)>,
}

/// The prelude's names, read once.
static PRELUDE: LazyLock<Prelude> = LazyLock::new(Prelude::read);

impl Prelude {
    /// Off the prelude's parsed Core W (`prelude::PRELUDE`): an op's detail is its Core W
    /// declaration.
    fn read() -> Prelude {
        // Read once per process, so its text lives as long as the process.
        fn keep(s: String) -> &'static str {
            s.leak()
        }
        let an = Analysis::new("prelude.w", "");
        let mut p = Prelude {
            names: (TYPE_KEYWORDS.iter())
                .filter(|t| **t != "dyn")
                .map(|t| item(t, Kind::Struct, "built-in type"))
                .collect(),
            effects: Vec::new(),
            enums: Vec::new(),
        };
        if let Ok(prog) = an.program() {
            for e in &prog.effects {
                let decl = keep(print::effect_decl(e, None));
                let mut lines = decl.lines();
                let head = lines.next().unwrap_or_default();
                let head = head.split(" {").next().unwrap_or(head);
                let name = keep(e.name.clone());
                p.names.push(item(name, Kind::Interface, head));
                let ops: Vec<CompletionItem<'static>> = lines
                    .filter_map(|l| {
                        let l = l.split(" // ").next()?.trim().trim_end_matches(';');
                        let name = l.split_once("op ")?.1;
                        let name = name.split(['(', '<']).next()?;
                        Some(item(name, Kind::Function, l))
                    })
                    .collect();
                p.names.extend(ops.iter().cloned());
                p.effects.push((name, ops));
            }
            for s in &prog.structs {
                p.names
                    .push(item(keep(s.name.clone()), Kind::Struct, "prelude struct"));
            }
            for e in &prog.enums {
                let name = keep(e.name.clone());
                p.names.push(item(name, Kind::Enum, "prelude enum"));
                let variants: Vec<CompletionItem<'static>> = (e.variants.iter())
                    .map(|v| {
                        let detail = keep(format!("{}::{}", e.name, v.name));
                        item(&detail[e.name.len() + 2..], Kind::EnumMember, detail)
                    })
                    .collect();
                p.names.extend(variants.iter().cloned());
                p.enums.push((name, variants));
            }
            for h in &prog.handlers {
                p.names
                    .push(item(keep(h.name.clone()), Kind::Class, "prelude handler"));
            }
        }
        // The built-ins `std::prelude` declares; another needs its home's `use`, which brings
        // its declaration into scope as any item.
        p.names.extend(
            (Builtin::all())
                .filter(|b| crate::stdlib::builtin_home(b.name()) == Some(crate::stdlib::PRELUDE))
                .map(|b| item(b.name(), Kind::Function, "built-in function")),
        );
        p
    }
}

/// Adds the ops of the prelude effect named `name` to `out`; whether there is one.
fn prelude_ops<'a>(name: &str, out: &mut Vec<CompletionItem<'a>>) -> bool {
    let found = PRELUDE.effects.iter().find(|(e, _)| *e == name);
    out.extend(found.iter().flat_map(|(_, ops)| ops.iter().cloned()));
    found.is_some()
}
