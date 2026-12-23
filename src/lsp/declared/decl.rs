//! What an editor reads of a surface file's declarations off its lossless tree (`cst`), which a
//! file with syntax errors still has: a declaration's text without its body, and the type a
//! binder is written with. Hover and completion share it; neither runs the check for it.

use std::borrow::Cow;

use crate::surface::read::cst::{Child, Node, SyntaxKind as K};
use crate::surface::read::lex::{self, Sym, Token, TokenKind};
use crate::surface::read::{format, parse};
use crate::syntax::FileId;

fn is_comment(t: &Token, src: &str) -> bool {
    matches!(t.kind, TokenKind::Doc(_))
        || (t.kind == TokenKind::Trivia && matches!(t.text(src).get(..2), Some("//" | "/*")))
}

/// The name a declaration's node declares: its first identifier token.
pub(in crate::lsp) fn name<'s>(n: &Node, src: &'s str) -> Option<&'s str> {
    (n.tokens().find(|t| t.kind == TokenKind::Ident)).map(|t| t.text(src))
}

/// Whether the member `n` is written `pub`.
pub(super) fn is_pub(n: &Node, src: &str) -> bool {
    n.tokens().next().is_some_and(|t| t.text(src) == "pub")
}

/// The text of node `n` in `src`, as written.
pub(super) fn written<'s>(n: &Node, src: &'s str) -> &'s str {
    &src[n.lo as usize..n.hi as usize]
}

/// Where a declaration's text is cut: before a function's body or a type's members.
fn cut(n: &Node) -> Option<u32> {
    match n.kind {
        K::Fn | K::ImplMethod | K::TraitMethod | K::Extern | K::Clause | K::ExprWith => (n
            .child_nodes())
        .filter(|b| matches!(b.kind, K::Block | K::Skipped))
        .last()
        .map(|b| b.lo),
        // A tuple struct (`struct N(A);`) is shown whole, but for its drop glue.
        K::Struct | K::Enum | K::Effect | K::Trait | K::Handler | K::Impl => (n.tokens())
            .find(|t| t.kind == TokenKind::Sym(Sym::LBrace))
            .map(|t| t.lo)
            .or_else(|| n.child_node(K::DropGlue).map(|g| g.lo)),
        _ => None,
    }
}

/// The text of declaration `n` up to its `cut`, from its first token: without comments, blank
/// lines or a closing `;` or `,`, its later lines dedented by its first line's indentation.
pub(super) fn decl_text(n: &Node, src: &str) -> String {
    let hi = cut(n).unwrap_or(n.hi);
    let mut text = String::new();
    let mut lo = None;
    n.each_token(&mut |t| {
        if t.hi > hi || (lo.is_none() && t.is_trivia()) {
            return;
        }
        lo.get_or_insert(t.lo);
        if !is_comment(t, src) {
            text.push_str(t.text(src));
        }
    });
    let lo = lo.unwrap_or(n.lo) as usize;
    let indent = lo - src[..lo].rfind('\n').map_or(0, |i| i + 1);
    let mut out = String::new();
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let line = line.trim_end();
        let lead = line.len() - line.trim_start().len();
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(&line[lead.min(indent)..]);
    }
    let kept = out.trim_end_matches([';', ',']).trim_end().len();
    out.truncate(kept);
    out
}

/// `text`, which starts and ends with a token, on one line: each run of whitespace one space,
/// none inside a parenthesis; `text` itself when it already is.
pub(in crate::lsp) fn one_line(text: &str) -> Cow<'_, str> {
    let single = text.chars().all(|c| c == ' ' || !c.is_whitespace())
        && !["  ", "( ", " )"].iter().any(|p| text.contains(p));
    if single {
        return Cow::Borrowed(text);
    }
    let joined = text.split_whitespace().collect::<Vec<_>>().join(" ");
    Cow::Owned(
        joined
            .replace("( ", "(")
            .replace(", )", ")")
            .replace(" )", ")"),
    )
}

/// `n`'s declaration on one line: a completion item's detail. Its text as written when that is
/// one line without comments.
pub(in crate::lsp) fn signature<'s>(n: &Node, src: &'s str) -> Cow<'s, str> {
    // Its first token, after the doc comment the node holds.
    let mut first = None;
    n.each_token(&mut |t| {
        if first.is_none() && !t.is_trivia() {
            first = Some(t.lo);
        }
    });
    let lo = first.unwrap_or(n.lo) as usize;
    let text = src[lo..cut(n).unwrap_or(n.hi) as usize].trim_end();
    let text = text.trim_end_matches([';', ',']).trim_end();
    if !text.contains("//") && !text.contains("/*") {
        let flat = one_line(text);
        if let Cow::Borrowed(_) = flat {
            return flat;
        }
    }
    Cow::Owned(one_line(&decl_text(n, src)).into_owned())
}

/// `src` as `weir fmt` writes it, and where the identifier at byte `offset` of `src` is in it;
/// `None` when `src` does not parse. The formatter keeps every token, so the identifier is the
/// one of its rank.
fn formatted(src: &str, offset: u32) -> Option<(String, u32)> {
    let out = format::format(src).ok()?;
    let idents = |s: &str| {
        let tokens = lex::lex(FileId::ENTRY, s).0;
        (tokens.into_iter()).filter(|t| t.kind == TokenKind::Ident)
    };
    let (rank, was) = idents(src).enumerate().find(|(_, t)| t.lo == offset)?;
    let now = idents(&out).nth(rank)?;
    (now.text(&out) == was.text(src)).then_some(())?;
    Some((out, now.lo))
}

/// What hover shows for the member whose declaring identifier is at byte `offset` of surface
/// file `src`: a function's, method's or op's signature as `weir fmt` lays it out (as written
/// when the file does not parse), a field's declaration; `None` for any other member.
pub(in crate::lsp) fn shown_decl(src: &str, offset: u32) -> Option<String> {
    let fmt = formatted(src, offset);
    let (src, offset) = match &fmt {
        Some((text, at)) => (text.as_str(), *at),
        None => (src, offset),
    };
    let (root, _) = parse::parse(FileId::ENTRY, src);
    let n = root.documented_at(offset)?;
    let shown = matches!(
        n.kind,
        K::Fn | K::ImplMethod | K::TraitMethod | K::Extern | K::Op | K::Param
    );
    shown.then(|| decl_text(n, src))
}

/// The nodes of `root` holding byte `offset`, outermost first. A node's children lie in source
/// order without overlapping (the tree is lossless), so the one holding `offset` is the last
/// child starting at or before it.
fn path_to(root: &Node, offset: u32) -> Vec<&Node> {
    let mut path = vec![root];
    while let Some(n) = path.last().and_then(|n| {
        let lo = |c: &Child| match c {
            Child::Node(n) => n.lo,
            Child::Token(t) => t.lo,
        };
        let at = n.children.partition_point(|c| lo(c) <= offset);
        match n.children[..at].last() {
            Some(Child::Node(c)) if offset < c.hi => Some(c),
            _ => None,
        }
    }) {
        path.push(n);
    }
    path
}

/// How a binder's declaration types it, by the bytes of the text that says so.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::lsp) enum Binder {
    /// The type it is written with (`x: Int`).
    Typed(u32, u32),
    /// A method's receiver (`&mut self`): its type is the one its `impl` is for.
    Recv(u32, u32),
    /// A `let` without a type: its initializer, whose type is the binder's.
    Init(u32, u32),
    /// A pattern's, a `for`'s or an untyped closure parameter's: only the check knows.
    Unknown,
}

/// A parameter's binder: its written type.
pub(super) fn param_binder(param: &Node) -> Binder {
    match param.child_node(K::Ty) {
        Some(ty) => Binder::Typed(ty.lo, ty.hi),
        None => Binder::Unknown,
    }
}

/// The type of receiver `recv`, written as it is, with `self` read as `self_ty`, the type its
/// `impl` is for (`&mut P` of `&mut self`), on one line.
pub(in crate::lsp) fn recv_type(recv: &str, self_ty: Option<&str>) -> String {
    let written = one_line(recv);
    let ty = one_line(self_ty.unwrap_or("Self"));
    match written.strip_suffix("self") {
        Some(borrow) => format!("{borrow}{ty}"),
        None => written.into_owned(),
    }
}

/// The identifier a `let` binds when it binds one name, and how it is typed.
pub(in crate::lsp) fn let_binder(stmt: &Node) -> Option<(&Token, Binder)> {
    let name = stmt.tokens().find(|t| t.kind == TokenKind::Ident)?;
    let binder = match (stmt.child_node(K::Ty), stmt.child_nodes().last()) {
        (Some(ty), _) => Binder::Typed(ty.lo, ty.hi),
        (None, Some(init)) => Binder::Init(init.lo, init.hi),
        (None, None) => Binder::Unknown,
    };
    Some((name, binder))
}

/// The type an `impl`'s methods take `self` as: the type it is for, as written.
pub(in crate::lsp) fn impl_type<'s>(n: &Node, src: &'s str) -> Option<&'s str> {
    n.child_node(K::Ty).map(|ty| written(ty, src))
}

/// The type of `self` at byte `offset`: what the receiver of the method around it says.
pub(in crate::lsp) fn self_type(root: &Node, src: &str, offset: u32) -> Option<String> {
    let path = path_to(root, offset);
    let recv = path.iter().rev().find_map(|n| match n.kind {
        K::Recv => Some(*n),
        _ => n.child_node(K::Recv),
    })?;
    let of = path.iter().rev().find(|p| p.kind == K::Impl);
    Some(recv_type(
        written(recv, src),
        of.and_then(|i| impl_type(i, src)),
    ))
}

/// A capability is not a value: show its installation, not the result of its first operation.
pub(in crate::lsp) fn installation(root: &Node, src: &str, offset: u32) -> Option<String> {
    let path = path_to(root, offset);
    let n = path.last()?;
    (matches!(n.kind, K::StmtWith | K::ExprWith)
        && n.tokens()
            .find(|t| t.kind == TokenKind::Ident)
            .is_some_and(|t| t.lo == offset)
        && n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Assign)))
    .then(|| decl_text(n, src))
}

/// How the binder whose identifier is at byte `offset` of `root` is typed.
pub(in crate::lsp) fn binder_at(root: &Node, offset: u32) -> Binder {
    let path = path_to(root, offset);
    let Some(n) = path.last() else {
        return Binder::Unknown;
    };
    // A view or lockstep binding has a generated initializer at the identifier itself.
    let at_name = || {
        n.tokens()
            .find(|t| t.lo == offset && t.kind == TokenKind::Ident)
            .map_or(Binder::Unknown, |t| Binder::Init(t.lo, t.hi))
    };
    match n.kind {
        K::Param => param_binder(n),
        K::PatternAlt if n.child_node(K::PatRest).is_some() => at_name(),
        K::ExprFor if n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Comma)) => at_name(),
        K::StmtLet => match let_binder(n) {
            Some((name, binder)) if name.lo == offset => binder,
            _ => Binder::Unknown,
        },
        _ => Binder::Unknown,
    }
}

/// Whether the identifier starting at byte `offset` of `root`, the tree of `src`, is the name a
/// declaration or a `let` declares (`fn f`, `let x`, a field's or a parameter's name), where no
/// item is named.
pub(in crate::lsp) fn declares_at(root: &Node, src: &str, offset: u32) -> bool {
    let first = |n: &Node| {
        n.tokens()
            .find(|t| t.kind == TokenKind::Ident)
            .map(|t| t.lo)
    };
    let named = (path_to(root, offset).last()).is_some_and(|n| {
        (n.kind.documented() || matches!(n.kind, K::StmtLet | K::TParam))
            && first(n) == Some(offset)
    });
    // A declaration that did not parse keeps its keyword before the name.
    let before = src[..offset as usize].trim_end();
    let keyword = before
        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next();
    named
        || keyword.is_some_and(|k| {
            matches!(
                k,
                "fn" | "let" | "struct" | "enum" | "trait" | "effect" | "handler" | "const"
            )
        })
}

/// Whether the identifier at byte `offset` of `root` is a shorthand field of a struct literal
/// or pattern (`P { a }`): one identifier that names both the field and a value or binder.
pub(in crate::lsp) fn shorthand_field(root: &Node, offset: u32) -> bool {
    (path_to(root, offset).last()).is_some_and(|n| {
        matches!(n.kind, K::FieldInit | K::PatField) && n.child_nodes().next().is_none()
    })
}

/// Where a field is being named: the braces of a literal or a pattern (`P { a, | }`), of what
/// the head names.
pub(in crate::lsp) struct Braces<'s> {
    /// The head's segments, `Self` among them.
    pub head: Vec<&'s str>,
    /// The fields the braces name already, the one being written aside.
    pub named: Vec<&'s str>,
}

/// The braces of a struct literal, a `new` or a braced pattern in which the name starting at byte
/// `at` of `root`, the tree of `src`, is a field's: right after their `{` or a `,` of theirs.
pub(in crate::lsp) fn braces_at<'s>(root: &Node, src: &'s str, at: u32) -> Option<Braces<'s>> {
    let path = path_to(root, at);
    let (last, above) = path.split_last()?;
    let braced = match last.kind {
        K::FieldInit | K::PatField => above.last()?,
        _ => last,
    };
    if !matches!(braced.kind, K::ExprStructLit | K::ExprNew | K::PatternAlt) {
        return None;
    }
    let open = (braced.tokens()).find(|t| t.kind == TokenKind::Sym(Sym::LBrace))?;
    let before = (braced.children.iter())
        .take_while(|c| match c {
            Child::Token(t) => t.hi <= at,
            Child::Node(n) => n.hi <= at,
        })
        .filter_map(|c| match c {
            Child::Token(t) if t.is_trivia() => None,
            c => Some(c),
        })
        .last()?;
    let starts = matches!(before, Child::Token(t)
        if matches!(t.kind, TokenKind::Sym(Sym::LBrace | Sym::Comma)));
    if at < open.hi || !starts {
        return None;
    }
    let idents = (braced.tokens())
        .take_while(|t| t.lo < open.lo)
        .filter(|t| t.kind == TokenKind::Ident || t.text(src) == "Self");
    let fields = braced
        .child_nodes()
        .filter(|n| matches!(n.kind, K::FieldInit | K::PatField) && n.lo != at);
    Some(Braces {
        head: idents.map(|t| t.text(src)).collect(),
        named: fields.filter_map(|n| name(n, src)).collect(),
    })
}

/// Whether `n` ends with its closing `}`: a position at its end is outside it.
pub(super) fn closed(n: &Node) -> bool {
    let last = (n.children.iter().rev()).find(|c| match c {
        Child::Token(t) => !t.is_trivia(),
        Child::Node(_) => true,
    });
    matches!(last, Some(Child::Token(t)) if t.kind == TokenKind::Sym(Sym::RBrace))
}

#[cfg(test)]
mod tests {
    /// A line break with no indentation after it is whitespace to join too.
    #[test]
    fn one_line_joins_every_whitespace_run() {
        assert_eq!(
            super::one_line("fn f(a: Int)\n-> Int"),
            "fn f(a: Int) -> Int"
        );
        assert_eq!(super::one_line("fn f( a: Int )"), "fn f(a: Int)");
        assert_eq!(super::one_line("(a,\nb)"), "(a, b)");
    }
}
