//! `weir fmt`: the one canonical layout of a surface file (surface.md §14), computed from its
//! lossless tree. Comments are kept in order at the token they precede (or, on the same line,
//! after the token they follow); only whitespace, the trailing commas of lists, and the order of
//! a member's attributes and its doc comment among them change.

use std::fmt;

use super::ast::ItemAttr;
use super::cst::{Child, Node, SyntaxKind as K};
use super::lex::{SYM_TEXTS, Sym, Token, TokenKind};
use super::parse;
use crate::surface::SurfaceError;
use crate::syntax::{FileId, Render, SourceMap};

/// The target line width; a line exceeds it only where no list can break.
const WIDTH: usize = 100;
const INDENT: usize = 4;

/// Why a file was not formatted: its `S-Parse` errors (a recovered tree is not formatted).
#[derive(Clone, Debug)]
pub struct FmtError {
    pub errors: Vec<SurfaceError>,
}

impl Render for FmtError {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.errors.render(sm, f)
    }
}

/// The canonical text of the surface file `src`; parsing reports only `S-Parse` errors.
pub fn format(src: &str) -> Result<String, FmtError> {
    format_width(src, WIDTH)
}

/// `src` laid out for lines of `width` columns: [`format`] at [`WIDTH`]; any other width only
/// tests that the layout keeps the meaning wherever a form breaks.
pub fn format_width(src: &str, width: usize) -> Result<String, FmtError> {
    let (root, errors) = parse::parse(FileId::ENTRY, src);
    if !errors.is_empty() {
        return Err(FmtError { errors });
    }
    let mut f = Fmt::new(&root, src);
    let doc = f.file(&root);
    debug_assert!(f.all_emitted(), "every token emitted");
    Ok(render(&doc, width))
}

/// Lines of context around each change in a [`diff`].
const CONTEXT: usize = 3;

/// `old` against `new` as a unified diff (`--- old_name`, `+++ new_name`, then `@@ -l,n +l,n @@`
/// hunks with [`CONTEXT`] lines of context), or `None` when they are equal. The edit script is a
/// shortest one over lines (Myers).
pub fn diff(old_name: &str, new_name: &str, old: &str, new: &str) -> Option<String> {
    use std::fmt::Write as _;
    if old == new {
        return None;
    }
    let a: Vec<&str> = old.split_inclusive('\n').collect();
    let b: Vec<&str> = new.split_inclusive('\n').collect();
    let ops = edit_script(&a, &b);
    let mut out = format!("--- {old_name}\n+++ {new_name}\n");
    // Each op's position: the line of `a` and of `b` it is at.
    let mut at = Vec::with_capacity(ops.len() + 1);
    let (mut i, mut j) = (0, 0);
    for op in &ops {
        at.push((i, j));
        match op {
            Edit::Keep => (i, j) = (i + 1, j + 1),
            Edit::Delete => i += 1,
            Edit::Insert => j += 1,
        }
    }
    at.push((i, j));
    let changes: Vec<usize> = (0..ops.len()).filter(|&k| ops[k] != Edit::Keep).collect();
    let mut c = 0;
    while c < changes.len() {
        // A hunk takes every following change separated from the last by at most two contexts.
        let mut last = c;
        while last + 1 < changes.len() && changes[last + 1] - changes[last] <= 2 * CONTEXT + 1 {
            last += 1;
        }
        let start = changes[c].saturating_sub(CONTEXT);
        let end = (changes[last] + CONTEXT + 1).min(ops.len());
        let ((i0, j0), (i1, j1)) = (at[start], at[end]);
        // An empty side names the line before it, as `diff -u` does.
        let first = |at: usize, n: usize| if n == 0 { at } else { at + 1 };
        let _ = writeln!(
            out,
            "@@ -{},{} +{},{} @@",
            first(i0, i1 - i0),
            i1 - i0,
            first(j0, j1 - j0),
            j1 - j0
        );
        for k in start..end {
            let (i, j) = at[k];
            let (mark, line) = match ops[k] {
                Edit::Keep => (' ', a[i]),
                Edit::Delete => ('-', a[i]),
                Edit::Insert => ('+', b[j]),
            };
            out.push(mark);
            out.push_str(line);
            if !line.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
        c = last + 1;
    }
    Some(out)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Edit {
    Keep,
    Delete,
    Insert,
}

/// A shortest edit script turning `a` into `b` (Myers, "An O(ND) Difference Algorithm"): each
/// round `d` extends every diagonal `k = x - y` reachable with `d` edits as far as equal lines
/// go, keeping the furthest `x` per diagonal; the rounds' frontiers are kept to walk back.
fn edit_script(a: &[&str], b: &[&str]) -> Vec<Edit> {
    let (n, m) = (a.len() as isize, b.len() as isize);
    let max = n + m;
    // `v[off + k]` is the furthest `x` on diagonal `k`; `k` ranges over `-max-1..=max+1`.
    let off = max + 1;
    let mut v = vec![0isize; 2 * off as usize + 1];
    // The frontier before round `d`, diagonals `-d-1..=d+1`.
    let mut trace: Vec<Vec<isize>> = Vec::new();
    'rounds: for d in 0..=max {
        trace.push(v[(off - d - 1) as usize..=(off + d + 1) as usize].to_vec());
        for k in (-d..=d).step_by(2) {
            let at = |k: isize| v[(off + k) as usize];
            let mut x = if k == -d || k != d && at(k - 1) < at(k + 1) {
                at(k + 1)
            } else {
                at(k - 1) + 1
            };
            let mut y = x - k;
            while x < n && y < m && a[x as usize] == b[y as usize] {
                (x, y) = (x + 1, y + 1);
            }
            v[(off + k) as usize] = x;
            if x >= n && y >= m {
                break 'rounds;
            }
        }
    }
    let mut ops = Vec::with_capacity((n + m) as usize);
    let (mut x, mut y) = (n, m);
    for (d, front) in trace.iter().enumerate().rev() {
        let d = d as isize;
        // `front[0]` is diagonal `-d-1`.
        let at = |k: isize| front[(k + d + 1) as usize];
        let k = x - y;
        let prev = if k == -d || k != d && at(k - 1) < at(k + 1) {
            k + 1
        } else {
            k - 1
        };
        let px = at(prev);
        let py = px - prev;
        while x > px && y > py {
            ops.push(Edit::Keep);
            (x, y) = (x - 1, y - 1);
        }
        if d > 0 {
            if x == px {
                ops.push(Edit::Insert);
                y -= 1;
            } else {
                ops.push(Edit::Delete);
                x -= 1;
            }
        }
    }
    ops.reverse();
    ops
}

// ---------------------------------------------------------------------------------------------
// Layout documents (Wadler/Prettier style) and their renderer.

#[derive(Debug)]
enum Doc<'a> {
    Text(&'a str),
    /// One space, dropped at a line start.
    Space,
    /// A space in a flat group, else a newline.
    Line,
    /// Nothing in a flat group, else a newline.
    Soft,
    /// A newline, or (`true`) a blank line; breaks every enclosing group.
    Hard(bool),
    /// Text only when the enclosing group is broken (a list's trailing comma).
    IfBreak(&'a str),
    /// A comment ending the line, after one space; it does not count toward the width.
    Trailing(&'a str),
    Indent(Vec<Doc<'a>>),
    /// The flag: the group holds a `Hard`, so it is always broken.
    Group(Vec<Doc<'a>>, bool),
    Cat(Vec<Doc<'a>>),
    List(Box<ListDoc<'a>>),
}

/// A breakable comma list: flat, one item per line with a trailing comma, or (call arguments
/// whose last is a closure, block, `match` or struct literal) flat up to a last item that breaks.
#[derive(Debug)]
struct ListDoc<'a> {
    open: Doc<'a>,
    /// Each item with its separating comma.
    items: Vec<Doc<'a>>,
    trail: Doc<'a>,
    close_lead: Doc<'a>,
    close: Doc<'a>,
    pad: bool,
    overflow: bool,
    hard: bool,
    head_hard: bool,
}

static SOFT: Doc<'static> = Doc::Soft;
static LINE: Doc<'static> = Doc::Line;
static SPACE: Doc<'static> = Doc::Space;

impl Doc<'_> {
    fn hard(&self) -> bool {
        match self {
            Doc::Hard(_) => true,
            Doc::Group(_, h) => *h,
            // A comment ending the line of the closing delimiter is outside the list.
            Doc::List(l) => l.hard || l.close.hard(),
            Doc::Indent(ds) | Doc::Cat(ds) => ds.iter().any(Doc::hard),
            Doc::Text(_)
            | Doc::Space
            | Doc::Line
            | Doc::Soft
            | Doc::IfBreak(_)
            | Doc::Trailing(_) => false,
        }
    }

    fn is_empty(&self) -> bool {
        matches!(self, Doc::Cat(ds) if ds.iter().all(Doc::is_empty))
    }
}

fn group(ds: Vec<Doc<'_>>) -> Doc<'_> {
    let h = ds.iter().any(Doc::hard);
    Doc::Group(ds, h)
}

const NIL: Doc<'static> = Doc::Cat(Vec::new());

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum M {
    Flat,
    Break,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ListMode {
    Flat,
    Break,
    Overflow,
}

type Cmd<'d, 'a> = (usize, M, &'d Doc<'a>);

fn expand<'d, 'a>(l: &'d ListDoc<'a>, ind: usize, lm: ListMode) -> Vec<Cmd<'d, 'a>> {
    let inner = ind + INDENT;
    let mut out = Vec::with_capacity(2 * l.items.len() + 6);
    match lm {
        ListMode::Flat | ListMode::Break => {
            let m = if lm == ListMode::Flat {
                M::Flat
            } else {
                M::Break
            };
            let edge: &Doc<'_> = if l.pad { &LINE } else { &SOFT };
            out.push((ind, m, &l.open));
            out.push((inner, m, edge));
            for (i, it) in l.items.iter().enumerate() {
                if i > 0 {
                    out.push((inner, m, &LINE));
                }
                out.push((inner, m, it));
            }
            out.push((inner, m, &l.trail));
            out.push((inner, m, &l.close_lead));
            out.push((ind, m, edge));
            out.push((ind, m, &l.close));
        }
        ListMode::Overflow => {
            out.push((ind, M::Break, &l.open));
            let n = l.items.len();
            for (i, it) in l.items.iter().enumerate() {
                if i + 1 < n {
                    out.push((ind, M::Flat, it));
                    out.push((ind, M::Flat, &SPACE));
                } else {
                    out.push((ind, M::Break, it));
                }
            }
            // Flat, a comma dropped after the last item still has its comment.
            out.push((ind, M::Flat, &l.trail));
            out.push((ind, M::Break, &l.close));
        }
    }
    out
}

fn width(s: &str) -> usize {
    s.chars().count()
}

/// Whether `next`, then the rest of the document, fits in `w` columns up to its next newline.
fn fits(next: Vec<(M, &Doc<'_>)>, rest: &[Cmd<'_, '_>], w: usize) -> bool {
    let mut w = w as isize;
    let mut cmds = next;
    cmds.reverse();
    let mut rest_i = rest.len();
    loop {
        let (m, d) = match cmds.pop() {
            Some(c) => c,
            None => {
                if rest_i == 0 {
                    return true;
                }
                rest_i -= 1;
                let (_, m, d) = rest[rest_i];
                (m, d)
            }
        };
        match d {
            Doc::Text(s) => w -= width(s) as isize,
            Doc::IfBreak(s) if m == M::Break => w -= width(s) as isize,
            Doc::IfBreak(_) => {}
            Doc::Space => w -= 1,
            Doc::Line if m == M::Break => return true,
            Doc::Line => w -= 1,
            Doc::Soft if m == M::Break => return true,
            Doc::Soft => {}
            Doc::Hard(_) | Doc::Trailing(_) => return true,
            Doc::Indent(ds) | Doc::Cat(ds) => cmds.extend(ds.iter().rev().map(|d| (m, d))),
            Doc::Group(ds, h) => {
                let gm = if *h { M::Break } else { m };
                cmds.extend(ds.iter().rev().map(|d| (gm, d)));
            }
            Doc::List(l) => {
                let lm = if l.hard || m == M::Break {
                    ListMode::Break
                } else {
                    ListMode::Flat
                };
                cmds.extend(expand(l, 0, lm).into_iter().rev().map(|(_, m, d)| (m, d)));
            }
        }
        if w < 0 {
            return false;
        }
    }
}

/// The output text: newlines and spaces are pending until the next text, so no line ends in
/// whitespace and consecutive breaks collapse into the largest.
#[derive(Default)]
struct Out {
    s: String,
    col: usize,
    newlines: u8,
    nl_indent: usize,
    space: bool,
}

impl Out {
    /// The text laid out, ending in a newline unless empty.
    fn finish(mut self) -> String {
        if !self.s.is_empty() {
            self.s.push('\n');
        }
        self.s
    }

    fn text(&mut self, t: &str) {
        if self.newlines > 0 {
            for _ in 0..self.newlines {
                self.s.push('\n');
            }
            for _ in 0..self.nl_indent {
                self.s.push(' ');
            }
            self.col = self.nl_indent;
            self.newlines = 0;
        } else if self.space {
            self.s.push(' ');
            self.col += 1;
        }
        self.space = false;
        self.s.push_str(t);
        self.col += width(t);
    }

    fn space(&mut self) {
        if self.newlines == 0 && !self.s.is_empty() {
            self.space = true;
        }
    }

    fn newline(&mut self, n: u8, indent: usize) {
        if self.s.is_empty() {
            return;
        }
        self.newlines = self.newlines.max(n);
        self.nl_indent = indent;
        self.space = false;
    }

    fn col(&self) -> usize {
        if self.newlines > 0 {
            self.nl_indent
        } else {
            self.col + usize::from(self.space)
        }
    }
}

fn render(doc: &Doc<'_>, width: usize) -> String {
    let mut out = Out::default();
    let mut stack: Vec<Cmd<'_, '_>> = vec![(0, M::Break, doc)];
    while let Some((ind, m, d)) = stack.pop() {
        match d {
            Doc::Text(s) => out.text(s),
            Doc::IfBreak(s) if m == M::Break => out.text(s),
            Doc::IfBreak(_) => {}
            Doc::Space => out.space(),
            Doc::Trailing(c) => {
                out.space();
                out.text(c);
            }
            Doc::Line if m == M::Flat => out.space(),
            Doc::Line | Doc::Soft if m == M::Break => out.newline(1, ind),
            Doc::Line | Doc::Soft => {}
            Doc::Hard(blank) => out.newline(if *blank { 2 } else { 1 }, ind),
            Doc::Indent(ds) => stack.extend(ds.iter().rev().map(|d| (ind + INDENT, m, d))),
            Doc::Cat(ds) => stack.extend(ds.iter().rev().map(|d| (ind, m, d))),
            Doc::Group(ds, h) => {
                let flat = m == M::Flat
                    || !*h
                        && fits(
                            ds.iter().map(|d| (M::Flat, d)).collect(),
                            &stack,
                            width.saturating_sub(out.col()),
                        );
                let gm = if flat { M::Flat } else { M::Break };
                stack.extend(ds.iter().rev().map(|d| (ind, gm, d)));
            }
            Doc::List(l) => {
                let room = width.saturating_sub(out.col());
                let try_mode = |lm| {
                    let cmds = expand(l, ind, lm);
                    fits(cmds.iter().map(|&(_, m, d)| (m, d)).collect(), &stack, room)
                };
                let lm = if m == M::Flat || !l.hard && try_mode(ListMode::Flat) {
                    ListMode::Flat
                } else if l.overflow && !l.head_hard && try_mode(ListMode::Overflow) {
                    ListMode::Overflow
                } else {
                    ListMode::Break
                };
                stack.extend(expand(l, ind, lm).into_iter().rev());
            }
        }
    }
    out.finish()
}

// ---------------------------------------------------------------------------------------------
// Comments: each non-trivia token's leading comments, and the comment ending its line.

#[derive(Debug)]
struct Comment<'a> {
    text: &'a str,
    /// A blank line separates it from what precedes it.
    blank: bool,
}

#[derive(Debug)]
struct Info<'a> {
    lo: u32,
    leading: Vec<Comment<'a>>,
    /// A blank line separates the token from its last leading comment (or the previous token).
    blank: bool,
    /// Block comments directly before the token on its line, kept there.
    inline: Vec<&'a str>,
    trailing: Option<&'a str>,
}

fn is_comment(t: &Token, src: &str) -> bool {
    t.is_trivia() && matches!(t.text(src).get(..2), Some("//" | "/*"))
}

/// Places a comment `newlines` after the previous token: the comment ending that token's line,
/// or a leading comment of the next.
fn place<'a>(out: &mut [Info<'a>], pending: &mut Vec<Comment<'a>>, text: &'a str, newlines: usize) {
    match out.last_mut() {
        Some(prev) if newlines == 0 && prev.trailing.is_none() && pending.is_empty() => {
            prev.trailing = Some(text);
        }
        _ => pending.push(Comment {
            text,
            blank: newlines >= 2,
        }),
    }
}

fn infos<'a>(root: &'a Node, src: &'a str) -> Vec<Info<'a>> {
    let mut out: Vec<Info<'a>> = Vec::new();
    let mut pending: Vec<Comment<'a>> = Vec::new();
    let mut newlines = 0usize;
    // A block comment, and the newlines before it, until what follows it says where it goes.
    let mut held: Option<(&'a str, usize)> = None;
    root.each_token(&mut |t| {
        if is_comment(t, src) {
            if let Some((h, before)) = held.take() {
                place(&mut out, &mut pending, h, before);
            }
            let text = t.text(src).trim_end();
            if text.starts_with("/*") {
                held = Some((text, newlines));
            } else if matches!(t.kind, TokenKind::Doc(_)) {
                // A doc comment documents what follows it: never the end of a token's line.
                place(&mut out, &mut pending, text, newlines.max(1));
            } else {
                place(&mut out, &mut pending, text, newlines);
            }
            newlines = 0;
        } else if t.is_trivia() {
            newlines += t.text(src).matches('\n').count();
        } else {
            let mut inline = Vec::new();
            let mut gap = newlines;
            if let Some((h, before)) = held.take() {
                if newlines == 0 && t.kind != TokenKind::Eof {
                    inline.push(h);
                    gap = before;
                } else {
                    place(&mut out, &mut pending, h, before);
                }
            }
            out.push(Info {
                lo: t.lo,
                leading: std::mem::take(&mut pending),
                blank: gap >= 2,
                inline,
                trailing: None,
            });
            newlines = 0;
        }
    });
    out
}

// ---------------------------------------------------------------------------------------------
// The tree walk.

#[derive(Clone, Copy)]
enum El<'a> {
    Tok(&'a Token),
    Node(&'a Node),
}

fn elements(n: &Node) -> Vec<El<'_>> {
    n.children
        .iter()
        .filter_map(|c| match c {
            Child::Token(t) if t.is_trivia() || t.kind == TokenKind::Eof => None,
            Child::Token(t) => Some(El::Tok(t)),
            Child::Node(m) => Some(El::Node(m)),
        })
        .collect()
}

/// A token with the kind of the node holding it, which decides its spacing.
type At<'a> = (&'a Token, K);

fn first_tok(n: &Node) -> Option<At<'_>> {
    n.children.iter().find_map(|c| match c {
        Child::Token(t) if !t.is_trivia() && t.kind != TokenKind::Eof => Some((t, n.kind)),
        Child::Node(m) => first_tok(m),
        Child::Token(_) => None,
    })
}

fn last_tok(n: &Node) -> Option<At<'_>> {
    n.children.iter().rev().find_map(|c| match c {
        Child::Token(t) if !t.is_trivia() && t.kind != TokenKind::Eof => Some((t, n.kind)),
        Child::Node(m) => last_tok(m),
        Child::Token(_) => None,
    })
}

fn el_first<'a>(e: El<'a>, parent: K) -> Option<At<'a>> {
    match e {
        El::Tok(t) => Some((t, parent)),
        El::Node(n) => first_tok(n),
    }
}

fn el_last<'a>(e: El<'a>, parent: K) -> Option<At<'a>> {
    match e {
        El::Tok(t) => Some((t, parent)),
        El::Node(n) => last_tok(n),
    }
}

fn is_sym(t: &Token, s: Sym) -> bool {
    matches!(t.kind, TokenKind::Sym(x) if x == s)
}

/// How a delimited list breaks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Breaks {
    /// Never: items on one line (generics, patterns, capability lists, sets in types).
    Never,
    /// When the line is too long: one item per line, trailing comma.
    Fit,
    /// Always one item per line, trailing comma (struct fields, variants, `match` arms).
    Always,
    /// Always one member per line, no commas (effect, trait, `impl`, handler bodies).
    Members,
}

#[derive(Clone, Copy)]
struct Style {
    breaks: Breaks,
    /// Spaces inside the delimiters when flat: `{ a }`, not `{a}`.
    pad: bool,
}

fn list_style(parent: K, open: &Token) -> Option<Style> {
    let TokenKind::Sym(s) = open.kind else {
        return None;
    };
    let (breaks, pad) = match (s, parent) {
        (Sym::LBrace, K::Effect | K::Trait | K::Impl | K::Handler) => (Breaks::Members, true),
        (Sym::LBrace, K::Struct | K::Enum | K::ExprMatch) => (Breaks::Always, true),
        (Sym::LBrace, K::ExprStructLit | K::ExprNew | K::Variant) => (Breaks::Fit, true),
        (Sym::LBrace, K::PatternAlt) => (Breaks::Never, true),
        (
            Sym::LBrace,
            K::UseList
            | K::OriginList
            | K::DropsBound
            | K::BoundRow
            | K::Edges
            | K::BoundNames
            | K::BoundGround
            | K::Ty
            | K::BoundDecl
            | K::ExternRow,
        ) => (Breaks::Never, false),
        (
            Sym::LParen,
            K::Fn
            | K::ImplMethod
            | K::TraitMethod
            | K::Op
            | K::Clause
            | K::Extern
            | K::Handler
            | K::Args
            | K::Ty
            | K::Struct,
        ) => (Breaks::Fit, false),
        (Sym::LBracket, K::ExprArrayList) => (Breaks::Fit, false),
        (Sym::LParen | Sym::LBracket, _) => (Breaks::Never, false),
        (Sym::Lt, K::TArgs | K::TParams | K::FnRParams) => (Breaks::Never, false),
        (Sym::Pipe, K::ExprClosure) => (Breaks::Never, false),
        _ => return None,
    };
    Some(Style { breaks, pad })
}

fn closer(open: Sym) -> Sym {
    match open {
        Sym::LParen => Sym::RParen,
        Sym::LBracket => Sym::RBracket,
        Sym::LBrace => Sym::RBrace,
        Sym::Lt => Sym::Gt,
        _ => Sym::Pipe,
    }
}

/// The index and token closing the delimiter at `els[i]`, among the same node's children.
fn matching<'a>(els: &[El<'a>], i: usize) -> Option<(usize, &'a Token)> {
    let El::Tok(open) = els[i] else { return None };
    let TokenKind::Sym(o) = open.kind else {
        return None;
    };
    let c = closer(o);
    let mut depth = 0usize;
    for (j, e) in els.iter().enumerate().skip(i + 1) {
        let El::Tok(t) = *e else { continue };
        if o != c && is_sym(t, o) {
            depth += 1;
        } else if is_sym(t, c) {
            if depth == 0 {
                return Some((j, t));
            }
            depth -= 1;
        }
    }
    None
}

/// Bodies that are always broken: a function's, a clause's, `finally`'s, drop glue's.
fn item_body(parent: K) -> bool {
    matches!(
        parent,
        K::Fn | K::ImplMethod | K::Clause | K::Finally | K::DropGlue | K::Extern
    )
}

/// Whether writing `b` right after `a` would lex as different tokens: two word characters
/// meet, `b'` starts a byte literal, `//` a comment, or two symbols form a longer one (`x? ?`
/// is not `x??`). `sep` puts nothing tight after a `?` but a symbol, so no hole forms.
fn glues(src: &str, a: &Token, b: &Token) -> bool {
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let (a_text, b_text) = (a.text(src), b.text(src));
    let (Some(&last), Some(&first)) = (a_text.as_bytes().last(), b_text.as_bytes().first()) else {
        return false;
    };
    if word(last) && word(first) || a_text == "b" && first == b'\'' {
        return true;
    }
    match (&a.kind, &b.kind) {
        (TokenKind::Sym(x), TokenKind::Sym(y)) => {
            let (x, y) = (x.text(), y.text());
            x.ends_with('/') && y.starts_with('/')
                || SYM_TEXTS
                    .iter()
                    .any(|s| s.len() > x.len() && s.starts_with(x) && y.starts_with(&s[x.len()..]))
        }
        _ => false,
    }
}

/// The separator between adjacent tokens `a` and `b` of one sequence, of source `src`: none or
/// one space.
fn sep<'a>(src: &str, (a, ak): At<'_>, (b, bk): At<'_>) -> Doc<'a> {
    use TokenKind::Sym as S;
    let generic = |k| matches!(k, K::TArgs | K::TParams | K::FnRParams);
    let tight = match (&a.kind, &b.kind) {
        // `effect E : P`, as Core W writes inclusion.
        (_, S(Sym::Colon)) if bk == K::Effect => false,
        // An array pattern's rest keeps its space (`[a, ..]`, `[x @ ..]`); a range's `..` glues.
        (_, S(Sym::DotDot)) if bk == K::PatRest => false,
        // A lockstep `for`'s last counter `lo..` keeps its space before the body.
        (S(Sym::DotDot), S(Sym::LBrace)) if ak == K::ExprFor => false,
        // An empty pair is `{}`, `[v] {}` as an empty block or struct literal.
        (S(Sym::LBrace), S(Sym::RBrace)) => true,
        (
            _,
            S(
                Sym::Comma
                | Sym::Semi
                | Sym::RParen
                | Sym::RBracket
                | Sym::Dot
                | Sym::Question
                | Sym::ColonColon
                | Sym::Colon
                | Sym::DotDot
                | Sym::DotDotEq,
            ),
        ) => true,
        // A shift is two adjacent `<` or `>` tokens and never has a space between them, nor
        // has `<<=` or `>>=` (`<` `<=`, `>` `>=`): a parsed file has `<=` right after `<`, or
        // `>=` after `>`, only there, as no type's closing `>` is followed by `>=`.
        (S(Sym::Lt), S(Sym::Lt) | S(Sym::Le)) | (S(Sym::Gt), S(Sym::Gt) | S(Sym::Ge)) => true,
        // An index or caps `[` glues to its base; an array literal, a type `[` and a reflected
        // variant or field (`[v] { [f]: e }`, a `[v](p)` pattern) keep their space.
        (_, S(Sym::LBracket))
            if !matches!(
                bk,
                K::ExprArray | K::ExprArrayList | K::Ty | K::ExprReflectLit | K::PatternAlt
            ) =>
        {
            true
        }
        (
            S(
                Sym::LParen
                | Sym::LBracket
                | Sym::Dot
                | Sym::ColonColon
                | Sym::Hash
                | Sym::DotDot
                | Sym::DotDotEq,
            ),
            _,
        ) => true,
        (S(Sym::Lt), _) if generic(ak) => true,
        (_, S(Sym::Lt | Sym::Gt)) if generic(bk) => true,
        (S(Sym::Star | Sym::Bang | Sym::Minus), _)
            if matches!(ak, K::ExprUnary | K::FactSign | K::ExternLink) =>
        {
            true
        }
        // A negative literal pattern's sign.
        (S(Sym::Minus), _) if ak == K::PatternAlt => true,
        (S(Sym::Amp), _)
            if matches!(
                ak,
                K::ExprBorrow | K::Ty | K::Recv | K::ExprMatch | K::LetCond | K::Param
            ) =>
        {
            true
        }
        // A reference pattern's `&` (`&&` two of them) glues to its pattern.
        (S(Sym::Amp | Sym::AndAnd), _) if ak == K::PatternAlt => true,
        // A tuple type's or pattern's `(` keeps its space (`for (A, B)`, `= (A, B)`,
        // `let (a, b)`, a tuple struct's field `pub (A, B)`); an argument list (`Fn(A)`,
        // `fn(A)`, `Some(x)`, `[v](p)`) glues to its head.
        (_, S(Sym::LParen)) if matches!(bk, K::Ty | K::PatternAlt) => match a.kind {
            TokenKind::Ident => true,
            TokenKind::Kw => !matches!(a.text(src), "for" | "let" | "in" | "is" | "pub"),
            // `[v](p)` glues; `x @ (a | b)` and a tuple pattern's `, (` keep their space.
            TokenKind::Sym(s) => bk == K::PatternAlt && s == Sym::RBracket,
            _ => false,
        },
        (_, S(Sym::LParen)) => matches!(
            bk,
            K::Args
                | K::Fn
                | K::ImplMethod
                | K::TraitMethod
                | K::Op
                | K::Clause
                | K::Extern
                | K::Handler
                | K::Variant
                | K::Struct
                | K::PatternAlt
                | K::ReflectBound
                | K::FnBound
                | K::FieldDomain
                | K::ExprResume
                | K::MoveList
                | K::BoundInside
                | K::OriginTerm
                | K::UnsafePortable
                | K::AlignAttr
                | K::ItemAttr
                | K::OpParam
        ),
        _ => false,
    };
    if tight && !glues(src, a, b) {
        NIL
    } else {
        Doc::Space
    }
}

/// Where a capability row ends, which decides how it breaks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RowEnd {
    /// Before a body `{`: broken, the atoms take a trailing comma and `{` its own line.
    Body,
    /// Anywhere else (a `fn` type, a trait method's `;`).
    Other,
}

struct Fmt<'a> {
    /// The source the tokens index.
    src: &'a str,
    infos: Vec<Info<'a>>,
    /// Tokens whose leading comments are emitted.
    led: Vec<bool>,
    next: usize,
}

impl<'a> Fmt<'a> {
    fn new(root: &'a Node, src: &'a str) -> Self {
        let infos = infos(root, src);
        let led = vec![false; infos.len()];
        Fmt {
            src,
            infos,
            led,
            next: 0,
        }
    }

    /// Whether every token of the tree was emitted.
    fn all_emitted(&self) -> bool {
        self.next == self.infos.len()
    }

    fn index(&self, t: &Token) -> usize {
        self.infos
            .binary_search_by_key(&t.lo, |i| i.lo)
            .expect("a tree token")
    }

    fn blank_before(&self, t: &Token) -> bool {
        let info = &self.infos[self.index(t)];
        info.leading.first().map_or(info.blank, |c| c.blank)
    }

    /// The token's leading comments, each on its own line.
    fn leading(&mut self, t: &Token) -> Doc<'a> {
        let i = self.index(t);
        if self.led[i] || self.infos[i].leading.is_empty() {
            self.led[i] = true;
            return NIL;
        }
        self.led[i] = true;
        let info = &self.infos[i];
        let mut out = Vec::new();
        for (k, c) in info.leading.iter().enumerate() {
            out.push(Doc::Hard(k > 0 && c.blank));
            out.push(Doc::Text(c.text));
        }
        out.push(Doc::Hard(info.blank));
        Doc::Cat(out)
    }

    fn emit(&mut self, t: &'a Token, text: Doc<'a>) -> Doc<'a> {
        let lead = self.leading(t);
        let i = self.index(t);
        debug_assert!(i == self.next, "tokens are emitted in order");
        self.next = i + 1;
        let trailing = self.infos[i].trailing;
        let inline = std::mem::take(&mut self.infos[i].inline);
        if lead.is_empty() && inline.is_empty() && trailing.is_none() {
            return text;
        }
        let mut out = vec![lead];
        for c in inline {
            out.extend([Doc::Text(c), Doc::Text(" ")]);
        }
        out.push(text);
        if let Some(c) = trailing {
            out.push(Doc::Trailing(c));
            out.push(Doc::Hard(false));
        }
        Doc::Cat(out)
    }

    fn tok(&mut self, t: &'a Token) -> Doc<'a> {
        self.emit(t, Doc::Text(t.text(self.src)))
    }

    fn tok_if_break(&mut self, t: &'a Token) -> Doc<'a> {
        self.emit(t, Doc::IfBreak(t.text(self.src)))
    }

    /// A dropped token's comments.
    fn drop_tok(&mut self, t: &'a Token) -> Doc<'a> {
        self.emit(t, NIL)
    }

    /// Takes the comment ending the line of `els`' last token, for a comma added after it.
    fn take_trailing(&mut self, els: &[El<'a>], parent: K) -> Option<&'a str> {
        let (t, _) = el_last(*els.last()?, parent)?;
        let i = self.index(t);
        self.infos[i].trailing.take()
    }

    fn file(&mut self, root: &'a Node) -> Doc<'a> {
        let mut out = Vec::new();
        // An `impl … = H;` has no body: consecutive ones group as `use`s do.
        let line = |n: &Node| match n.kind {
            K::Use | K::Const | K::Static => Some(n.kind),
            K::Impl => (n.children.iter())
                .any(|c| matches!(c, Child::Node(m) if m.kind == K::ImplAlias))
                .then_some(K::ImplAlias),
            _ => None,
        };
        let mut prev: Option<Option<K>> = None;
        for e in elements(root) {
            match e {
                El::Node(n) => {
                    let Some((first, _)) = first_tok(n) else {
                        continue;
                    };
                    let here = line(n);
                    if let Some(p) = prev {
                        // Consecutive `use`s, consecutive `const`s and consecutive named impls
                        // keep the source's blank line or none (rule 3).
                        let grouped = p.is_some() && p == here;
                        let blank = !grouped || self.blank_before(first);
                        out.push(Doc::Hard(blank));
                    }
                    out.push(self.node(n));
                    prev = Some(here);
                }
                El::Tok(t) => out.push(self.tok(t)),
            }
        }
        if let Some(Child::Token(eof)) = root.children.last()
            && eof.kind == TokenKind::Eof
        {
            let blank = self.blank_before(eof);
            let lead = self.leading(eof);
            if !lead.is_empty() && prev.is_some() {
                out.push(Doc::Hard(blank));
            }
            out.push(lead);
            let i = self.index(eof);
            self.next = i + 1;
        }
        Doc::Cat(out)
    }

    fn node(&mut self, n: &'a Node) -> Doc<'a> {
        match n.kind {
            K::ExprIf => self.if_chain(n),
            K::Block => self.block(n, false, true),
            K::ExprInterp => self.verbatim(n),
            K::ExprBinary if chain_op(n).is_some() => self.chain(n, false),
            K::Ensures => match elements(n)[..] {
                // On one line, it keeps no trailing comma.
                [ref facts @ .., El::Tok(t)] if is_sym(t, Sym::Comma) => {
                    let facts = self.seq(n.kind, facts);
                    Doc::Cat(vec![facts, self.drop_tok(t)])
                }
                ref all => self.seq(n.kind, all),
            },
            _ => self.seq(n.kind, &elements(n)),
        }
    }

    /// `a && b && c`: flat when it fits, else one operand per line, each after its operator,
    /// one level in (rustfmt's layout); before a body, the body's `{` then takes its own line.
    /// The chain is its operator's left-nested run; an operand of another operator is its own.
    fn chain(&mut self, n: &'a Node, body: bool) -> Doc<'a> {
        let op = chain_op(n);
        let mut rights = Vec::new();
        let mut left = El::Node(n);
        while let El::Node(m) = left
            && chain_op(m) == op
            && let [l, El::Tok(t), r] = elements(m)[..]
        {
            rights.push((t, r));
            left = l;
        }
        let lead = match first_tok(n) {
            Some((t, _)) => self.leading(t),
            None => NIL,
        };
        let first = self.seq(K::ExprBinary, &[left]);
        let mut rest = Vec::with_capacity(4 * rights.len());
        for &(t, r) in rights.iter().rev() {
            rest.push(Doc::Line);
            rest.push(self.tok(t));
            if let Some(f) = el_first(r, K::ExprBinary) {
                rest.push(sep(self.src, (t, K::ExprBinary), f));
            }
            rest.push(self.seq(K::ExprBinary, &[r]));
        }
        let mut g = vec![first, Doc::Indent(rest)];
        if body {
            g.push(Doc::Soft);
        }
        Doc::Cat(vec![lead, group(g)])
    }

    /// An arm's pattern `A | B | C`: flat when it fits, else one alternative per line, each after
    /// its `|`, at the arm's own level (rustfmt's layout).
    fn alternatives(&mut self, n: &'a Node) -> Doc<'a> {
        let els = elements(n);
        let Some((&first, rest)) = els.split_first() else {
            return NIL;
        };
        if rest.is_empty() {
            return self.node(n);
        }
        let lead = match first_tok(n) {
            Some((t, _)) => self.leading(t),
            None => NIL,
        };
        let mut g = vec![self.seq(n.kind, &[first])];
        for alt in rest.chunks(2) {
            g.push(Doc::Line);
            g.push(self.seq(n.kind, alt));
        }
        Doc::Cat(vec![lead, group(g)])
    }

    /// `n` as written: an interpolated literal is one line (the lexer holds it so), and laying
    /// out its holes could break one.
    fn verbatim(&mut self, n: &'a Node) -> Doc<'a> {
        let mut toks = Vec::new();
        n.each_token(&mut |t| {
            if !t.is_trivia() {
                toks.push(t);
            }
        });
        let (Some(&first), Some(&last)) = (toks.first(), toks.last()) else {
            return NIL;
        };
        let text = &self.src[first.lo as usize..last.hi as usize];
        let mut out = vec![self.emit(first, Doc::Text(text))];
        for &t in &toks[1..] {
            out.push(self.drop_tok(t));
        }
        Doc::Cat(out)
    }

    /// `els` (children of a `parent` node) joined by `sep`, with delimited lists, blocks and
    /// rows laid out by their own rules.
    fn seq(&mut self, parent: K, els: &[El<'a>]) -> Doc<'a> {
        let mut out = Vec::new();
        let mut prev: Option<At<'a>> = None;
        let mut forced: Option<Doc<'a>> = None;
        let mut i = 0;
        while i < els.len() {
            let e = els[i];
            let Some(first) = el_first(e, parent) else {
                i += 1;
                continue;
            };
            let mut last = el_last(e, parent).expect("a first token has a last");
            let mut after = None;
            let doc = match e {
                El::Tok(t) => match (list_style(parent, t), matching(els, i)) {
                    (Some(style), Some((j, close))) => {
                        last = (close, parent);
                        let d = self.list(parent, t, &els[i + 1..j], close, style);
                        i = j;
                        d
                    }
                    _ => self.tok(t),
                },
                El::Node(n) => match n.kind {
                    K::Block => self.block(n, item_body(parent), true),
                    K::Row => {
                        let end = match els.get(i + 1) {
                            Some(El::Node(m)) if matches!(m.kind, K::Block | K::ExprBlock) => {
                                RowEnd::Body
                            }
                            Some(El::Tok(t)) if is_sym(t, Sym::LBrace) => RowEnd::Body,
                            _ => RowEnd::Other,
                        };
                        if end != RowEnd::Other {
                            after = Some(NIL);
                        }
                        self.row(n, end)
                    }
                    K::ItemAttr => {
                        after = Some(Doc::Hard(false));
                        let run = i
                            + (els[i..].iter())
                                .take_while(|e| matches!(e, El::Node(m) if m.kind == K::ItemAttr))
                                .count();
                        match self.attr_run(&els[i..run], els.get(run).copied(), parent) {
                            // `after` lays out what follows, so no `last` is read here.
                            Some(d) => {
                                i = run - 1;
                                d
                            }
                            None => self.node(n),
                        }
                    }
                    K::ExprBinary if chain_op(n).is_some() => match els.get(i + 1) {
                        // `while a && b { … }`: one group, as an `if` chain is, so a broken
                        // condition breaks the body too. The body block (`while`, `for`) is the
                        // only node a sequence holds after a chain: an `if` is `if_parts`', and
                        // every other form puts a token after its expression.
                        Some(&El::Node(b)) => {
                            let cond = self.chain(n, true);
                            let body = self.block(b, item_body(parent), false);
                            last = el_last(El::Node(b), parent).expect("a block has tokens");
                            i += 1;
                            group(vec![cond, Doc::Space, body])
                        }
                        _ => self.node(n),
                    },
                    K::Pattern if parent == K::Arm => self.alternatives(n),
                    K::Pattern if parent == K::ExprIs => Doc::Indent(vec![self.alternatives(n)]),
                    _ => self.node(n),
                },
            };
            if let Some(p) = prev {
                out.push(forced.take().unwrap_or_else(|| sep(self.src, p, first)));
            }
            out.push(doc);
            prev = Some(last);
            forced = after;
            i += 1;
        }
        Doc::Cat(out)
    }

    /// The attributes `run` of a member, `next` the element after them, as `weir fmt` writes
    /// them (surface.md §14): the member's doc comment first, wherever among them it was
    /// written, then the attributes in `ItemAttr`'s order, one a line. `None`, leaving them as
    /// written, when a comment other than a doc comment lies among them or after them before
    /// `next`: no such comment moves.
    fn attr_run(&mut self, run: &[El<'a>], next: Option<El<'a>>, parent: K) -> Option<Doc<'a>> {
        let (first, _) = el_first(run[0], parent)?;
        let (end, _) = el_last(run[run.len() - 1], parent)?;
        let (lo, hi) = (self.index(first), self.index(end));
        let to = match next.and_then(|e| el_first(e, parent)) {
            Some((t, _)) => self.index(t),
            None => hi,
        };
        // Where each attribute opens: a doc comment may stand only before one (or after the
        // run); one inside an attribute's brackets is no doc of the member, so it stays.
        let opens: Vec<usize> = (run.iter())
            .filter_map(|&e| el_first(e, parent))
            .map(|(t, _)| self.index(t))
            .collect();
        let doc = |c: &Comment<'_>| c.text.starts_with("///") && !c.text.starts_with("////");
        let clean = |k: usize, info: &Info<'_>| {
            let docs = k > hi || opens.contains(&k);
            (k == lo || (docs && info.leading.iter().all(doc)) || info.leading.is_empty())
                && (k > hi || (info.inline.is_empty() && info.trailing.is_none()))
        };
        if !(lo..=to).all(|k| clean(k, &self.infos[k])) {
            return None;
        }
        let lead = self.leading(first);
        let mut out = vec![lead];
        for info in &mut self.infos[lo + 1..=to] {
            for c in std::mem::take(&mut info.leading) {
                out.extend([Doc::Text(c.text), Doc::Hard(false)]);
            }
        }
        let mut attrs: Vec<(Option<ItemAttr>, Doc<'a>)> = (run.iter())
            .map(|&e| {
                let El::Node(n) = e else {
                    unreachable!("a run of attribute nodes")
                };
                let kind = (n.tokens().nth(2)).and_then(|t| ItemAttr::from_name(t.text(self.src)));
                (kind, self.node(n))
            })
            .collect();
        attrs.sort_by_key(|(k, _)| *k);
        for (k, (_, d)) in attrs.into_iter().enumerate() {
            if k > 0 {
                out.push(Doc::Hard(false));
            }
            out.push(d);
        }
        Some(Doc::Cat(out))
    }

    fn list(
        &mut self,
        parent: K,
        open: &'a Token,
        inner: &[El<'a>],
        close: &'a Token,
        style: Style,
    ) -> Doc<'a> {
        let items = if style.breaks == Breaks::Members {
            inner.iter().map(|&e| (vec![e], None)).collect()
        } else {
            split_commas(inner)
        };
        let breaks_with_comma = matches!(style.breaks, Breaks::Fit | Breaks::Always);
        let lead_open = self.leading(open);
        let open_d = self.tok(open);
        let n = items.len();
        if n == 0 {
            return self.empty(lead_open, open_d, close);
        }
        // `(T,)` is no grouping `(T)`: a one-item parenthesised list keeps the comma it was
        // written with, and a broken grouping takes none, which would make it a 1-tuple.
        let one = n == 1
            && is_sym(open, Sym::LParen)
            && matches!(parent, K::Ty | K::ExprTuple | K::PatternAlt);
        let mut docs = Vec::with_capacity(n);
        for (k, (els, comma)) in items.iter().enumerate() {
            let blank = els
                .first()
                .and_then(|&e| el_first(e, parent))
                .is_some_and(|(t, _)| self.blank_before(t));
            let last = k + 1 == n && !(one && comma.is_some());
            let trailing = breaks_with_comma && !(one && comma.is_none());
            let (e, c) = self.item(parent, els, *comma, last, trailing);
            docs.push((e, c, blank));
        }
        let close_lead = self.leading(close);
        let close_d = self.tok(close);
        match style.breaks {
            // Padded only for a struct pattern's fields: `S { a, .. }`.
            Breaks::Never => {
                let mut out = vec![lead_open, open_d];
                for (k, (e, c, _)) in docs.into_iter().enumerate() {
                    if k > 0 || style.pad {
                        out.push(Doc::Space);
                    }
                    out.push(e);
                    out.push(c);
                }
                if style.pad {
                    out.push(Doc::Space);
                }
                out.push(close_lead);
                out.push(close_d);
                Doc::Cat(out)
            }
            Breaks::Always | Breaks::Members => {
                let mut body = Vec::new();
                for (k, (e, c, blank)) in docs.into_iter().enumerate() {
                    body.push(Doc::Hard(k > 0 && blank));
                    body.push(e);
                    body.push(c);
                }
                body.push(close_lead);
                Doc::Cat(vec![
                    lead_open,
                    open_d,
                    Doc::Indent(body),
                    Doc::Hard(false),
                    close_d,
                ])
            }
            Breaks::Fit => {
                let overflow = parent == K::Args
                    && matches!(items.last(), Some((els, _)) if els.len() == 1 && overflows(els[0]));
                let mut items = Vec::with_capacity(n);
                let mut trail = NIL;
                for (k, (e, c, _)) in docs.into_iter().enumerate() {
                    if k + 1 == n {
                        items.push(e);
                        trail = c;
                    } else {
                        items.push(Doc::Cat(vec![e, c]));
                    }
                }
                let head_hard = open_d.hard()
                    || items[..n - 1].iter().any(Doc::hard)
                    || trail.hard()
                    || close_lead.hard();
                let hard = head_hard || items[n - 1].hard();
                Doc::Cat(vec![
                    lead_open,
                    Doc::List(Box::new(ListDoc {
                        open: open_d,
                        items,
                        trail,
                        close_lead,
                        close: close_d,
                        pad: style.pad,
                        overflow,
                        hard,
                        head_hard,
                    })),
                ])
            }
        }
    }

    /// `with a, b`: one atom per line when too long.
    fn row(&mut self, n: &'a Node, end: RowEnd) -> Doc<'a> {
        let els = elements(n);
        let Some((&El::Tok(with), rest)) = els.split_first() else {
            return self.seq(n.kind, &els);
        };
        let atoms = split_commas(rest);
        let lead = self.leading(with);
        let with_d = self.tok(with);
        let mut inner = Vec::new();
        let count = atoms.len();
        for (k, (els, comma)) in atoms.iter().enumerate() {
            inner.push(Doc::Line);
            let (e, c) = self.item(n.kind, els, *comma, k + 1 == count, end == RowEnd::Body);
            inner.push(e);
            inner.push(c);
        }
        let mut g = vec![with_d, Doc::Indent(inner)];
        if end == RowEnd::Body {
            g.push(Doc::Line);
        }
        Doc::Cat(vec![lead, group(g)])
    }

    /// One item of a comma list and the comma after it: kept between items; after the last,
    /// shown only when the list breaks (`trailing`), else dropped; added when `trailing` and
    /// missing, before the comment that ended the item's line.
    fn item(
        &mut self,
        parent: K,
        els: &[El<'a>],
        comma: Option<&'a Token>,
        last: bool,
        trailing: bool,
    ) -> (Doc<'a>, Doc<'a>) {
        // Nothing follows a literal's `..base`, a comma included.
        let base = matches!(els, [El::Node(n)] if n.kind == K::StructBase);
        let added = comma.is_none() && trailing && !base;
        let moved = if added {
            self.take_trailing(els, parent)
        } else {
            None
        };
        let e = self.seq(parent, els);
        let c = match comma {
            Some(c) if !last => self.tok(c),
            Some(c) if trailing => self.tok_if_break(c),
            Some(c) => self.drop_tok(c),
            None if added => added_comma(moved),
            None => NIL,
        };
        (e, c)
    }

    /// Delimiters with nothing but comments between them; with none, `()` never breaks.
    fn empty(&mut self, lead: Doc<'a>, open: Doc<'a>, close: &'a Token) -> Doc<'a> {
        let close_lead = self.leading(close);
        let close_d = self.tok(close);
        if close_lead.is_empty() {
            return Doc::Cat(vec![lead, open, close_d]);
        }
        Doc::Cat(vec![
            lead,
            group(vec![
                open,
                Doc::Indent(vec![close_lead]),
                Doc::Soft,
                close_d,
            ]),
        ])
    }

    /// `{ stmt… tail }`: broken when `always`, or holding a statement; else flat if it fits.
    /// Ungrouped (`grouped` false), its line breaks belong to the enclosing `if` chain.
    fn block(&mut self, n: &'a Node, always: bool, grouped: bool) -> Doc<'a> {
        let els = elements(n);
        let (Some(&El::Tok(open)), Some(&El::Tok(close))) = (els.first(), els.last()) else {
            return self.seq(n.kind, &els);
        };
        let mut members: Vec<Vec<El<'a>>> = Vec::new();
        for &e in &els[1..els.len() - 1] {
            match e {
                El::Node(_) => members.push(vec![e]),
                El::Tok(_) => match members.last_mut() {
                    Some(m) => m.push(e),
                    None => members.push(vec![e]),
                },
            }
        }
        let has_stmt = members
            .iter()
            .flatten()
            .any(|e| matches!(e, El::Node(m) if matches!(m.kind, K::Const | K::StmtLet | K::StmtWith | K::StmtExpr)));
        let broken = always || has_stmt || members.len() > 1;
        let lead = if grouped { self.leading(open) } else { NIL };
        let open_d = self.tok(open);
        if members.is_empty() {
            return self.empty(lead, open_d, close);
        }
        let mut body = Vec::new();
        for (k, m) in members.iter().enumerate() {
            let blank = el_first(m[0], n.kind).is_some_and(|(t, _)| self.blank_before(t));
            body.push(match (k, broken) {
                (0, true) => Doc::Hard(false),
                (0, false) => Doc::Line,
                _ => Doc::Hard(blank),
            });
            body.push(self.seq(K::Block, m));
        }
        body.push(self.leading(close));
        let close_d = self.tok(close);
        let edge = if broken { Doc::Hard(false) } else { Doc::Line };
        let ds = vec![open_d, Doc::Indent(body), edge, close_d];
        if grouped {
            Doc::Cat(vec![lead, group(ds)])
        } else {
            Doc::Cat(ds)
        }
    }

    /// `if c { a } else if d { b } else { e }`: one group, so every block breaks or none.
    fn if_chain(&mut self, n: &'a Node) -> Doc<'a> {
        let lead = match first_tok(n) {
            Some((t, _)) => self.leading(t),
            None => NIL,
        };
        let mut parts = Vec::new();
        self.if_parts(n, &mut parts);
        Doc::Cat(vec![lead, group(parts)])
    }

    fn if_parts(&mut self, n: &'a Node, parts: &mut Vec<Doc<'a>>) {
        for (k, e) in elements(n).into_iter().enumerate() {
            if k > 0 {
                parts.push(Doc::Space);
            }
            match e {
                El::Tok(t) => parts.push(self.tok(t)),
                El::Node(m) => match m.kind {
                    K::Block => parts.push(self.block(m, false, false)),
                    K::ExprIf => self.if_parts(m, parts),
                    K::ExprBlock => match elements(m).as_slice() {
                        [El::Node(b)] if b.kind == K::Block => {
                            parts.push(self.block(b, false, false))
                        }
                        _ => parts.push(self.node(m)),
                    },
                    K::ExprBinary if chain_op(m).is_some() => parts.push(self.chain(m, true)),
                    _ => parts.push(self.node(m)),
                },
            }
        }
    }
}

/// The trailing comma a broken list adds, before the comment its last item's line ends with.
fn added_comma(comment: Option<&str>) -> Doc<'_> {
    match comment {
        Some(c) => Doc::Cat(vec![Doc::IfBreak(","), Doc::Trailing(c), Doc::Hard(false)]),
        None => Doc::IfBreak(","),
    }
}

/// The operator of `n` when it is a `&&` or `||`, which lays out as a chain (`Fmt::chain`).
fn chain_op(n: &Node) -> Option<Sym> {
    if n.kind != K::ExprBinary {
        return None;
    }
    match elements(n)[..] {
        [_, El::Tok(t), _] => match t.kind {
            TokenKind::Sym(s @ (Sym::AndAnd | Sym::OrOr)) => Some(s),
            _ => None,
        },
        _ => None,
    }
}

/// A last call argument that may stay on the call's line and break inside itself.
fn overflows(e: El<'_>) -> bool {
    let El::Node(n) = e else { return false };
    match n.kind {
        K::ExprBlock | K::ExprMatch | K::ExprStructLit | K::ExprNew => true,
        K::ExprClosure => matches!(
            n.child_nodes().last(),
            Some(b) if b.kind == K::ExprBlock
        ),
        K::ExprDyn => n
            .child_nodes()
            .last()
            .is_some_and(|c| overflows(El::Node(c))),
        _ => false,
    }
}

/// `els` split at its commas: each item with the comma after it, if any. An arm ends the one
/// before it, whose block needs none.
fn split_commas<'a>(els: &[El<'a>]) -> Vec<(Vec<El<'a>>, Option<&'a Token>)> {
    let mut items = Vec::new();
    let mut cur = Vec::new();
    for &e in els {
        match e {
            El::Tok(t) if is_sym(t, Sym::Comma) => items.push((std::mem::take(&mut cur), Some(t))),
            El::Node(n) if n.kind == K::Arm && !cur.is_empty() => {
                items.push((std::mem::replace(&mut cur, vec![e]), None));
            }
            _ => cur.push(e),
        }
    }
    if !cur.is_empty() {
        items.push((cur, None));
    }
    items
}
