//! The resilient surface parser (surface.md §1 step 1, §2–§5) and the typed view built from its
//! tree. Here the entry points, the `Parser` and its token cursor, node making and recovery;
//! its grammar is in three files, each calling only those before it and this one: types
//! (`ty.rs`), expressions (`expr.rs`), items (`item.rs`). A type reaches an expression (an
//! array's length written in place) only through the entry `expr` here.

mod build;
mod expr;
mod item;
#[cfg(test)]
mod tests;
mod ty;

use super::ast::{Attr, Bodies, ItemAttr, POLICY_ATTRS};
use super::cst::{Child, Node, SyntaxKind};
use super::lex::{DocKind, Piece, Sym, Token, TokenKind};
use crate::surface::{SRule, SurfaceError};
use crate::syntax::GroundAtom;
use crate::syntax::{
    Abi, BoundAttr, BoundOptIn, Destr, FileId, FloatTy, IntTy, Kind, MAX_NESTING, Span,
    TYPE_KEYWORDS, reserved_decl_name,
};

pub use build::{build, build_std, build_std_item, std_numbers};

/// `n` when `name` is `_n`, `_` then decimal digits: a tuple struct's field's name (surface.md
/// §3), which no braced struct, literal, pattern or field access may write.
pub fn tuple_field_index(name: &str) -> Option<&str> {
    let digits = name.strip_prefix('_')?;
    (!digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())).then_some(digits)
}

/// Whether `name` is a type word of Core W's alone: the surface writes `[T]` and `[u8]`, so a
/// program may give the name to an item of its own, which Core W text renames; a type parameter
/// or an associated type keeps its name there, so it is refused both (`decl_name`).
pub(in crate::surface) fn core_type_word(name: &str) -> bool {
    matches!(name, "Slice" | "Bytes")
}

/// Whether `name` is a built-in type's that a file's own `struct` or `enum` of the name hides, or
/// one it imports from a module outside std (surface.md §7): a type of the runtime or of storage,
/// not one every program is written with (`Int`, `Str`, `Box`).
pub(in crate::surface) fn hidable_type(name: &str) -> bool {
    matches!(
        name,
        "Arc"
            | "Arena"
            | "Atomic"
            | "Cont"
            | "Fd"
            | "Gen"
            | "Mem"
            | "Mutex"
            | "Pool"
            | "Ptr"
            | "Queue"
            | "Rc"
            | "Ref"
            | "Slots"
            | "Tracked"
            | "Unit"
            | "Waker"
    )
}

/// Whether `name` is a type name built into the grammar, which no item may take.
fn type_word(name: &str) -> bool {
    TYPE_KEYWORDS.contains(&name) && !core_type_word(name)
}

/// The expression that `word` starts, wherever one may stand, as its reader would write it
/// (`Parser::primary`); `None` for a word some position still reads as a name.
fn expr_form(word: &str) -> Option<&'static str> {
    Some(match word {
        "break" => "break",
        "cancel" => "cancel k",
        "continue" => "continue",
        "destroy" => "destroy x",
        "discard" => "discard x",
        "for" => "for x in xs { … }",
        "forget" => "forget x",
        "if" => "if c { … }",
        "loop" => "loop { … }",
        "match" => "match x { … }",
        "new" => "new T { … }",
        "resume" => "resume k(v)",
        "return" => "return x",
        "shield" => "shield { … }",
        "unsafe" => "unsafe { … }",
        "while" => "while c { … }",
        "with" => "with H { … }",
        "wrapping" => "wrapping { … }",
        _ => return None,
    })
}

/// The letter case that sorts names: uppercase a type or variant, lowercase a region or binder.
pub(super) fn starts_upper(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
}

/// Whether type node `n` (of source `src`) ends in a `fn` type written without parentheses: a
/// `fn` type, or a borrow of one. A `within` written after such a type is its own while its
/// limit slot is open, so a function's limit after it needs the type in parentheses.
pub(super) fn ends_in_fn_ty(n: &Node, src: &str) -> bool {
    match n.tokens().next() {
        Some(t) if t.kind == TokenKind::Sym(Sym::Amp) => (n.child_nodes_of(SyntaxKind::Ty))
            .last()
            .is_some_and(|inner| ends_in_fn_ty(inner, src)),
        Some(t) => t.kind == TokenKind::Kw && matches!(t.text(src), "fn" | "for"),
        None => false,
    }
}

/// The item keywords, `bound` among them: the old form of `limit`, parsed as it with its fix.
const ITEM_KWS: &[&str] = &[
    "pub", "effect", "limit", "row", "bound", "struct", "enum", "fn", "extern", "export", "static",
    "handler", "trait", "impl", "const",
];

/// The lossless tree of `text` (source `file`) and every syntax error; never fails.
pub fn parse(file: FileId, text: &str) -> (Node, Vec<SurfaceError>) {
    let (all_toks, lex_errors) = super::lex::lex(file, text);
    parse_tokens(file, text, all_toks, lex_errors, Bodies::Parse)
}

/// `parse` of `text` from `lex`'s tokens `all_toks` and errors `lex_errors`, its items' bodies
/// read as `bodies` says: with `Bodies::Skip`, each one's tokens in a `Skipped` node, so the
/// tree still holds every token and its items' declarations are those `Parse` gives.
pub fn parse_tokens(
    file: FileId,
    text: &str,
    all_toks: Vec<Token>,
    lex_errors: Vec<SurfaceError>,
    bodies: Bodies,
) -> (Node, Vec<SurfaceError>) {
    Parser::new(file, text, all_toks, bodies).whole(lex_errors)
}

/// The item whose tokens are `toks` of `text`: those after the member before it in its file
/// (the trivia and doc comment before it included) through its last one, then an `Eof`. Its
/// node is the one a parse of the whole file gives it, as an item is parsed alike wherever it
/// starts (`surface::load::tests::std_items_parse_alone_as_in_their_file`); `None` unless the
/// tokens hold one item and no error.
pub fn parse_item(text: &str, toks: Vec<Token>) -> Option<Node> {
    Parser::new(FileId::OUTSIDE, text, toks, Bodies::Parse).lone_item()
}

type PResult<T> = Result<T, SurfaceError>;

/// Where a node may start: its first byte and its first child's index in `Parser::children`.
/// A node is made only once its kind is known (`Parser::end`), so a level that makes none
/// (an operand with no operator after it) costs nothing.
#[derive(Clone, Copy)]
struct Mark {
    lo: u32,
    at: usize,
}

struct Parser<'s> {
    file: FileId,
    /// The source the tokens index.
    src: &'s str,
    all_toks: Vec<Token>,
    non_trivia: Vec<usize>,
    pos: usize,
    raw_pos: usize,
    prev_hi: u32,
    depth: u32,
    /// `{` consumed minus `}` consumed: where a failed member's recovery resumes.
    brace_depth: i32,
    allow_struct_lit: bool,
    /// In a pattern after `is` where no struct literal may stand, outside its delimiters: a `{`
    /// opens the body.
    bare_pattern: bool,
    /// In the condition of an `if` or a `while`, outside its delimiters and its scrutinees: a
    /// `let` may be an operand of its `&&` chain, and whether one was.
    in_cond: bool,
    saw_let: bool,
    /// In the scrutinee of a condition's `let`, outside its delimiters: `&&` and `||` end it.
    in_let: bool,
    /// Off in a `for` head and an index, where `..` is their own separator.
    allow_range: bool,
    /// The next `ty` is a whole parameter's or field's type (`item_ty`).
    item_ty: bool,
    /// The next `ty` is a closure literal's return type, whose trailing `fn` types take no
    /// `within`: a `within B {` after it is the closure's body (`closure_ret_ty`).
    closure_ret: bool,
    /// The token after the comma at which a type's row last ended (`type_row`), where an
    /// error says so.
    row_end: Option<u32>,
    /// The children of every open node, outermost first; `Mark::at` splits them.
    children: Vec<Child>,
    errors: Vec<SurfaceError>,
    /// Whether an item's bodies are parsed or kept as tokens (`body`).
    bodies: Bodies,
}

impl<'s> Parser<'s> {
    fn new(file: FileId, src: &'s str, all_toks: Vec<Token>, bodies: Bodies) -> Self {
        let non_trivia: Vec<usize> = (all_toks.iter().enumerate())
            .filter_map(|(i, t)| (!t.is_trivia()).then_some(i))
            .collect();
        Parser {
            file,
            src,
            all_toks,
            non_trivia,
            pos: 0,
            raw_pos: 0,
            prev_hi: 0,
            depth: 0,
            brace_depth: 0,
            allow_struct_lit: true,
            bare_pattern: false,
            in_cond: false,
            saw_let: false,
            in_let: false,
            allow_range: true,
            item_ty: false,
            closure_ret: false,
            row_end: None,
            children: Vec::new(),
            errors: Vec::new(),
            bodies,
        }
    }

    /// Its tokens parsed as a whole file (`parse_tokens`), after the lexer's `lex_errors`: the
    /// tree and every error, none the parser met at a token the lexer rejected.
    fn whole(mut self, lex_errors: Vec<SurfaceError>) -> (Node, Vec<SurfaceError>) {
        self.errors = lex_errors;
        let lexed = self.errors.len();
        let root = self.file();
        // A token the lexer rejected was reported there; the parser meeting it adds nothing.
        let starts: Vec<u32> = self.errors[..lexed].iter().map(|e| e.span.lo).collect();
        let mut k = 0;
        self.errors.retain(|e| {
            k += 1;
            k <= lexed || !starts.contains(&e.span.lo)
        });
        (root, self.errors)
    }

    /// Its tokens parsed as one item (`parse_item`): its node, unless they hold more or an
    /// error.
    fn lone_item(mut self) -> Option<Node> {
        self.doc_member(Parser::recover_top, Parser::item);
        let done = self.is_eof() && self.errors.is_empty();
        let node = self.children.into_iter().find_map(|c| match c {
            Child::Node(n) => Some(n),
            Child::Token(_) => None,
        });
        node.filter(|n| done && n.kind != SyntaxKind::Error)
    }

    /// An item's body (`{ … }` of a function, method, clause, `finally`, drop glue or extern),
    /// parsed, or under `Bodies::Skip` its tokens through the matching `}` kept as a `Skipped`
    /// node.
    fn body(&mut self) -> PResult<()> {
        match self.bodies {
            Bodies::Parse => self.block(),
            Bodies::Skip => self.sub(SyntaxKind::Skipped, Self::skip_braces),
        }
    }

    /// `{` through its matching `}`, each token into the current node as the lexer gave it, as
    /// `bump` would put them one by one.
    fn skip_braces(&mut self) -> PResult<()> {
        if !self.is_sym(Sym::LBrace) {
            return self.expected("`{`");
        }
        let mut depth = 0u32;
        let close = (self.cur_idx()..self.all_toks.len()).find(|&i| {
            match self.all_toks[i].kind {
                TokenKind::Sym(Sym::LBrace) => depth += 1,
                TokenKind::Sym(Sym::RBrace) => depth -= 1,
                _ => {}
            }
            depth == 0
        });
        let Some(close) = close else {
            return self.err(self.span(), "expected `}` to close this body");
        };
        let toks = &self.all_toks[self.raw_pos..=close];
        self.children.extend(toks.iter().map(|t| Child::Token(*t)));
        self.raw_pos = close + 1;
        self.prev_hi = self.all_toks[close].hi;
        self.pos = self.non_trivia.partition_point(|&i| i <= close);
        Ok(())
    }

    fn cur_idx(&self) -> usize {
        self.non_trivia[self.pos.min(self.non_trivia.len() - 1)]
    }

    fn peek(&self) -> &Token {
        &self.all_toks[self.cur_idx()]
    }

    fn peek_at(&self, n: usize) -> &Token {
        let idx = self.non_trivia[(self.pos + n).min(self.non_trivia.len() - 1)];
        &self.all_toks[idx]
    }

    fn span(&self) -> Span {
        self.peek().span(self.file)
    }

    /// Moves token `i` into the current node, as `kind`.
    fn push_tok(&mut self, i: usize, kind: TokenKind) {
        let t = self.all_toks[i];
        self.children.push(Child::Token(Token { kind, ..t }));
    }

    fn flush_trivia(&mut self) {
        let target = self.cur_idx();
        while self.raw_pos < target {
            self.push_tok(self.raw_pos, self.all_toks[self.raw_pos].kind);
            self.raw_pos += 1;
        }
    }

    fn flush_all(&mut self) {
        while self.raw_pos < self.all_toks.len() {
            self.push_tok(self.raw_pos, self.all_toks[self.raw_pos].kind);
            self.raw_pos += 1;
        }
    }

    /// Marks the start of a node at the next token; its leading trivia stays outside.
    fn begin(&mut self) -> Mark {
        self.flush_trivia();
        Mark {
            lo: self.peek().lo,
            at: self.children.len(),
        }
    }

    /// `begin` for a member a doc comment documents (surface.md §15): the trivia from its
    /// first `///` line on goes inside the node, before its first token, which its span still
    /// starts at.
    fn begin_doc(&mut self) -> Mark {
        let target = self.cur_idx();
        let doc = TokenKind::Doc(DocKind::Outer);
        let first = (self.raw_pos..target).find(|&i| self.all_toks[i].kind == doc);
        while self.raw_pos < first.unwrap_or(target) {
            self.push_tok(self.raw_pos, self.all_toks[self.raw_pos].kind);
            self.raw_pos += 1;
        }
        Mark {
            lo: self.peek().lo,
            at: self.children.len(),
        }
    }

    /// Makes the children since `m` one node of `kind`. Ending the same mark again wraps that
    /// node in another (a left-associative chain).
    fn end(&mut self, m: Mark, kind: SyntaxKind) {
        let children = self.children.split_off(m.at);
        let n = Node::new(kind, children, m.lo, self.prev_hi.max(m.lo));
        self.children.push(Child::Node(n));
    }

    /// Runs `f` and makes what it consumed one node of `kind`, whether or not it failed.
    fn sub(&mut self, kind: SyntaxKind, f: impl FnOnce(&mut Self) -> PResult<()>) -> PResult<()> {
        let m = self.begin();
        let r = f(self);
        self.end(m, kind);
        r
    }

    /// `sub` for a member a doc comment documents: a struct's field, an enum's variant.
    fn doc_sub(
        &mut self,
        kind: SyntaxKind,
        f: impl FnOnce(&mut Self) -> PResult<()>,
    ) -> PResult<()> {
        let m = self.begin_doc();
        let r = f(self);
        self.end(m, kind);
        r
    }

    /// One member of a body or file, parsed by `f` as a node of the kind it returns; on an
    /// error, which is recorded, `recover` skips to the member's end and the node is an `Error`.
    /// `recover` first closes every brace the member opened, so a member that failed inside a
    /// literal or block never ends the body around it.
    fn member(
        &mut self,
        recover: fn(&mut Self, bool),
        f: impl FnOnce(&mut Self) -> PResult<SyntaxKind>,
    ) {
        self.member_from(Self::begin, recover, f);
    }

    /// `member` for an item, an op, a method or a clause, which a doc comment documents.
    fn doc_member(
        &mut self,
        recover: fn(&mut Self, bool),
        f: impl FnOnce(&mut Self) -> PResult<SyntaxKind>,
    ) {
        self.member_from(Self::begin_doc, recover, f);
    }

    fn member_from(
        &mut self,
        begin: fn(&mut Self) -> Mark,
        recover: fn(&mut Self, bool),
        f: impl FnOnce(&mut Self) -> PResult<SyntaxKind>,
    ) {
        let before = self.pos;
        let depth = self.brace_depth;
        let m = begin(self);
        match f(self) {
            Ok(kind) => self.end(m, kind),
            Err(e) => {
                self.record(e);
                let closed = self.close_braces(depth);
                recover(self, closed || self.pos > before);
                self.end(m, SyntaxKind::Error);
            }
        }
    }

    /// Records a member's error, unless an inner member reported one at the same token: an
    /// unclosed block fails every member enclosing it there.
    fn record(&mut self, e: SurfaceError) {
        if self.errors.last().is_none_or(|l| l.span.lo != e.span.lo) {
            self.errors.push(e);
        }
    }

    /// Consumes tokens until every brace opened past `depth` is closed, or a declaration starts
    /// (a `}` was left out); whether it consumed any.
    fn close_braces(&mut self, depth: i32) -> bool {
        let mut any = false;
        while self.brace_depth > depth && !self.is_eof() && !self.at_decl_start() {
            self.bump();
            any = true;
        }
        any
    }

    /// Whether a declaration (an item, or a member of an `impl` or trait) starts here: what no
    /// statement or expression but a block's `const` starts with, where recovery resynchronises.
    fn at_decl_start(&self) -> bool {
        let (word, next) = if self.is_kw("pub") {
            (self.word_at(1), 2)
        } else {
            (self.word(), 1)
        };
        match word {
            "impl" => true,
            "unsafe" => self.word_at(next) == "fn",
            "fn" | "struct" | "enum" | "trait" | "effect" | "handler" | "limit" | "row"
            | "bound" | "extern" | "static" | "const" => {
                self.peek_at(next).kind == TokenKind::Ident
            }
            _ => self.is_sym(Sym::Hash) && self.is_sym_at(1, Sym::LBracket),
        }
    }

    /// Consumes the current token into the tree, as `kind`.
    fn bump_as(&mut self, kind: TokenKind) {
        self.flush_trivia();
        let idx = self.cur_idx();
        self.prev_hi = self.all_toks[idx].hi;
        match self.all_toks[idx].kind {
            TokenKind::Sym(Sym::LBrace) => self.brace_depth += 1,
            TokenKind::Sym(Sym::RBrace) => self.brace_depth -= 1,
            _ => {}
        }
        if self.raw_pos <= idx && kind != TokenKind::Eof {
            self.push_tok(idx, kind);
            self.raw_pos = idx + 1;
        }
        if self.pos + 1 < self.non_trivia.len() {
            self.pos += 1;
        }
    }

    /// Consumes the current token and returns its kind.
    fn bump(&mut self) -> TokenKind {
        let kind = self.peek().kind;
        self.bump_as(kind);
        kind
    }

    /// Consumes the current identifier as a keyword (`TokenKind::Kw`).
    fn bump_kw(&mut self) {
        self.bump_as(TokenKind::Kw);
    }

    /// Marks the last token consumed into the current node, an identifier, as a keyword.
    fn mark_kw(&mut self) {
        if let Some(Child::Token(t)) = self.children.last_mut() {
            t.kind = TokenKind::Kw;
        }
    }

    fn err<T>(&self, span: Span, msg: impl Into<String>) -> PResult<T> {
        Err(SurfaceError::new(SRule::Parse, span, msg))
    }

    fn err_here<T>(&self, msg: impl Into<String>) -> PResult<T> {
        self.err(self.span(), msg)
    }

    /// Records an old form at `at` with the fix `title` making `edits`, machine-applicable when
    /// `applicable` (else a suggestion: its edits would move a line); parsing goes on as if the
    /// new form were written (brief r12409 §7.1).
    fn old_form(
        &mut self,
        at: Span,
        msg: impl Into<String>,
        (title, applicable): (&str, bool),
        edits: Vec<(Span, String)>,
    ) {
        let mut e = SurfaceError::new(SRule::Parse, at, msg);
        e.fix = Some(Box::new(super::super::EditFix {
            title: title.into(),
            applicable,
            edits,
        }));
        self.errors.push(e);
    }

    /// The empty span at byte `at` of this file.
    fn point(&self, at: u32) -> Span {
        Span {
            lo: at,
            hi: at,
            ..self.span()
        }
    }

    /// The span of the type node the cursor just closed (`ty`), when it ends in a `fn` type
    /// written without parentheses (`ends_in_fn_ty`).
    fn ty_ending_in_fn(&self) -> Option<Span> {
        match self.children.last() {
            Some(Child::Node(n)) if n.kind == SyntaxKind::Ty && ends_in_fn_ty(n, self.src) => {
                Some(n.span(self.file))
            }
            _ => None,
        }
    }

    fn expected<T>(&self, what: &str) -> PResult<T> {
        let found = self.peek().describe(self.src);
        let mut msg = format!("expected {what}, found {found}");
        if self.row_end == Some(self.peek().lo) {
            msg.push_str(&format!(
                "; the row before the comma ended there, as {found} names no effect"
            ));
        }
        self.err_here(msg)
    }

    fn descend(&mut self) -> PResult<()> {
        if self.depth >= MAX_NESTING {
            return self.err_here(format!("nesting too deep: more than {MAX_NESTING} levels"));
        }
        self.depth += 1;
        Ok(())
    }

    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        self.descend()?;
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn with_struct_lit<T>(
        &mut self,
        allow: bool,
        f: impl FnOnce(&mut Self) -> PResult<T>,
    ) -> PResult<T> {
        let (lit, cond) = (self.allow_struct_lit, (self.in_cond, self.saw_let));
        let in_let = std::mem::take(&mut self.in_let);
        self.allow_struct_lit = allow;
        (self.in_cond, self.saw_let) = (false, false);
        let r = f(self);
        self.allow_struct_lit = lit;
        (self.in_cond, self.saw_let) = cond;
        self.in_let = in_let;
        r
    }

    fn with_range<T>(
        &mut self,
        allow: bool,
        f: impl FnOnce(&mut Self) -> PResult<T>,
    ) -> PResult<T> {
        let prev = self.allow_range;
        self.allow_range = allow;
        let r = f(self);
        self.allow_range = prev;
        r
    }

    fn is_eof(&self) -> bool {
        self.peek().kind == TokenKind::Eof
    }

    fn is_sym(&self, s: Sym) -> bool {
        matches!(self.peek().kind, TokenKind::Sym(x) if x == s)
    }

    fn is_sym_at(&self, n: usize, s: Sym) -> bool {
        matches!(self.peek_at(n).kind, TokenKind::Sym(x) if x == s)
    }

    fn word(&self) -> &'s str {
        self.word_at(0)
    }

    fn word_at(&self, n: usize) -> &'s str {
        let t = self.peek_at(n);
        match t.kind {
            TokenKind::Ident => t.text(self.src),
            _ => "",
        }
    }

    fn is_kw(&self, k: &str) -> bool {
        self.word() == k
    }

    /// Whether a name followed by one of `after` comes next: a `let` that binds a name rather
    /// than a pattern (`let _ = e;` included).
    fn binds_name(&self, after: &[Sym]) -> bool {
        self.peek().kind == TokenKind::Ident && after.iter().any(|&s| self.is_sym_at(1, s))
    }

    fn eat(&mut self, hit: bool) -> bool {
        if hit {
            self.bump();
        }
        hit
    }

    fn eat_sym(&mut self, s: Sym) -> bool {
        self.eat(self.is_sym(s))
    }

    fn eat_kw(&mut self, k: &str) -> bool {
        let hit = self.is_kw(k);
        if hit {
            self.bump_kw();
        }
        hit
    }

    fn expect_sym(&mut self, s: Sym) -> PResult<()> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            self.expected(&format!("`{}`", s.text()))
        }
    }

    fn expect_kw(&mut self, k: &str) -> PResult<()> {
        if self.eat_kw(k) {
            Ok(())
        } else {
            self.expected(&format!("`{k}`"))
        }
    }

    fn ident(&mut self) -> PResult<(&'s str, Span)> {
        if self.peek().kind != TokenKind::Ident {
            self.no_lifetime()?;
            return self.expected("identifier");
        }
        let sp = self.span();
        let name = self.peek().text(self.src);
        self.bump();
        Ok((name, sp))
    }

    /// `S-Parse` at a label, where a name or a type is read: a Rust lifetime.
    fn no_lifetime(&self) -> PResult<()> {
        if self.peek().kind != TokenKind::Label {
            return Ok(());
        }
        let name = self.peek().text(self.src);
        self.err_here(format!(
            "`{name}` is a loop's label, not a name: Weir has no lifetime parameters, so drop it; a borrow's origin is inferred, or written `&{{x}} T`"
        ))
    }

    /// `ident` naming a field of a struct written with braces, `what` it is: a name `_` and
    /// digits is a tuple struct's field, written only by position (`N(a, b)`, `v.0`), so the
    /// struct has one way to write each of its forms (surface.md §3). Recorded; parsing goes on.
    fn field_ident(&mut self, what: &str) -> PResult<(&'s str, Span)> {
        let (name, span) = self.ident()?;
        if let Some(n) = tuple_field_index(name) {
            let msg = format!(
                "`{name}` names a tuple struct's field, which has no name to write in {what}: declare it `struct N(A, …)`, build it `N(a, …)`, match it `N(p, …)` and read it `v.{n}`"
            );
            self.errors.push(SurfaceError::new(SRule::Parse, span, msg));
        }
        Ok((name, span))
    }

    /// `ident` naming a value read by that name alone, `what` it is (`value_name_at`).
    fn value_name(&mut self, what: &str) -> PResult<()> {
        self.value_name_at(0, what);
        self.ident().map(drop)
    }

    /// The token `k` ahead names a value read by that name alone, `what` it is: a word that
    /// starts an expression wherever one may stand (`primary`) is not read as it there.
    /// Recorded; parsing goes on. A `pub` function is also called by its module's path.
    fn value_name_at(&mut self, k: usize, what: &str) {
        let t = self.peek_at(k);
        let name = t.text(self.src);
        let Some(form) = expr_form(name).filter(|_| t.kind == TokenKind::Ident) else {
            return;
        };
        let span = Span {
            lo: t.lo,
            hi: t.hi,
            ..self.span()
        };
        let path = match what {
            "function" => {
                "; a method may have it (`T::new(…)`, `x.destroy()`), and a `pub` function, which other modules call by its path (`m::new(…)`)"
            }
            _ => "",
        };
        let msg = format!(
            "`{name}` starts an expression, `{form}`, which a use of {} of that name would read as: choose another name{path}",
            crate::syntax::articled(what)
        );
        self.errors.push(SurfaceError::new(SRule::Parse, span, msg));
    }

    fn decl_name(&mut self, what: &str) -> PResult<()> {
        let (name, span) = self.ident()?;
        let reason = if name == "Self" {
            "a built-in type name"
        } else if let Some(reason) =
            (reserved_decl_name(name, what == "handler")).filter(|_| match what {
                "variant" => false,
                "struct" | "enum" if hidable_type(name) => false,
                "type parameter" | "associated type" => true,
                _ => !core_type_word(name),
            })
        {
            reason
        } else {
            return Ok(());
        };
        let what = crate::syntax::articled(what);
        self.err(span, format!("`{name}` is {reason}; it cannot name {what}"))
    }

    /// `mut` before a binder name (`let mut x`, `Some(mut x)`): a Rust habit. Reported once, at
    /// `mut`, and skipped, so parsing goes on as if it were absent (decision 4292).
    fn stray_mut(&mut self, what: &str) {
        if !self.is_kw("mut") || self.peek_at(1).kind != TokenKind::Ident {
            return;
        }
        let name = self.peek_at(1).text(self.src);
        let msg = format!("{what} are mutable without `mut`: write `{name}`, not `mut {name}`");
        self.errors
            .push(SurfaceError::new(SRule::Parse, self.span(), msg));
        self.bump_kw();
    }

    fn comma_list(
        &mut self,
        open: Sym,
        close: Sym,
        mut item: impl FnMut(&mut Self) -> PResult<()>,
    ) -> PResult<()> {
        self.expect_sym(open)?;
        while !self.is_sym(close) && !self.is_eof() {
            item(self)?;
            if !self.eat_sym(Sym::Comma) {
                break;
            }
        }
        self.expect_sym(close)
    }

    fn opt_list(
        &mut self,
        open: Sym,
        close: Sym,
        item: impl FnMut(&mut Self) -> PResult<()>,
    ) -> PResult<()> {
        if !self.is_sym(open) {
            return Ok(());
        }
        self.comma_list(open, close, item)
    }

    fn kind(&mut self) -> PResult<Kind> {
        let Some(k) = Kind::from_name(self.word()) else {
            return self.expected("control kind");
        };
        self.bump_kw();
        Ok(k)
    }

    fn is_item_start(&self) -> bool {
        ITEM_KWS.contains(&self.word())
            || (self.is_sym(Sym::Hash) && self.is_sym_at(1, Sym::LBracket))
    }

    /// Consumes tokens into the current node until a top-level item boundary or `;` / `}` at depth 0.
    fn recover_top(&mut self, consumed_any: bool) {
        let mut braces = 0i32;
        if !consumed_any && !self.is_eof() && self.bump() == TokenKind::Sym(Sym::LBrace) {
            braces += 1;
        }
        while !self.is_eof() {
            if braces <= 0 && (self.is_item_start() || self.is_kw("use")) {
                break;
            }
            match self.bump() {
                TokenKind::Sym(Sym::LBrace) => braces += 1,
                TokenKind::Sym(Sym::RBrace) => {
                    braces -= 1;
                    if braces <= 0 {
                        break;
                    }
                }
                TokenKind::Sym(Sym::Semi) if braces <= 0 => break,
                _ => {}
            }
        }
    }

    /// Consumes tokens inside a `{ ... }` body (block, effect, handler, trait, impl) until `;` at
    /// depth 0, `}` at depth <= 0 (leaving the outer `}` unconsumed) or, at depth 0, the start
    /// of the next declaration.
    fn recover_stmt(&mut self, consumed_any: bool) {
        let mut braces = 0i32;
        if !consumed_any && !self.is_eof() && !self.is_sym(Sym::RBrace) {
            let t = self.bump();
            if t == TokenKind::Sym(Sym::LBrace) {
                braces += 1;
            } else if t == TokenKind::Sym(Sym::Semi) {
                return;
            }
        }
        while !self.is_eof() {
            if braces == 0 && (self.is_sym(Sym::RBrace) || self.at_decl_start()) {
                break;
            }
            match self.bump() {
                TokenKind::Sym(Sym::LBrace) => braces += 1,
                TokenKind::Sym(Sym::RBrace) => {
                    braces -= 1;
                    if braces <= 0 {
                        break;
                    }
                }
                TokenKind::Sym(Sym::Semi) if braces <= 0 => break,
                _ => {}
            }
        }
    }

    /// An expression: the entry every grammar reaches one through, a type's (an array's length
    /// written in place) included.
    fn expr(&mut self) -> PResult<()> {
        self.nested(Self::expr_inner)
    }
}
