//! The recursive-descent parser for Core W and its entry points. The `Parser`, its token
//! cursor and name recording are here; its grammar is in three files, each calling only those
//! before it and this one: types (`ty.rs`), expressions (`expr.rs`), items (`item.rs`).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::*;

mod expr;
mod item;
mod ty;

pub(crate) use expr::separate_comparisons;

/// Deepest syntactic nesting the parser accepts. Every later pass recurses on the tree, so the
/// bound counts tree depth: expressions, blocks, types, prefix operators, `dyn[c]` boxes, and one
/// level per operand of a `+`/`-` chain, `.field` chain, `on_abort` chain or `else if` arm.
pub const MAX_NESTING: u32 = 1000;

/// Type names built into the grammar; no struct, effect or handler may be declared with one.
/// `Group` (R-Device clause 15) is Core W's type but not yet a keyword: the surface, which reads
/// this list too, spells no `Group` (std's `regex` has a variant of that name).
pub const TYPE_KEYWORDS: &[&str] = &[
    "Unit", "Int", "Bool", "Str", "Bytes", "Cont", "Queue", "Box", "Ref", "Ptr", "Mem", "Slice",
    "Rc", "Arc", "Arena", "Tracked", "Pool", "Gen", "Waker", "Fd", "Mutex", "Slots", "Simd",
    "Mask", "char", "i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize", "f32",
    "f64", "dyn",
];

/// The Core W parameter a surface method's `self` receiver elaborates to; interfaces print it as `self`.
pub const SELF_PARAM: &str = "__self";

/// What starts the name of the continuation an answering clause's lowering gives it (surface.md
/// §3 "Answering clauses"); the op's name follows.
pub const ANSWERED: &str = "__k_";

/// `what` after its indefinite article, as a message names one of a kind (`an effect`).
pub(crate) fn articled(what: &str) -> String {
    let article = match what.starts_with(['a', 'e', 'i', 'o', 'u']) {
        true => "an",
        false => "a",
    };
    format!("{article} {what}")
}

/// Why `name` cannot name a declaration (`handler`: a handler's): a built-in type name, except
/// the prelude's `Pool` and `Gen` handlers.
pub fn reserved_decl_name(name: &str, handler: bool) -> Option<&'static str> {
    (TYPE_KEYWORDS.contains(&name) && !(handler && matches!(name, "Pool" | "Gen")))
        .then_some("a built-in type name")
}

/// What a name the Core W parser read is, for the navigation index (`surface::core_nav`). A
/// node's own name comes before every name of the same role nested in it, so it is the first
/// site of its role in the node's span (a field access's is the last).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameRole {
    /// The name an item, variant, struct field, op, type parameter, parameter or `let`
    /// declares, or a region a closure's `for<…>` binds.
    Decl,
    /// A binder after its node's keyword: `cont k`, a `with` capability, a
    /// `par` index, `finally[c]`.
    Bind,
    /// A name an expression reads (a variable, callee, performing capability, struct or
    /// variant of a literal or `new`, the operand of `resume`, `discard`, `forget`, `cancel`
    /// or `destroy`, an activated region), a struct's `#[on_abort = f]`, a handler's `region r`.
    Ref,
    /// A capability argument: `c` in `[c]` or `r` in `[r.alloc]`.
    Cap,
    /// The field of `e.f`.
    Field,
    /// The op of `c.op(…)` or of a handler clause.
    Op,
    /// A type, effect or region name in a type or a capability parameter.
    Type,
    /// A region a function type's `for<…>` binds.
    ForBinder,
    /// A type-namespace name in an item header: a bound's names, an extern's row, a struct's
    /// `unsafe portable(…)`, a function's `with` bound, a handler's effect.
    Header,
    /// A segment of a fact's path.
    Fact,
}

/// One name the parser read: its file-absolute span and its role.
#[derive(Clone, Copy, Debug)]
pub struct NameSite {
    pub span: Span,
    pub role: NameRole,
}

pub(super) struct Parser {
    toks: Vec<(Tok, Span)>,
    pos: usize,
    /// End byte of the last consumed token, from the file's start.
    prev_hi: u32,
    depth: u32,
    /// The item being parsed and the file offset of its first token, which its spans count from.
    item: ItemId,
    anchor: u32,
    /// The program's `Program::items`, while it parses.
    items: Vec<ItemNodes>,
    /// The anchors of the items this parse began.
    anchors: Vec<u32>,
    /// The `unsafe` keywords parsed so far (`Program::unsafes`).
    unsafes: Vec<Span>,
    /// The names read so far, in source order, when the caller asked for them.
    names: Option<Vec<NameSite>>,
    /// Every `const` the file declares: the parse reads such a name as the `const`, whose value
    /// `fill_values` writes in.
    consts: HashSet<String>,
    /// The `comptime for` binders around the expression being parsed, innermost last, each
    /// with whether it is a field binder: `b.name` and `b.index` read one.
    comptime: Vec<(String, bool)>,
    /// The file's `use` lines resolved (`parse_core_into`): after them each bound name reads
    /// as the Core W name of the item it imports.
    imports: Vec<Use>,
    /// The position in `Program::effects` of the first effect of each name, while `program`
    /// parses: how an effect finds its parents.
    effect_at: HashMap<String, usize>,
}

/// A struct's or enum's `fix`, `affine`, `copy` and `align(N)` attributes, while they parse.
#[derive(Default)]
pub(super) struct Shape {
    fix: bool,
    affine: bool,
    copy: bool,
    align: Option<Align>,
}

/// The keyword that starts a top-level item.
#[derive(Clone, Copy)]
pub(super) enum ItemKw {
    Effect,
    Limit,
    Struct,
    Enum,
    Fn,
    Extern,
    Static,
    Handler,
    Const,
    Canon,
}

/// A parse handed over: its result, the anchors of the items it began, and the names it read.
type Parsed = (PResult<()>, Vec<u32>, Option<Vec<NameSite>>);

impl Parser {
    fn new(
        toks: Vec<(Tok, Span)>,
        items: Vec<ItemNodes>,
        names: Option<Vec<NameSite>>,
        consts: HashSet<String>,
        imports: Vec<Use>,
    ) -> Parser {
        Parser {
            toks,
            pos: 0,
            prev_hi: 0,
            depth: 0,
            item: ItemId::FILE,
            anchor: 0,
            items,
            anchors: Vec::new(),
            unsafes: Vec::new(),
            names,
            consts,
            comptime: Vec::new(),
            imports,
            effect_at: HashMap::new(),
        }
    }
    /// Parses the file into `prog`, handing over the nodes, `unsafe` sites and names it read:
    /// the result, the anchors of the items it began, and the names.
    fn file(mut self, prog: &mut Program) -> Parsed {
        let r = self.program(prog);
        prog.items = self.items;
        prog.unsafes.append(&mut self.unsafes);
        (r, self.anchors, self.names)
    }
    fn peek(&self) -> &Tok {
        &self.toks[self.pos].0
    }
    fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].0
    }
    /// The current token's span, relative to the item being parsed.
    fn span(&self) -> Span {
        let s = self.toks[self.pos].1;
        Span {
            item: self.item,
            lo: s.lo - self.anchor,
            hi: s.hi - self.anchor,
            ..s
        }
    }
    /// `start` extended to the end of the last consumed token.
    fn close(&self, start: Span) -> Span {
        Span {
            hi: self.prev_hi.saturating_sub(self.anchor).max(start.lo),
            ..start
        }
    }
    /// Starts a top-level item at the current token: its spans count from here, and its nodes
    /// are numbered from 0.
    fn begin_item(&mut self) {
        self.item = ItemId(self.items.len() as u32);
        self.items.push(ItemNodes::default());
        self.anchor = self.toks[self.pos].1.lo;
        self.anchors.push(self.anchor);
    }
    /// Moves the current item's start to the current token, before any span of it is taken:
    /// what came before (an inline hint) is outside its text.
    fn reanchor(&mut self) {
        self.anchor = self.toks[self.pos].1.lo;
        *self.anchors.last_mut().expect("an item begun") = self.anchor;
    }
    fn bump(&mut self) {
        self.prev_hi = self.toks[self.pos].1.hi;
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
    }
    /// Consumes the current token and returns it by value; the parser never looks back at it.
    /// Whether the last consumed token is `)`: a type ending so is a parenthesised one, whose
    /// `fn` types' limit slots it closed.
    fn after_paren(&self) -> bool {
        self.pos > 0 && self.toks[self.pos - 1].0 == Tok::Sym(Sym::RParen)
    }
    fn take(&mut self) -> Tok {
        let t = std::mem::replace(&mut self.toks[self.pos].0, Tok::Eof);
        self.bump();
        t
    }
    fn err<T>(&self, msg: impl Into<String>) -> PResult<T> {
        fail(self.span(), msg)
    }
    fn expected<T>(&self, what: &str) -> PResult<T> {
        self.err(format!("expected {what}, found {}", self.peek()))
    }
    fn mk(&mut self, kind: ExprKind, span: Span) -> Expr {
        let n = &mut self.items[self.item.index()];
        let id = ExprId {
            item: self.item,
            local: n.exprs,
        };
        n.exprs += 1;
        Expr { kind, span, id }
    }
    fn block_id(&mut self) -> BlockId {
        let n = &mut self.items[self.item.index()];
        let id = BlockId {
            item: self.item,
            local: n.blocks,
        };
        n.blocks += 1;
        id
    }
    /// Enters one level of nesting; the caller undoes it with `self.depth -= 1`.
    fn descend(&mut self) -> PResult<()> {
        if self.depth >= MAX_NESTING {
            return self.err(format!("nesting too deep: more than {MAX_NESTING} levels"));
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
    fn is_sym(&self, s: Sym) -> bool {
        matches!(self.peek(), Tok::Sym(x) if *x == s)
    }
    /// Whether the token `n` ahead is a name, raw or bare.
    fn name_at(&self, n: usize) -> bool {
        self.peek_at(n).name().is_some()
    }
    /// Whether the current token is a raw identifier, which no word of the grammar matches.
    fn is_raw(&self) -> bool {
        matches!(self.peek(), Tok::Raw(_))
    }
    /// The current token's text if it is a bare identifier, else `""`.
    fn word(&self) -> &str {
        match self.peek() {
            Tok::Ident(x) => x,
            _ => "",
        }
    }
    fn is_kw(&self, k: &str) -> bool {
        self.word() == k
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
        self.eat(self.is_kw(k))
    }
    fn expect(&mut self, hit: bool, what: &str) -> PResult<()> {
        if self.eat(hit) {
            Ok(())
        } else {
            self.expected(&format!("`{what}`"))
        }
    }
    fn expect_sym(&mut self, s: Sym) -> PResult<()> {
        self.expect(self.is_sym(s), s.text())
    }
    fn expect_kw(&mut self, k: &str) -> PResult<()> {
        self.expect(self.is_kw(k), k)
    }
    fn ident(&mut self) -> PResult<String> {
        match self.peek() {
            Tok::Ident(s) if is_reserved(s) => {
                return self.err(format!(
                    "`{s}` is a keyword, not an identifier: write `{RAW}{s}` to name something so"
                ));
            }
            Tok::Ident(_) | Tok::Raw(_) => {}
            _ => return self.expected("identifier"),
        }
        let (Tok::Ident(s) | Tok::Raw(s)) = self.take() else {
            unreachable!("peeked an identifier")
        };
        Ok(s)
    }
    /// `ident`, recording where it was read as `role`.
    fn named(&mut self, role: NameRole) -> PResult<String> {
        let at = self.toks[self.pos].1;
        let s = self.ident()?;
        self.record(at, role);
        Ok(s)
    }
    /// Records the name at file-absolute span `at` as `role`, when the caller asked for names.
    fn record(&mut self, at: Span, role: NameRole) {
        if let Some(names) = &mut self.names {
            names.push(NameSite { span: at, role });
        }
    }
    /// The name a declaration (`what`) introduces, recorded as `role`.
    fn decl_name(&mut self, what: &str, role: NameRole) -> PResult<String> {
        let span = self.span();
        let name = self.named(role)?;
        let Some(reason) = reserved_decl_name(&name, what == "handler") else {
            return Ok(name);
        };
        let a = articled(what);
        fail(span, format!("`{name}` is {reason}; it cannot name {a}"))
    }

    /// `as N` after a struct's, enum's or variant's name: the name the program wrote, which
    /// reflection yields.
    fn shown_name(&mut self) -> PResult<Option<String>> {
        if !self.is_kw("as") {
            return Ok(None);
        }
        self.bump();
        self.ident().map(Some)
    }

    /// `open item, … close`.
    fn comma_list<T>(
        &mut self,
        open: Sym,
        close: Sym,
        mut item: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<T>> {
        self.expect_sym(open)?;
        let mut v = Vec::new();
        while !self.is_sym(close) {
            v.push(item(self)?);
            if !self.eat_sym(Sym::Comma) {
                break;
            }
        }
        self.expect_sym(close)?;
        Ok(v)
    }

    /// A `comma_list`, or nothing when `open` is absent.
    fn opt_list<T>(
        &mut self,
        open: Sym,
        close: Sym,
        item: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<T>> {
        if !self.is_sym(open) {
            return Ok(Vec::new());
        }
        self.comma_list(open, close, item)
    }

    /// An attribute name, rejected if `seen` already has it.
    fn attr(&mut self, what: &str, seen: &mut Vec<String>) -> PResult<(String, Span)> {
        if !matches!(self.peek(), Tok::Ident(_)) {
            return self.expected(&format!("{what} attribute or `{{`"));
        }
        let span = self.span();
        let a = self.ident()?;
        if seen.contains(&a) {
            return fail(span, format!("duplicate {what} attribute `{a}`"));
        }
        seen.push(a.clone());
        Ok((a, span))
    }
}

/// Parses `src` as source `file`, shown as `name`, and appends its items to `prog` and its text
/// and item anchors to `sm`, which then renders the spans of `prog` and of the error.
pub fn parse_into(
    prog: &mut Program,
    sm: &mut SourceMap,
    file: FileId,
    name: &str,
    src: &str,
) -> Result<(), ParseError> {
    parse_file(prog, sm, file, name, src, None, Vec::new()).map(drop)
}

/// `parse_into` for a Core W file whose `use` lines are `imports`, resolved (each name they
/// bind reads as the Core W name of the item it imports), also returning every name the parse
/// read, in source order, for `surface::core_nav`.
pub fn parse_core_into(
    prog: &mut Program,
    sm: &mut SourceMap,
    file: FileId,
    name: &str,
    src: &str,
    imports: Vec<Use>,
) -> Result<Vec<NameSite>, ParseError> {
    parse_file(prog, sm, file, name, src, Some(Vec::new()), imports).map(Option::unwrap_or_default)
}

/// `src` read as one whole Core W type, as a message quotes it; `None` where it is not one.
pub(crate) fn parse_ty_text(src: &str) -> Option<Ty> {
    let toks = lex(src, FileId::OUTSIDE).ok()?;
    let mut p = Parser::new(
        toks,
        vec![ItemNodes::default()],
        None,
        HashSet::new(),
        Vec::new(),
    );
    let ty = p.ty().ok()?;
    matches!(p.peek(), Tok::Eof).then_some(ty)
}

/// `src` read as a capability bound's row as the checker prints one (`{a, names any ground
/// {halt}}`, an interface's cause line); `None` where it is not one.
pub fn parse_row_text(src: &str) -> Option<Vec<BoundRowAtom>> {
    let toks = lex(src, FileId::OUTSIDE).ok()?;
    let mut p = Parser::new(
        toks,
        vec![ItemNodes::default()],
        None,
        HashSet::new(),
        Vec::new(),
    );
    let row = p
        .comma_list(Sym::LBrace, Sym::RBrace, Parser::row_atom)
        .ok()?;
    matches!(p.peek(), Tok::Eof).then_some(row)
}

/// The `use` lines heading Core W source `src` of `file`: the std items to load before its
/// items parse. An error after them is the full parse's to report.
pub fn parse_uses(file: FileId, src: &str) -> Result<Vec<Use>, ParseError> {
    if !src.contains("use") {
        return Ok(Vec::new());
    }
    let toks = lex(src, file)?;
    let mut p = Parser::new(
        toks,
        vec![ItemNodes::default()],
        None,
        HashSet::new(),
        Vec::new(),
    );
    let mut prog = Program::default();
    p.uses(&mut prog)?;
    Ok(prog.uses)
}

/// The names `toks` declares as `const` items: each `const NAME` where an item starts, so a use
/// before the declaration parses as a use of it. An item starts at the file's first token, and
/// outside every bracket after a `;`, an item's closing `}` (not a borrow's origins, `&{v}`), an
/// attribute and `pub`; a `const` elsewhere is a name (`fn() -> const`).
pub(super) fn const_names(toks: &[(Tok, Span)]) -> HashSet<String> {
    let mut out = HashSet::new();
    // Per open bracket, whether an item may start after its closer.
    let mut open: Vec<bool> = Vec::new();
    let mut starts = true;
    let mut before = [&Tok::Eof; 2];
    for (i, (t, _)) in toks.iter().enumerate() {
        starts = match t {
            Tok::Sym(Sym::LBrace) => {
                let amp = Tok::Sym(Sym::Amp);
                let origins = *before[1] == amp
                    || (*before[0] == amp && matches!(before[1], Tok::Ident(w) if w == "mut"));
                open.push(!origins);
                false
            }
            Tok::Sym(Sym::LBracket) => {
                open.push(*before[1] == Tok::Sym(Sym::Hash));
                false
            }
            Tok::Sym(Sym::LParen) => {
                open.push(false);
                false
            }
            Tok::Sym(Sym::RBrace | Sym::RBracket | Sym::RParen) => {
                open.pop().unwrap_or(false) && open.is_empty()
            }
            Tok::Sym(Sym::Semi) => open.is_empty(),
            Tok::Ident(w) if starts && w == "pub" => true,
            Tok::Ident(w) if starts && w == "const" => {
                if let Some((t, _)) = toks.get(i + 1)
                    && !matches!(t, Tok::Ident(n) if n == "fn")
                    && let Some(n) = t.name()
                {
                    out.insert(n.to_string());
                }
                false
            }
            _ => false,
        };
        before = [before[1], t];
    }
    out
}

pub(super) fn parse_file(
    prog: &mut Program,
    sm: &mut SourceMap,
    file: FileId,
    name: &str,
    src: &str,
    names: Option<Vec<NameSite>>,
    imports: Vec<Use>,
) -> Result<Option<Vec<NameSite>>, ParseError> {
    sm.add(file, name, src);
    let (r, anchors, names) = parse_items(prog, file, src, names, imports)?;
    sm.anchor_items(&anchors);
    r.map(|()| names)
}

/// Parses `src` as source `file` into `prog`, registering it nowhere: the anchors of the items
/// it began, which a `SourceMap` holding `src` takes next (`SourceMap::anchor_items`).
pub fn parse_anchored(prog: &mut Program, file: FileId, src: &str) -> Result<Vec<u32>, ParseError> {
    let (r, anchors, _) = parse_items(prog, file, src, None, Vec::new())?;
    r.map(|()| anchors)
}

/// The parse of `parse_file` without the `SourceMap`: a lex error, or the parse's result with
/// the anchors and names it read.
fn parse_items(
    prog: &mut Program,
    file: FileId,
    src: &str,
    names: Option<Vec<NameSite>>,
    imports: Vec<Use>,
) -> Result<Parsed, ParseError> {
    let mut items = std::mem::take(&mut prog.items);
    if items.is_empty() {
        items.push(ItemNodes::default());
    }
    let toks = lex(src, file)?;
    let consts = const_names(&toks);
    let parsed = Parser::new(toks, items, names, consts, imports).file(prog);
    derive_tables(prog);
    Ok(parsed)
}
