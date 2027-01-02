//! Core W printer: renders an AST as source that parses back to the same tree (modulo spans
//! and ids), in one canonical layout: 4-space indent, one statement per line. Messages and
//! interfaces quote parts of a tree through it too, each name spelled plainly there.

use std::collections::HashMap;
use std::fmt::{self, Write};
use std::ops::{Deref, DerefMut};

use crate::syntax::{
    Align, BinOp, Block, BoundDecl, CanonDecl, CapArg, CapParam, Clause, ConstDecl, ConstValue,
    Destr, Dispatch, EffectDecl, Ensure, EnumDecl, Expr, ExprKind, ExternDecl, ExternLink,
    FieldClause, FieldInit, FileId, FnDecl, Frozen, Guard, HandlerDecl, InlineHint, ItemRef,
    LimitItem, LoopDomain, MatchMode, Mutability, Name, Names, NewInit, OpDecl, Param, ParamSort,
    Policy, Program, RAW, Recv, ReflectQuery, Require, Span, Stmt, StructDecl, Ty, TypeBoundDecl,
    TypeParam, UseItem, char_literal, emit, number_end, raw_name_start, separate_comparisons,
    sigil_name_end, string_end, word_end, word_start,
};

const INDENT: &str = "    ";
/// A block with no statements prints on one line when its tail does and is at most this long.
const INLINE_MAX: usize = 60;

/// The text being printed.
struct Out {
    text: String,
    /// Whether it is source: a name its position would read as something else is written raw,
    /// `r#name`. Else it is a quotation, every name plain.
    source: bool,
    /// The `comptime` binders around the expression being printed, whose `.name` and `.index`
    /// are queries.
    comptime: Vec<String>,
}

impl Out {
    fn new(source: bool) -> Out {
        Out {
            text: String::new(),
            source,
            comptime: Vec::new(),
        }
    }

    fn put(&mut self, x: impl fmt::Display) {
        _ = match self.source {
            true => write!(self.text, "{x:#}"),
            false => write!(self.text, "{x}"),
        };
    }

    /// Writes the text from byte `start` on raw when it starts with the name `word`, which its
    /// place would take.
    fn raw_from(&mut self, start: usize, word: &str) {
        if self.source && starts_with_word(&self.text[start..], word) {
            self.text.insert_str(start, RAW);
        }
    }

    /// Runs `f` with `binder` a `comptime` binder in scope.
    fn binding(&mut self, binder: &str, f: impl FnOnce(&mut Out)) {
        self.comptime.push(binder.to_string());
        f(self);
        self.comptime.pop();
    }
}

impl Deref for Out {
    type Target = String;
    fn deref(&self) -> &String {
        &self.text
    }
}

impl DerefMut for Out {
    fn deref_mut(&mut self) -> &mut String {
        &mut self.text
    }
}

/// Writes each value in turn, as `Out::put`.
macro_rules! put {
    ($out:expr; $($x:expr),+ $(,)?) => {{ $($out.put(&$x);)+ }};
}

fn starts_with_word(text: &str, word: &str) -> bool {
    text.strip_prefix(word)
        .is_some_and(|r| !r.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_'))
}

fn item(out: &mut Out, i: ItemRef) {
    let start = out.len();
    match i {
        ItemRef::Effect(e) => effect(out, e),
        ItemRef::Limit(b) => limit_item(out, b),
        ItemRef::Struct(s) => struct_decl(out, s),
        ItemRef::Enum(e) => enum_decl(out, e),
        ItemRef::Fn(f) => fn_decl(out, f),
        ItemRef::Extern(x) => extern_decl(out, x),
        ItemRef::Handler(h) => handler(out, h),
        ItemRef::Const(c) => const_decl(out, c),
        ItemRef::Canon(c) => canon_decl(out, c),
    }
    if out.source {
        separate_comparisons(out, start);
    }
}

fn collect_items(prog: &Program, mut keep: impl FnMut(FileId) -> bool) -> Vec<ItemRef<'_>> {
    let mut items: Vec<ItemRef> = prog.items().filter(|i| keep(i.span().file)).collect();
    items.sort_by_key(|i| i.span());
    // Core W declares an effect's parents before it (`effect E : P + Q`); a surface program may
    // declare one later in its file, or in a later file. A well-formed program's inclusion has
    // no cycles; an ill-formed one's (two effects of one name) stops at the first effect the
    // chain moving to position `i` already passed through, which is left where it is.
    let mut i = 0;
    let mut chain: Vec<&str> = Vec::new();
    fn effect_name(it: ItemRef<'_>) -> Option<&str> {
        match it {
            ItemRef::Effect(e) => Some(&e.name),
            _ => None,
        }
    }
    // How many effects of each name follow position `i`: only a parent counted here is
    // searched for, so a program declaring each parent first is ordered in one pass.
    let mut after: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    for n in items.iter().skip(1).copied().filter_map(effect_name) {
        *after.entry(n).or_default() += 1;
    }
    while i < items.len() {
        let later_parent = match items[i] {
            ItemRef::Effect(EffectDecl { name, parents, .. }) => {
                let later = (parents.iter())
                    .filter(|p| !chain.contains(&p.name.as_str()))
                    .filter(|p| after.get(p.name.as_str()).is_some_and(|&n| n > 0))
                    .find_map(|p| {
                        (items[i + 1..].iter())
                            .position(|it| matches!(it, ItemRef::Effect(pe) if pe.name == p.name))
                    });
                if later.is_some() {
                    chain.push(name);
                }
                later
            }
            _ => None,
        };
        match later_parent {
            // The parent moves before its child, and is looked at next: its own parents may
            // follow.
            Some(j) => {
                let parent = items.remove(i + 1 + j);
                *after
                    .entry(effect_name(items[i]).expect("an effect"))
                    .or_default() += 1;
                *after
                    .get_mut(effect_name(parent).expect("an effect"))
                    .expect("counted") -= 1;
                items.insert(i, parent);
            }
            None => {
                chain.clear();
                i += 1;
                if let Some(n) = items.get(i).copied().and_then(effect_name) {
                    *after.get_mut(n).expect("counted") -= 1;
                }
            }
        }
    }
    items
}

fn print_items(items: &[ItemRef<'_>], out: &mut Out) {
    for (i, &it) in items.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        item(out, it);
        out.push('\n');
    }
}

/// The program's items outside the prelude (a `.w` file's, or every file a surface program
/// elaborates), in source order but each effect after its parent, as canonical Core W. A `.w`
/// file's `use` lines head it, and the std items they load are not printed. The modules every
/// surface program loads (`Program::implicit_files`) are printed only when the rest names one of
/// their items, so the text stays a program on its own.
pub fn program(prog: &Program) -> String {
    if prog.uses.is_empty() {
        let own = items_where(prog, |f| {
            f != FileId::Prelude && !prog.implicit_files.contains(&f)
        });
        let mut implicit = (prog.items())
            .filter(|i| prog.implicit_files.contains(&i.span().file))
            .filter_map(|i| i.name());
        if implicit.any(|n| names_word(&own, n)) {
            return items_where(prog, |f| f != FileId::Prelude);
        }
        return own;
    }
    let mut out = String::new();
    for u in &prog.uses {
        let path = |p: &[String]| {
            let names: Vec<String> = p.iter().map(|n| format!("{:#}", Name::plain(n))).collect();
            names.join("::")
        };
        let items: Vec<String> = (u.items.iter())
            .map(|i| match i.path.split_last() {
                Some((last, [])) if *last == i.name => binding_text(i),
                Some((last, init)) if *last == i.name => {
                    format!("{}::{}", path(init), binding_text(i))
                }
                _ => format!("{} as {}", path(&i.path), binding_text(i)),
            })
            .collect();
        _ = writeln!(out, "use {}::{{{}}};", path(&u.path), items.join(", "));
    }
    out.push('\n');
    // The file's items hold each import's Core W name; the text names it as the `use` binds.
    let bound: HashMap<&str, String> = (prog.uses.iter().flat_map(|u| &u.items))
        .map(|i| (i.core.as_str(), binding_text(i)))
        .collect();
    rename_words(&items_where(prog, |f| f == FileId::USER), &bound, &mut out);
    out
}

/// The items outside the prelude that `main` reaches, in `program`'s order: the least set
/// holding `main` and closed under the names an item's text writes, an enum by a variant's name
/// too, a `canon` once its effect and its `Self`'s type are in it, and a foreign effect's handlers
/// with it. A word counts wherever it
/// stands, so the set may hold an item no run enters and lacks none a reached one names. `None`
/// for a program with no `main`.
pub fn reached(prog: &Program) -> Option<String> {
    let items = collect_items(prog, |f| f != FileId::Prelude);
    let mut named: HashMap<&str, Vec<usize>> = HashMap::new();
    // What each effect brings unnamed: its `canon`s, with their `Self`'s name, among it.
    let mut canons: HashMap<&str, Vec<(usize, Option<&str>)>> = HashMap::new();
    for (i, it) in items.iter().enumerate() {
        if let ItemRef::Enum(e) = it {
            for v in &e.variants {
                named.entry(&v.name).or_default().push(i);
            }
        }
        if let ItemRef::Canon(c) = it {
            let head = match c.effect_args.first() {
                Some((Ty::Named(n, ..), _)) => Some(n.as_str()),
                _ => None,
            };
            canons.entry(&c.effect).or_default().push((i, head));
        }
        // The handlers of a foreign effect, which the root supplies and no item names.
        if let ItemRef::Handler(h) = it
            && h.foreign.is_some()
        {
            canons.entry(&h.effect).or_default().push((i, None));
        }
        if let Some(n) = it.name() {
            named.entry(n).or_default().push(i);
        }
    }
    let mut kept = vec![false; items.len()];
    let mut work = named.get("main")?.clone();
    while !work.is_empty() {
        while let Some(i) = work.pop() {
            if std::mem::replace(&mut kept[i], true) {
                continue;
            }
            let text = item_quoted(items[i]);
            let words = text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'));
            work.extend(words.filter_map(|w| named.get(w)).flatten());
        }
        for (e, cs) in &canons {
            let held = |n: &str| (named.get(n)).is_none_or(|is| is.iter().any(|&i| kept[i]));
            if held(e) {
                let served = cs
                    .iter()
                    .filter(|(i, head)| !kept[*i] && head.is_none_or(held));
                work.extend(served.map(|(i, _)| i));
            }
        }
    }
    let kept: Vec<ItemRef> = (items.into_iter().zip(kept))
        .filter_map(|(it, k)| k.then_some(it))
        .collect();
    let mut out = Out::new(true);
    print_items(&kept, &mut out);
    Some(out.text)
}

/// The name a `use` binds, as its line and each use of it write it.
fn binding_text(i: &UseItem) -> String {
    match i.raw {
        true => format!("{RAW}{}", i.name),
        false => i.name.clone(),
    }
}

/// `text`, canonical Core W, appended to `out` with each identifier `bound` maps renamed. A
/// literal (string, byte string, character, number with its suffix), a label and a hole are
/// copied as written: the lexer's scanners find where each ends, so no text inside one is read
/// as a name.
fn rename_words(text: &str, bound: &HashMap<&str, String>, out: &mut String) {
    let b = text.as_bytes();
    let (mut copied, mut i) = (0, 0);
    while i < b.len() {
        let c = b[i];
        i = if c == b'"' || (c == b'b' && b.get(i + 1) == Some(&b'"')) {
            let open = i + usize::from(c == b'b');
            string_end(b, open).map_or(b.len(), |close| close + 1)
        } else if word_start(c) {
            let name = raw_name_start(b, i).unwrap_or(i);
            let end = word_end(b, name);
            if let Some(name) = bound.get(&text[name..end]) {
                out.push_str(&text[copied..i]);
                out.push_str(name);
                copied = end;
            }
            end
        } else if c.is_ascii_digit() {
            number_end(b, i).1
        } else if c == b'\'' {
            match char_literal(text, i) {
                Some(Ok((_, end))) => end,
                _ => sigil_name_end(b, i).unwrap_or(i + 1),
            }
        } else if c == b'?' {
            sigil_name_end(b, i).unwrap_or(i + 1)
        } else {
            i + 1
        };
    }
    out.push_str(&text[copied..]);
}

/// Whether `text` holds `word` as a whole identifier.
fn names_word(text: &str, word: &str) -> bool {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    text.match_indices(word)
        .any(|(at, _)| !text[..at].ends_with(ident) && !text[at + word.len()..].starts_with(ident))
}

/// The prelude's items, in source order, as canonical Core W.
pub fn prelude(prog: &Program) -> String {
    items_where(prog, |f| f == FileId::Prelude)
}

fn items_where(prog: &Program, keep: impl FnMut(FileId) -> bool) -> String {
    let items = collect_items(prog, keep);
    let mut out = Out::new(true);
    print_items(&items, &mut out);
    out.text
}

/// One item as canonical Core W: its text in `program`, so equal for two items that differ only
/// in layout, comments and spans.
pub fn item_text(i: ItemRef) -> String {
    let mut out = Out::new(true);
    item(&mut out, i);
    out.text
}

/// One item as a message quotes it: `item_text` with every name plain, for a reader of its words.
pub fn item_quoted(i: ItemRef) -> String {
    let mut out = Out::new(false);
    item(&mut out, i);
    out.text
}

/// `item_text` without its inline hints: what the checker and the interpreter read of it.
pub fn item_text_unhinted(i: ItemRef) -> String {
    unhinted(item_text(i))
}

/// An item's text without its inline hints: a hint prints as a line of its own, and no other
/// line is one (a string literal's newline prints as `\n`).
pub fn unhinted(text: String) -> String {
    let hint = |l: &str| {
        let l = l.trim();
        InlineHint::ALL.iter().any(|h| {
            l.strip_prefix("#[")
                .and_then(|l| l.strip_suffix(']'))
                .is_some_and(|n| n == h.name())
        })
    };
    if !text.lines().any(hint) {
        return text;
    }
    text.split_inclusive('\n').filter(|l| !hint(l)).collect()
}

/// An entry fact as a message or an interface quotes it (`i + 1 <= v.len`).
pub fn require_text(r: &Require) -> String {
    let mut out = Out::new(false);
    require(&mut out, r);
    out.text
}

/// A result fact as a message or an interface quotes it (`Ok(n) => n <= b.len`).
pub fn ensure_text(e: &Ensure) -> String {
    let mut out = Out::new(false);
    ensure(&mut out, e);
    out.text
}

/// `e` as a message quotes it: a full expression (the operand of `let x = …`), its blocks
/// indented from column 0.
pub fn expr(e: &Expr) -> String {
    let mut out = Out::new(false);
    expr_at(&mut out, e, 0, Prec::Guard);
    out.text
}

/// `<T: bounds, …>` as an interface quotes it, or empty when `tps` is empty.
pub fn tparams(tps: &[TypeParam]) -> String {
    let mut out = Out::new(false);
    type_params(&mut out, tps);
    out.text
}

// ---------------------------------------------------------------- items

fn limit_item(out: &mut Out, b: &LimitItem) {
    put!(out; "limit ", Name::bound(&b.name), " = ", b.expr, ";");
}

fn effect(out: &mut Out, e: &EffectDecl) {
    effect_head(out, e, None);
    let own = e.own_ops();
    for o in own {
        _ = write!(out, "\n{INDENT}");
        op(out, o);
    }
    close_brace(out, !own.is_empty());
}

/// Effect `e`'s declaration as `weir elaborate` prints it, with the ops it includes from its
/// parents (`effect E : P + Q`) first, each marked `// from P` by the parent it came with:
/// every op a capability of `e` has, with its kind and signature, and its surface `default`
/// (surface.md §3), which Core W has no form for. The LSP's hover on an effect's name shows it.
pub fn effect_decl(e: &EffectDecl, default: Option<&BoundDecl>) -> String {
    let mut out = Out::new(false);
    effect_head(&mut out, e, default);
    let from = (e.parents.iter()).flat_map(|p| std::iter::repeat_n(Some(&p.name), p.ops));
    for (o, p) in e.ops.iter().zip(from.chain(std::iter::repeat(None))) {
        _ = write!(out, "\n{INDENT}");
        op(&mut out, o);
        if let Some(p) = p {
            _ = write!(out, " // from {p}");
        }
    }
    close_brace(&mut out, !e.ops.is_empty());
    out.text
}

/// `effect E<…> : P + Q [default …] {`.
fn effect_head(out: &mut Out, e: &EffectDecl, default: Option<&BoundDecl>) {
    put!(out; "effect ", Name::plain(&e.name));
    type_params(out, &e.tparams);
    for (i, p) in e.parents.iter().enumerate() {
        put!(out; if i == 0 { " : " } else { " + " }, Name::plain(&p.name));
    }
    if let Some(d) = default {
        put!(out; " default", d);
    }
    out.push_str(" {");
}

fn op(out: &mut Out, op: &OpDecl) {
    put!(out; op.kind, " op ", Name::plain(&op.name));
    params(out, &op.params);
    put!(out; " -> ", op.ret);
    if let Some(row) = &op.row {
        out.push_str(" row ");
        list(out, "{", row, "}", |out, (c, _)| out.put(Name::plain(c)));
    }
    if op.terminates {
        out.push_str(" terminates");
    }
    fact_clause(out, "ensures", &op.ensures, ensure);
    out.push(';');
}

fn canon_decl(out: &mut Out, c: &CanonDecl) {
    out.push_str("canon");
    type_params(out, &c.tparams);
    put!(out; " ", Name::plain(&c.effect));
    type_args(out, &c.effect_args);
    put!(out; " = ", Name::plain(&c.handler));
    type_args(out, &c.targs);
    if !c.overrides.is_empty() {
        list(out, " { ", &c.overrides, " }", |out, o| {
            put!(out; Name::plain(&o.provided), " = ", Name::plain(&o.by));
        });
    }
    out.push(';');
}

fn struct_decl(out: &mut Out, s: &StructDecl) {
    if let Some(g) = &s.on_abort {
        put!(out; "#[on_abort = ", Name::plain(g), "]\n");
    }
    put!(out; exported(s.exported), "struct ", Name::plain(&s.name));
    shown(out, s.shown.as_deref());
    type_params(out, &s.tparams);
    _ = write!(out, ": {}", s.destr);
    shape_attrs(out, s.fix, s.affine, s.copy);
    align_attr(out, s.align);
    if let Some(ps) = &s.unsafe_portable {
        out.push_str(" unsafe portable");
        if !ps.is_empty() {
            put!(out; "(", Names(ps), ")");
        }
    }
    if !s.invariant.is_empty() {
        out.push_str(" invariant");
        list(out, " ", &s.invariant, "", require);
    }
    out.push_str(" {");
    for f in &s.fields {
        _ = write!(out, "\n{INDENT}");
        param(out, f, &[]);
        out.push(',');
    }
    close_brace(out, !s.fields.is_empty());
    if let Some(d) = &s.drop {
        out.push_str(" drop");
        cap_params(out, &d.caps);
        out.push(' ');
        block(out, &d.body, 0);
    }
}

fn enum_decl(out: &mut Out, e: &EnumDecl) {
    put!(out; exported(e.exported), "enum ", Name::plain(&e.name));
    shown(out, e.shown.as_deref());
    type_params(out, &e.tparams);
    _ = write!(out, ": {}", e.destr);
    shape_attrs(out, e.fix, e.affine, e.copy);
    align_attr(out, e.align);
    out.push_str(" {");
    for v in &e.variants {
        _ = write!(out, "\n{INDENT}");
        out.put(Name::plain(&v.name));
        shown(out, v.shown.as_deref());
        if !v.fields.is_empty() {
            let mut names = v.names.iter();
            list(out, "(", &v.fields, ")", |out, (t, _)| {
                if let Some(n) = names.next() {
                    put!(out; Name::plain(n), ": ");
                }
                out.put(t);
            });
        }
        out.push(',');
    }
    close_brace(out, !e.variants.is_empty());
}

/// ` as N`: the name the program wrote, when elaboration renamed the item.
fn shown(out: &mut Out, n: Option<&str>) {
    if let Some(n) = n {
        put!(out; " as ", Name::plain(n));
    }
}

fn align_attr(out: &mut String, a: Option<Align>) {
    if let Some(a) = a {
        _ = write!(out, " align({})", a.n);
    }
}

/// An inline hint's attribute on its own line, then `indent`, where the item or clause it marks
/// begins; nothing when there is none.
pub fn inline_hint(out: &mut String, hint: Option<InlineHint>, indent: &str) {
    if let Some(h) = hint {
        _ = write!(out, "#[{}]\n{indent}", h.name());
    }
}

fn fn_decl(out: &mut Out, f: &FnDecl) {
    if f.test {
        out.push_str("#[test]\n");
    }
    inline_hint(out, f.inline, "");
    let public = if f.public { "pub " } else { "" };
    let promised = if f.is_unsafe { "unsafe " } else { "" };
    let exported = if f.export.is_some() {
        "export \"C\" "
    } else {
        ""
    };
    put!(out; public, f.evaluable.prefix(), promised, exported, "fn ", Name::plain(&f.name));
    type_params(out, &f.tparams);
    cap_params(out, &f.caps);
    list(out, "(", &f.params, ")", fn_param);
    put!(out; " -> ", ret_with_limit(&f.ret, f.limit.as_ref()));
    fact_clause(out, "requires", &f.requires, require);
    fact_clause(out, "ensures", &f.ensures, ensure);
    if let Some(sym) = f.export.as_ref().filter(|sym| **sym != f.name) {
        _ = write!(out, " link \"{}\"", crate::syntax::encode_str(sym));
    }
    out.push(' ');
    block(out, &f.body, 0);
}

/// An item's return type and its limit, `T within B`: a return type ending in a `fn` type is
/// parenthesised when the item has a limit, since a `within` after it would be that type's.
pub fn ret_with_limit<B: fmt::Display>(ret: &Ty, limit: Option<&B>) -> impl fmt::Display {
    fmt::from_fn(move |f| match limit {
        Some(b) if ret.ends_in_fn() => emit!(f; "(", ret, ") within ", b),
        Some(b) => emit!(f; ret, " within ", b),
        None => emit!(f; ret),
    })
}

fn const_decl(out: &mut Out, c: &ConstDecl) {
    let public = if c.public { "pub " } else { "" };
    // `const fn` starts a function.
    let name = Name::beside(&c.name, &["fn"]);
    put!(out; public, "const ", name, ": ", c.ty, " = ");
    // An initialiser is a body with only a tail; one an edit gave statements prints as a block
    // expression.
    if !c.body.stmts.is_empty() {
        block(out, &c.body, 0);
    } else if let Some(t) = &c.body.tail {
        expr_at(out, t, 0, Prec::Guard);
    }
    out.push(';');
}

/// A `const`'s value as `weir interface` shows it (`pub const N: usize = 1024`): literals,
/// byte strings, array literals, struct literals with their field names, variants with their
/// payloads.
pub fn const_value(prog: &Program, v: &ConstValue) -> String {
    fn go(prog: &Program, ty: &Ty, v: &Frozen, out: &mut String) {
        match v {
            Frozen::Unit => out.push_str("()"),
            Frozen::Bool(b) => _ = write!(out, "{b}"),
            Frozen::Char(c) => _ = write!(out, "'{}'", crate::syntax::encode_char(*c)),
            Frozen::Int(n) => _ = write!(out, "{n}"),
            Frozen::Float(b) => match ty {
                Ty::Float(ft) => out.push_str(&crate::float::display(*ft, *b)),
                _ => out.push_str("{?}"),
            },
            Frozen::Str(s) => _ = write!(out, "\"{}\"", crate::syntax::encode_str(s)),
            Frozen::Bytes(b) => {
                out.push('[');
                for (i, x) in b.iter().enumerate() {
                    let sep = if i > 0 { ", " } else { "" };
                    _ = write!(out, "{sep}{x}");
                }
                out.push(']');
            }
            Frozen::View(b) => _ = write!(out, "b\"{}\"", crate::syntax::encode_bytes(b)),
            Frozen::Array(vs) => {
                let ety = match ty {
                    Ty::Array(_, t) => (**t).clone(),
                    _ => Ty::Error,
                };
                out.push('[');
                for (i, v) in vs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    go(prog, &ety, v, out);
                }
                out.push(']');
            }
            Frozen::Struct(fs) => {
                let Ty::Named(n, _, targs) = ty else {
                    out.push_str("{?}");
                    return;
                };
                let decl = prog.structs.iter().find(|s| s.name == *n);
                let sub = decl.map(|d| crate::syntax::subst_for(&d.tparams, targs));
                _ = write!(out, "{} {{ ", n.as_str());
                for (i, f) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let field = decl.and_then(|d| d.fields.get(i));
                    let fty =
                        (field.zip(sub.as_ref())).map_or(Ty::Error, |(p, s)| p.ty.subst_ty(s));
                    _ = write!(out, "{}: ", field.map_or("?", |p| p.name.as_str()));
                    go(prog, &fty, f, out);
                }
                out.push_str(" }");
            }
            Frozen::Variant(name, ps) => {
                out.push_str(name);
                if ps.is_empty() {
                    return;
                }
                let Ty::Named(n, _, targs) = ty else {
                    return;
                };
                let decl = prog.enums.iter().find(|e| e.name == *n);
                let var = decl.and_then(|e| e.variants.iter().find(|v| v.name == *name));
                let sub = decl.map(|d| crate::syntax::subst_for(&d.tparams, targs));
                out.push('(');
                for (i, p) in ps.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let pty = (var.and_then(|v| v.fields.get(i)).zip(sub.as_ref()))
                        .map_or(Ty::Error, |((t, _), s)| t.subst_ty(s));
                    go(prog, &pty, p, out);
                }
                out.push(')');
            }
        }
    }
    let mut out = String::new();
    go(prog, &v.ty, &v.value, &mut out);
    out
}

fn require(out: &mut Out, r: &Require) {
    put!(out; r.lhs, " ", r.op.symbol(), " ", r.rhs);
}

fn ensure(out: &mut Out, e: &Ensure) {
    if let Some(g) = &e.guard {
        put!(out; Name::plain(&g.variant), "(", Name::plain(&g.binder), ") => ");
    }
    require(out, &e.fact);
}

/// ` kw A, B, …`, or nothing when there is no fact.
fn fact_clause<T>(out: &mut Out, kw: &str, facts: &[T], fact: impl FnMut(&mut Out, &T)) {
    if !facts.is_empty() {
        put!(out; " ", kw);
        list(out, " ", facts, "", fact);
    }
}

/// What an item of C's starts with.
fn exported(is: bool) -> &'static str {
    if is { "export \"C\" " } else { "" }
}

/// A struct's or enum's ` fix affine copy` attributes, those it has.
fn shape_attrs(out: &mut String, fix: bool, affine: bool, copy: bool) {
    let attrs = [(fix, " fix"), (affine, " affine"), (copy, " copy")];
    out.extend(attrs.into_iter().filter_map(|(on, w)| on.then_some(w)));
}

fn extern_decl(out: &mut Out, x: &ExternDecl) {
    if let Some((s, ty)) = x.as_static() {
        let external = if s.external { "extern " } else { "" };
        let thread = if s.thread { "thread " } else { "" };
        put!(out; external, "static ", thread, Name::plain(&x.name), ": ", ty);
        if let Some(sym) = &s.sym {
            _ = write!(out, " link \"{}\"", crate::syntax::encode_str(sym));
        }
        out.push(';');
        return;
    }
    put!(out; "extern \"", x.abi.name(), "\" fn ", Name::plain(&x.name));
    params(out, &x.params);
    put!(out; " -> ", x.ret);
    if let Some(row) = &x.row {
        put!(out; " with {", Names(row), "}");
    }
    match &x.link {
        Some(ExternLink::Symbol(sym)) => {
            _ = write!(out, " link \"{}\"", crate::syntax::encode_str(sym))
        }
        Some(ExternLink::Pointer(p)) => put!(out; " link *", Name::plain(p)),
        Some(ExternLink::Static(_)) | None => {}
    }
    match &x.body {
        Some(b) => {
            out.push(' ');
            block(out, b, 0);
        }
        None => out.push(';'),
    }
}

fn handler(out: &mut Out, h: &HandlerDecl) {
    put!(out; "handler ", Name::plain(&h.name));
    type_params(out, &h.tparams);
    cap_params(out, &h.caps);
    if !h.fields.is_empty() {
        list(out, "(", &h.fields, ")", |out, p| param(out, p, &["mut"]));
    }
    put!(out; " for ", Name::plain(&h.effect));
    type_args(out, &h.effect_args);
    let a = &h.attrs;
    let attrs = [
        (a.recv == Recv::Shared, " shared"),
        (a.policy == Policy::Strict, " strict"),
        (a.dispatch == Dispatch::Cross, " cross"),
        (a.fix, " fix"),
    ];
    out.extend(attrs.into_iter().filter_map(|(on, w)| on.then_some(w)));
    // The parser has no `linear` handler attribute; printing one makes the gap visible.
    if a.destr != Destr::Forget {
        _ = write!(out, " {}", a.destr);
    }
    if let Some(c) = &a.region_from {
        put!(out; " region ", Name::plain(c));
    }
    if let Some(f) = h.foreign {
        _ = write!(out, " {}", f.keyword());
    }
    out.push_str(" {");
    for c in &h.clauses {
        _ = write!(out, "\n{INDENT}");
        clause(out, c);
    }
    if let Some(b) = &h.finally {
        _ = write!(out, "\n{INDENT}");
        out.push_str("finally");
        if let Some(c) = &h.finally_cap {
            put!(out; "[", Name::plain(c), "]");
        }
        out.push(' ');
        block(out, b, 1);
    }
    close_brace(out, !h.clauses.is_empty() || h.finally.is_some());
}

/// The `}` of an item body, on its own line when the body has members.
fn close_brace(out: &mut String, members: bool) {
    out.push_str(if members { "\n}" } else { "}" });
}

fn clause(out: &mut Out, c: &Clause) {
    inline_hint(out, c.inline, INDENT);
    put!(out; c.kind, " ", Name::plain(&c.op));
    params(out, &c.params);
    if let Some(k) = &c.cont {
        put!(out; " cont ", Name::plain(k));
    }
    out.push(' ');
    block(out, &c.body, 1);
}

/// A parameter's type as written: `&out T` included.
pub fn param_ty(p: &Param) -> impl fmt::Display + '_ {
    fmt::from_fn(move |f| match &p.ty {
        Ty::Borrow(Mutability::Mut, t, None) if p.out => emit!(f; "&out ", t),
        t => emit!(f; t),
    })
}

/// A parameter or a field, where `words` start something else than its name.
fn param(out: &mut Out, p: &Param, words: &[&str]) {
    let mutable = if p.mutable { "mut " } else { "" };
    put!(out; mutable, Name::beside(&p.name, words), ": ");
    match (p.held, &p.group) {
        (true, Some(g)) => put!(out; "held(", Name::plain(g), ") "),
        (true, None) => out.push_str("held "),
        (false, _) => {}
    }
    if p.keep {
        out.push_str("keep ");
    }
    out.put(param_ty(p));
}

/// A `fn` item's parameter, where `&out T` is an out-parameter and no borrow of a type `out`.
fn fn_param(out: &mut Out, p: &Param) {
    match &p.ty {
        Ty::Borrow(Mutability::Shared, t, None) if t.is_named("out") => {
            put!(out; Name::plain(&p.name), ": &");
            let start = out.len();
            out.put(t);
            out.raw_from(start, "out");
        }
        _ => param(out, p, &[]),
    }
}

fn params(out: &mut Out, ps: &[Param]) {
    list(out, "(", ps, ")", |out, p| param(out, p, &[]));
}

fn cap_params(out: &mut Out, cs: &[CapParam]) {
    if !cs.is_empty() {
        list(out, "[", cs, "]", |out, c| out.put(c));
    }
}

/// `[c, …]`; nothing when empty unless `always` (where `[]` and no list differ).
fn cap_args(out: &mut Out, cs: &[CapArg], always: bool) {
    if always || !cs.is_empty() {
        list(out, "[", cs, "]", |out, c| out.put(c));
    }
}

fn type_params(out: &mut Out, tps: &[TypeParam]) {
    if !tps.is_empty() {
        list(out, "<", tps, ">", type_param);
    }
}

fn type_param(out: &mut Out, tp: &TypeParam) {
    out.put(Name::plain(&tp.name));
    let b: &TypeBoundDecl = &tp.bound;
    if b.sort == ParamSort::Region {
        out.push_str(": ");
        out.push_str("region");
        return;
    }
    if b.writes_type_bounds() {
        out.push_str(": ");
        {
            let mut first = true;
            let mut sep = |out: &mut String| {
                if !first {
                    out.push(' ');
                }
                first = false;
            };
            if let Some(d) = b.destr {
                sep(out);
                _ = write!(out, "{d}");
            }
            let flags = [
                (b.copy, "copy"),
                (b.portable, "portable"),
                (b.fix, "fix"),
                (b.owned, "owned"),
            ];
            for (on, w) in flags {
                if on {
                    sep(out);
                    out.push_str(w);
                }
            }
            if let Some(ds) = &b.drops {
                sep(out);
                out.push_str("drops ");
                list(out, "{", ds, "}", |out, (c, _)| out.put(Name::plain(c)));
            }
            if let Some(r) = &b.reflect {
                sep(out);
                out.push_str("reflect");
                if r.structs_only {
                    out.push_str(" struct");
                }
                if !r.traits.is_empty() {
                    list(out, "(", &r.traits, ")", |out, (c, _)| {
                        out.put(Name::plain(c));
                    });
                }
            }
            if !b.canon.is_empty() {
                sep(out);
                out.push_str("canon");
                list(out, "(", &b.canon, ")", |out, c| {
                    out.put(Name::plain(&c.effect));
                    type_args(out, &c.args);
                });
            }
        };
    }
    if let Some((dflt, _)) = &tp.default {
        put!(out; " = ", dflt);
    }
}

/// The name `n` a struct literal starts with, before its type arguments or its `{`.
fn literal_head<'a, T>(n: &'a str, targs: &[T]) -> Name<'a> {
    Name::head(n, Some(if targs.is_empty() { '{' } else { '<' }))
}

fn type_args(out: &mut Out, ts: &[(Ty, Span)]) {
    if !ts.is_empty() {
        list(out, "<", ts, ">", |out, (t, _)| out.put(t));
    }
}

/// `open x, … close`.
fn list<T>(out: &mut Out, open: &str, xs: &[T], close: &str, mut f: impl FnMut(&mut Out, &T)) {
    out.push_str(open);
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        f(out, x);
    }
    out.push_str(close);
}
// ---------------------------------------------------------------- blocks and expressions

/// Grammar levels, loosest first (docs/syntax.md): an operand printed where a tighter level is
/// required gets parentheses.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    /// An assignment: only a statement or a block's tail.
    Assign,
    /// `expr`: a `cmp` with `on_abort` guards.
    Guard,
    Cmp,
    Add,
    Mul,
    /// `&e`, `&mut e`, `*e`.
    Prefix,
    /// A primary with `.field`s.
    Postfix,
    Primary,
}

fn prec(e: &Expr) -> Prec {
    match &e.kind {
        ExprKind::Assign(..) => Prec::Assign,
        ExprKind::OnAbort(..)
        | ExprKind::Return(_)
        | ExprKind::Break(..)
        | ExprKind::Continue(_) => Prec::Guard,
        // The written type extends to the right, as a `return`'s operand does.
        ExprKind::Hole(_, Some(_)) => Prec::Guard,
        // A `{` after `new[c] V` would read as its fields: an `if` condition or `match`
        // scrutinee takes it in parentheses.
        ExprKind::New {
            init: NewInit::Variant(None),
            ..
        } => Prec::Guard,
        ExprKind::Binary(BinOp::WrapAdd | BinOp::WrapSub, ..) => Prec::Add,
        ExprKind::Binary(BinOp::WrapMul, ..) => Prec::Mul,
        ExprKind::Binary(..) => Prec::Cmp,
        ExprKind::Borrow(..) | ExprKind::Deref(..) => Prec::Prefix,
        ExprKind::Field(..) | ExprKind::ReflectField(..) => Prec::Postfix,
        ExprKind::New { .. }
        | ExprKind::Hole(_, None)
        | ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::IntLit(..)
        | ExprKind::FloatLit(..)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Var(_)
        | ExprKind::Const(..)
        | ExprKind::Uninit
        | ExprKind::StructLit(..)
        | ExprKind::ArrayLit(_)
        | ExprKind::Call { .. }
        | ExprKind::Perform { .. }
        | ExprKind::If(..)
        | ExprKind::With { .. }
        | ExprKind::Activate { .. }
        | ExprKind::Discard(_)
        | ExprKind::Forget(_)
        | ExprKind::Destroy { .. }
        | ExprKind::Event(_)
        | ExprKind::Loop(..)
        | ExprKind::For { .. }
        | ExprKind::Block(_)
        | ExprKind::Shield(_)
        | ExprKind::Within(..)
        | ExprKind::Unsafe(_)
        | ExprKind::Closure { .. }
        | ExprKind::Dyn { .. }
        | ExprKind::Resume(..)
        | ExprKind::Cancel(_)
        | ExprKind::Abort(_)
        | ExprKind::Par { .. }
        | ExprKind::WithCanon { .. }
        | ExprKind::FieldLoop { .. }
        | ExprKind::Reflect(_)
        | ExprKind::VariantMatch { .. }
        | ExprKind::ReflectLit { .. }
        | ExprKind::ReflectMatch { .. }
        | ExprKind::Match { .. } => Prec::Primary,
    }
}

fn newline(out: &mut String, indent: usize) {
    out.push('\n');
    (0..indent).for_each(|_| out.push_str(INDENT));
}

/// `{ … }` with the opening brace at the cursor and the closing one at `indent`.
fn block(out: &mut Out, b: &Block, indent: usize) {
    if b.stmts.is_empty() {
        let Some(t) = &b.tail else {
            out.push('{');
            out.push('}');
            return;
        };
        // The tail is written in place as if it took lines of its own, and moved inline when
        // it is short and takes one: a nest of blocks is never copied once per level.
        let open = out.len();
        out.push('{');
        newline(out, indent + 1);
        let start = out.len();
        statement(out, t, indent + 1);
        if out.len() - start <= INLINE_MAX && !out[start..].contains('\n') {
            let tail = out.split_off(start);
            out.truncate(open);
            out.push_str("{ ");
            out.push_str(&tail);
            out.push(' ');
            out.push('}');
        } else {
            newline(out, indent);
            out.push('}');
        }
        return;
    }
    out.push('{');
    for s in &b.stmts {
        newline(out, indent + 1);
        match s {
            Stmt::Let { name, ty, init, .. } => {
                put!(out; "let ", Name::plain(name));
                if let Some(t) = ty {
                    put!(out; ": ", t);
                }
                out.push_str(" = ");
                expr_at(out, init, indent + 1, Prec::Guard);
                out.push(';');
            }
            Stmt::Expr(e) => {
                statement(out, e, indent + 1);
                out.push(';');
            }
        }
    }
    if let Some(t) = &b.tail {
        newline(out, indent + 1);
        statement(out, t, indent + 1);
    }
    newline(out, indent);
    out.push('}');
}

/// `e` as a statement or a block's tail, where `let` starts a binding.
fn statement(out: &mut Out, e: &Expr, indent: usize) {
    let start = out.len();
    expr_at(out, e, indent, Prec::Assign);
    out.raw_from(start, "let");
}

/// ` e` after `return` or `break`, where `on_abort` guards an exit with no operand.
fn exit_operand(out: &mut Out, e: &Expr, indent: usize) {
    out.push(' ');
    let start = out.len();
    expr_at(out, e, indent, Prec::Guard);
    out.raw_from(start, "on_abort");
}

/// `e` where the grammar admits level `min` or tighter, parenthesised otherwise.
fn expr_at(out: &mut Out, e: &Expr, indent: usize, min: Prec) {
    if prec(e) < min {
        out.push('(');
        expr_inner(out, e, indent);
        out.push(')');
    } else {
        expr_inner(out, e, indent);
    }
}

fn args(out: &mut Out, es: &[Expr], indent: usize) {
    list(out, "(", es, ")", |out, e| {
        expr_at(out, e, indent, Prec::Guard)
    });
}

fn field_inits(out: &mut Out, fs: &[FieldInit], indent: usize) {
    if fs.is_empty() {
        out.push_str("{}");
        return;
    }
    list(out, "{ ", fs, " }", |out, f| {
        put!(out; Name::plain(&f.name), ": ");
        expr_at(out, &f.value, indent, Prec::Guard);
    });
}

fn expr_inner(out: &mut Out, e: &Expr, indent: usize) {
    // An uppercase name before `{` would start a struct literal (an `if` condition).
    if let ExprKind::Var(v) = &e.kind
        && v.starts_with(|c: char| c.is_ascii_uppercase())
    {
        out.push('(');
        out.push_str(v);
        out.push(')');
        return;
    }
    match &e.kind {
        ExprKind::Unit => out.push_str("()"),
        ExprKind::Uninit => out.push_str("uninit"),
        ExprKind::Int(n) => _ = write!(out, "{n}"),
        ExprKind::IntLit(n, Some(t)) => _ = write!(out, "{n}{t}"),
        ExprKind::IntLit(n, None) => _ = write!(out, "{n}"),
        ExprKind::FloatLit(s, t) => {
            out.push_str(s);
            match t {
                Some(t) => out.push_str(t.name()),
                // Digits alone would read back as an integer.
                None if s.bytes().all(|b| b.is_ascii_digit()) => out.push_str(".0"),
                None => {}
            }
        }
        ExprKind::Bool(b) => _ = write!(out, "{b}"),
        ExprKind::Char(c) => _ = write!(out, "'{}'", crate::syntax::encode_char(*c)),
        ExprKind::Str(s) => _ = write!(out, "\"{}\"", crate::syntax::encode_str(s)),
        ExprKind::ByteStr(b) => _ = write!(out, "b\"{}\"", crate::syntax::encode_bytes(b)),
        ExprKind::Var(v) | ExprKind::Const(v, _) => out.put(Name::head(v, None)),
        ExprKind::Hole(h, ty) => {
            _ = write!(out, "?{h}");
            if let Some((t, _)) = ty {
                put!(out; ": ", t);
            }
        }
        ExprKind::StructLit(n, targs, fs) => {
            out.put(literal_head(n, targs));
            type_args(out, targs);
            out.push(' ');
            field_inits(out, fs, indent);
        }
        ExprKind::New {
            cap,
            name,
            targs,
            init,
        } => {
            put!(out; "new[", cap, "] ");
            if let NewInit::Value(x) = init {
                out.push('(');
                expr_at(out, x, indent, Prec::Guard);
                out.push(')');
            } else {
                out.put(Name::plain(name));
                type_args(out, targs);
            }
            match init {
                NewInit::Struct(fs) => {
                    out.push(' ');
                    field_inits(out, fs, indent);
                }
                NewInit::Variant(Some(es)) => args(out, es, indent),
                NewInit::Variant(None) | NewInit::Value(_) => {}
            }
        }
        ExprKind::Field(b, f) => {
            expr_at(out, b, indent, Prec::Postfix);
            // `b.name` and `b.index` of a `comptime` binder are queries.
            let query = matches!(&b.kind, ExprKind::Var(v) if out.comptime.contains(v));
            let words: &[&str] = if query { &["name", "index"] } else { &[] };
            put!(out; ".", Name::beside(f, words));
        }
        ExprKind::Borrow(m, x) => borrowed_operand(out, x, indent, Prec::Prefix, *m),
        ExprKind::Deref(x, caps) => {
            out.push('*');
            if !caps.is_empty() {
                cap_args(out, caps, false);
                out.push(' ');
            }
            // `*[…]` would read as the capability list of `*[pa] g`, also before `.f`.
            let start = out.len();
            expr_at(out, x, indent, Prec::Prefix);
            paren_from(out, start, caps.is_empty() && out[start..].starts_with('['));
        }
        ExprKind::Assign(l, r) => {
            let lmin = if matches!(
                l.kind,
                ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_)
            ) {
                Prec::Cmp
            } else {
                Prec::Guard
            };
            expr_at(out, l, indent, lmin);
            out.push_str(" = ");
            expr_at(out, r, indent, Prec::Guard);
        }
        ExprKind::Call {
            callee,
            targs,
            caps,
            args: es,
        } => {
            let next = match (targs.is_empty(), caps.is_empty()) {
                (false, _) => '<',
                (true, false) => '[',
                (true, true) => '(',
            };
            out.put(Name::head(callee, Some(next)));
            type_args(out, targs);
            cap_args(out, caps, false);
            args(out, es, indent);
        }
        ExprKind::ArrayLit(es) => {
            list(out, "[", es, "]", |out, e| {
                expr_at(out, e, indent, Prec::Guard)
            });
        }
        ExprKind::Perform { cap, op, args: es } => {
            put!(out; Name::head(cap, Some('.')), ".", Name::plain(op));
            args(out, es, indent);
        }
        ExprKind::If(c, t, f) => {
            out.push_str("if ");
            before_block(out, c, indent);
            out.push(' ');
            block(out, t, indent);
            out.push_str(" else ");
            match (&f.stmts[..], &f.tail) {
                ([], Some(t)) if matches!(t.kind, ExprKind::If(..)) => {
                    expr_inner(out, t, indent);
                }
                _ => block(out, f, indent),
            }
        }
        ExprKind::With {
            cap,
            handler,
            targs,
            caps,
            args: es,
            body,
            ..
        } => {
            put!(out; "with ", Name::plain(cap), " = ", Name::plain(handler));
            type_args(out, targs);
            cap_args(out, caps, false);
            if !es.is_empty() {
                args(out, es, indent);
            }
            out.push(' ');
            block(out, body, indent);
        }
        ExprKind::Activate { region, body } => {
            put!(out; "with ", Name::plain(region), " ");
            block(out, body, indent);
        }
        ExprKind::Discard(x) => put!(out; "discard ", Name::plain(x)),
        ExprKind::Forget(x) => put!(out; "forget ", Name::plain(x)),
        ExprKind::Destroy { caps, var } => {
            out.push_str("destroy");
            if let Some(cs) = caps {
                cap_args(out, cs, true);
            }
            put!(out; " ", Name::plain(var));
        }
        ExprKind::Event(x) => {
            out.push_str("event(");
            expr_at(out, x, indent, Prec::Guard);
            out.push(')');
        }
        ExprKind::Loop(l, b) => {
            out.push_str("loop ");
            if let Some(l) = l {
                _ = write!(out, "'{l} ");
            }
            block(out, b, indent);
        }
        ExprKind::For {
            label,
            var,
            lo,
            hi,
            inclusive,
            body,
            ..
        } => {
            out.push_str("for ");
            if let Some(l) = label {
                _ = write!(out, "'{l} ");
            }
            put!(out; Name::plain(var), " in ");
            expr_at(out, lo, indent, Prec::Cmp);
            out.push_str(if *inclusive { "..=" } else { ".." });
            before_block(out, hi, indent);
            out.push(' ');
            block(out, body, indent);
        }
        ExprKind::Block(b) => block(out, b, indent),
        ExprKind::Shield(b) => {
            out.push_str("shield ");
            block(out, b, indent);
        }
        ExprKind::Within(bound, b) => {
            put!(out; "within ", bound, " ");
            block(out, b, indent);
        }
        ExprKind::Unsafe(b) => {
            out.push_str("unsafe ");
            block(out, b, indent);
        }
        ExprKind::Par {
            cap, var, n, body, ..
        } => {
            put!(out; "par[", Name::plain(cap), "] ", Name::plain(var), " in 0..");
            before_block(out, n, indent);
            out.push(' ');
            block(out, body, indent);
        }
        ExprKind::OnAbort(x, g) => {
            // An exit's operand would swallow the guard: `return e on_abort g` guards `e`.
            if matches!(
                x.kind,
                ExprKind::Return(Some(_)) | ExprKind::Break(_, Some(_))
            ) {
                out.push('(');
                expr_at(out, x, indent, Prec::Assign);
                out.push(')');
            } else {
                expr_at(out, x, indent, Prec::Guard);
            }
            out.push_str(" on_abort ");
            match g {
                Guard::Block(b) => block(out, b, indent),
                Guard::Canonical(n, _) => out.put(Name::plain(n)),
            }
        }
        ExprKind::Dyn {
            cap,
            mutability,
            holds,
            closure,
        } => {
            put!(out; "dyn[", cap, "] ");
            if mutability.is_mut() {
                out.push_str("mut ");
            }
            out.push_str(holds.marker());
            expr_inner(out, closure, indent);
        }
        ExprKind::Closure {
            rparams,
            caps,
            params: ps,
            ret,
            body,
            moves,
        } => {
            if !moves.is_empty() {
                list(out, "move(", moves, ") ", |out, m| {
                    out.put(Name::plain(&m.name));
                    match &m.guard {
                        Some(Guard::Block(b)) => {
                            out.push_str(" on_abort ");
                            block(out, b, indent);
                        }
                        Some(Guard::Canonical(n, _)) => put!(out; " on_abort ", Name::plain(n)),
                        None => {}
                    }
                });
            }
            if !rparams.is_empty() {
                list(out, "for<", rparams, ">", |out, r| {
                    put!(out; Name::plain(r), ": region");
                });
                cap_params(out, caps);
                out.push(' ');
            } else if !caps.is_empty() {
                out.push_str("fn");
                cap_params(out, caps);
                out.push(' ');
            }
            list(out, "|", ps, "|", |out, p| param(out, p, &[]));
            put!(out; " -> ", ret, " ");
            block(out, body, indent);
        }
        ExprKind::Binary(op, l, r) => {
            let (sym, lmin, rmin) = match op {
                BinOp::WrapAdd => ("+%", Prec::Add, Prec::Mul),
                BinOp::WrapSub => ("-%", Prec::Add, Prec::Mul),
                BinOp::WrapMul => ("*%", Prec::Mul, Prec::Prefix),
                BinOp::Lt => ("<", Prec::Add, Prec::Add),
                BinOp::Gt => (">", Prec::Add, Prec::Add),
                BinOp::Le => ("<=", Prec::Add, Prec::Add),
                BinOp::Ge => (">=", Prec::Add, Prec::Add),
                BinOp::Eq => ("==", Prec::Add, Prec::Add),
            };
            expr_at(out, l, indent, lmin);
            _ = write!(out, " {sym} ");
            expr_at(out, r, indent, rmin);
        }
        ExprKind::Resume(k, v) => {
            put!(out; "resume ", Name::plain(k), "(");
            expr_at(out, v, indent, Prec::Guard);
            out.push(')');
        }
        ExprKind::Cancel(k) => put!(out; "cancel ", Name::plain(k)),
        ExprKind::Abort(v) => {
            out.push_str("abort(");
            expr_at(out, v, indent, Prec::Guard);
            out.push(')');
        }
        ExprKind::Match {
            mode,
            scrutinee,
            arms,
        } => {
            out.push_str("match ");
            match mode {
                MatchMode::Value => {
                    let start = out.len();
                    expr_at(out, scrutinee, indent, Prec::Cmp);
                    // A leading `&` (`&x`, `&x == y`) would read as a by-borrow `match`.
                    let borrow_like = out[start..].starts_with('&');
                    let parens = borrow_like || ends_in_variant_head(&out[start..]);
                    paren_from(out, start, parens);
                }
                MatchMode::Borrow(m) => {
                    borrowed_operand(out, scrutinee, indent, Prec::Prefix, *m);
                }
            }
            out.push_str(" {");
            for a in arms {
                newline(out, indent + 1);
                for (i, v) in a.pats.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" | ");
                    }
                    out.put(Name::plain(&v.variant));
                    if v.has_parens || !v.binders.is_empty() {
                        list(out, "(", &v.binders, ")", |out, (b, _)| {
                            out.put(Name::plain(b));
                        });
                    }
                }
                out.push_str(" => ");
                expr_at(out, &a.body, indent + 1, Prec::Assign);
                out.push(',');
            }
            if !arms.is_empty() {
                newline(out, indent);
            }
            out.push('}');
        }
        ExprKind::Return(v) => {
            out.push_str("return");
            if let Some(v) = v {
                exit_operand(out, v, indent);
            }
        }
        ExprKind::Break(l, v) => {
            out.push_str("break");
            if let Some(l) = l {
                _ = write!(out, " '{l}");
            }
            if let Some(v) = v {
                exit_operand(out, v, indent);
            }
        }
        ExprKind::Continue(l) => {
            out.push_str("continue");
            if let Some(l) = l {
                _ = write!(out, " '{l}");
            }
        }
        ExprKind::WithCanon {
            cap,
            effect,
            targs,
            caps,
            body,
            ..
        } => {
            put!(out; "with ", Name::plain(cap), " = canon ", Name::plain(effect));
            type_args(out, targs);
            cap_args(out, caps, false);
            out.push(' ');
            block(out, body, indent);
        }
        ExprKind::FieldLoop {
            var, domain, body, ..
        } => {
            put!(out; "comptime for ", Name::plain(var), " in ");
            match domain {
                LoopDomain::Variants(t, _) => put!(out; "variants<", t, ">()"),
                LoopDomain::Fields(t, _) => put!(out; "fields<", t, ">()"),
                LoopDomain::VariantFields(v, _) => put!(out; Name::plain(v), ".fields()"),
            }
            out.push(' ');
            out.binding(var, |out| block(out, body, indent));
        }
        ExprKind::ReflectField(b, f) => {
            expr_at(out, b, indent, Prec::Postfix);
            put!(out; ".[", Name::plain(f), "]");
        }
        ExprKind::Reflect(q) => match q {
            ReflectQuery::Name(b) => put!(out; Name::head(b, Some('.')), ".name"),
            ReflectQuery::Index(b) => put!(out; Name::head(b, Some('.')), ".index"),
            ReflectQuery::TypeName(t, _) => put!(out; "type_name<", t, ">()"),
        },
        ExprKind::VariantMatch {
            mutability,
            scrutinee,
            variant,
            binder,
            then,
            otherwise,
            ..
        } => {
            out.push_str("match ");
            borrowed_operand(out, scrutinee, indent, Prec::Prefix, *mutability);
            out.push_str(" {");
            newline(out, indent + 1);
            put!(out; "[", Name::plain(variant), "]");
            if let Some((b, _)) = binder {
                put!(out; "(", Name::plain(b), ")");
            }
            out.push_str(" => ");
            expr_at(out, then, indent + 1, Prec::Assign);
            out.push(',');
            newline(out, indent + 1);
            out.push_str("_ => ");
            expr_at(out, otherwise, indent + 1, Prec::Assign);
            out.push(',');
            newline(out, indent);
            out.push('}');
        }
        ExprKind::ReflectLit { domain, clause } => {
            match domain {
                LoopDomain::Fields(Ty::Named(n, _, args), _) => {
                    out.put(literal_head(n, args));
                    if !args.is_empty() {
                        list(out, "<", args, ">", |out, t| out.put(t));
                    }
                }
                LoopDomain::Fields(t, _) | LoopDomain::Variants(t, _) => out.put(t),
                LoopDomain::VariantFields(v, _) => put!(out; "[", Name::plain(v), "]"),
            }
            let Some(FieldClause { field, value, .. }) = clause else {
                out.push_str(" {}");
                return;
            };
            put!(out; " { [", Name::plain(field), "]: ");
            // The parser makes the field expression a block's tail; a block an edit gave
            // statements prints as a block expression.
            out.binding(field, |out| {
                match (&value.stmts[..], value.tail.as_deref()) {
                    ([], Some(tail)) => expr_at(out, tail, indent, Prec::Guard),
                    _ => block(out, value, indent),
                }
            });
            out.push_str(" }");
        }
        ExprKind::ReflectMatch {
            mutability,
            scrutinee,
            variant,
            binder,
            arm,
            ..
        } => {
            out.push_str("comptime match ");
            borrowed_operand(out, scrutinee, indent, Prec::Prefix, *mutability);
            out.push_str(" {");
            newline(out, indent + 1);
            put!(out; "[", Name::plain(variant), "]");
            if let Some((b, _)) = binder {
                put!(out; "(", Name::plain(b), ")");
            }
            out.push_str(" => ");
            out.binding(variant, |out| expr_at(out, arm, indent + 1, Prec::Assign));
            out.push(',');
            newline(out, indent);
            out.push('}');
        }
    };
}

/// `&x` or `&mut x`, `x` at level `min`; after a shared `&`, `x` is parenthesised when it
/// starts with a name `mut`, which the `&` would swallow as `&mut`.
fn borrowed_operand(out: &mut Out, x: &Expr, indent: usize, min: Prec, m: Mutability) {
    out.push_str(m.prefix());
    if m.is_mut() {
        return expr_at(out, x, indent, min);
    }
    let start = out.len();
    expr_at(out, x, indent, min);
    let swallowed = starts_with_word(&out[start..], "mut");
    paren_from(out, start, swallowed);
}

/// `e` at `cmp` level where a block follows (an `if` condition, a `for` or `par` bound).
fn before_block(out: &mut Out, e: &Expr, indent: usize) {
    let start = out.len();
    expr_at(out, e, indent, Prec::Cmp);
    paren_from(out, start, ends_in_variant_head(&out[start..]));
}

/// Whether `text` ends in `[name]` outside a field path (`x.[f]`): before a `{` that reads as
/// a reflected literal `[v] {}` or `[v] { [f]: e }` (W-FieldLoop clause 5), not an array.
fn ends_in_variant_head(text: &str) -> bool {
    let Some(head) = text.strip_suffix(']') else {
        return false;
    };
    let rest = head.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
    let word = &head[rest.len()..];
    word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && rest
            .strip_suffix('[')
            .is_some_and(|before| !before.ends_with('.'))
}

/// The text `out` holds from byte `start` on put in parentheses when `parens`.
fn paren_from(out: &mut Out, start: usize, parens: bool) {
    if parens {
        out.insert(start, '(');
        out.push(')');
    }
}
