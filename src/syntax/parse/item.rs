//! The item grammar: the `use` lines, the program's items one by one (effects, bounds,
//! structs, enums, functions, externs, handlers, `const`s, `canon`s) and their attributes and
//! entry facts.

use super::*;

/// An attribute `#[…]` before an item or a handler clause; where each may stand is its caller's
/// check.
enum Attr {
    Test,
    OnAbort(String),
    Inline(InlineHint),
}

impl Attr {
    /// The attribute as written up to `]`, which a message names.
    fn kind(&self) -> &'static str {
        match self {
            Attr::Test => "#[test]",
            Attr::OnAbort(_) => "#[on_abort = …]",
            Attr::Inline(_) => "an inline hint",
        }
    }
}

impl Parser {
    /// The `#[…]` attributes before an item or a clause, each with its span: several, each kind
    /// at most once (decision 3964's loop).
    fn attrs(&mut self) -> PResult<Vec<(Attr, Span)>> {
        let mut out: Vec<(Attr, Span)> = Vec::new();
        while self.is_sym(Sym::Hash) {
            let at = self.span();
            self.bump();
            self.expect_sym(Sym::LBracket)?;
            let a = match self.word() {
                "test" => {
                    self.bump();
                    Attr::Test
                }
                "on_abort" => {
                    self.bump();
                    self.expect_sym(Sym::Assign)?;
                    Attr::OnAbort(self.named(NameRole::Ref)?)
                }
                "inline" => {
                    self.bump();
                    Attr::Inline(self.inline_arg()?)
                }
                "cold" => {
                    self.bump();
                    Attr::Inline(InlineHint::Cold)
                }
                _ => {
                    return self.expected(
                        "an attribute: `test`, `inline`, `inline(always)`, `inline(never)`, `cold` or `on_abort = f`",
                    );
                }
            };
            self.expect_sym(Sym::RBracket)?;
            let span = self.close(at);
            if out.iter().any(|(b, _)| b.kind() == a.kind()) {
                let msg = match a {
                    Attr::Inline(_) => "a second inline hint: an item or clause takes one of \
                                        `#[inline]`, `#[inline(always)]`, `#[inline(never)]` and `#[cold]`; \
                                        keep the one you mean"
                        .to_string(),
                    _ => format!("`{}` is written twice: remove one", a.kind()),
                };
                return fail(span, msg);
            }
            out.push((a, span));
        }
        Ok(out)
    }

    /// Why hint `h`, before the item at the current token, is in the wrong place, if it is: a
    /// hint marks a function native code compiles, or a clause.
    fn misplaced_hint(&self, h: InlineHint) -> Option<String> {
        let attr = format!("#[{}]", h.name());
        let mut at = usize::from(self.is_kw("pub"));
        let word = |n: usize| match self.peek_at(n) {
            Tok::Ident(w) => w.as_str(),
            _ => "",
        };
        if word(at) == "const" && matches!(word(at + 1), "fn" | "unsafe") {
            at += 1;
        }
        if word(at) == "unsafe" && word(at + 1) == "fn" {
            at += 1;
        }
        Some(match word(at) {
            _ if *self.peek_at(at) == Tok::Eof => format!(
                "an inline hint marks the function after it, and none follows: remove `{attr}`"
            ),
            "extern" => format!(
                "an `extern` function takes no inline hint: its body is the interpreter's model, \
                 which a linked build replaces with the foreign function, so a hint would hold \
                 in one build and not in another; remove `{attr}`"
            ),
            w @ ("effect" | "limit" | "struct" | "enum" | "handler" | "const" | "canon") => {
                let article = if w.starts_with('e') { "an" } else { "a" };
                format!(
                    "an inline hint marks a function or a handler clause, not {article} `{w}` \
                     item: remove `{attr}`"
                )
            }
            // A function; or no item, whose own error says what is expected.
            _ => return None,
        })
    }

    /// What follows `inline` in a hint: nothing, `(always)` or `(never)`.
    fn inline_arg(&mut self) -> PResult<InlineHint> {
        if !self.eat_sym(Sym::LParen) {
            return Ok(InlineHint::Hint);
        }
        let hint = match self.word() {
            "always" => InlineHint::Always,
            "never" => InlineHint::Never,
            _ => {
                return self.err(
                    "`inline` takes `always` or `never` in parentheses: write `#[inline]`, \
                     `#[inline(always)]` or `#[inline(never)]`",
                );
            }
        };
        self.bump();
        self.expect_sym(Sym::RParen)?;
        Ok(hint)
    }

    fn struct_decl(&mut self, on_abort: Option<String>, start: Span) -> PResult<StructDecl> {
        let name = self.decl_name("struct", NameRole::Decl)?;
        let shown = self.shown_name()?;
        let tparams = self.type_params(false)?;
        let destr = self.destr_decl()?;
        let mut shape = Shape::default();
        let mut unsafe_portable = None;
        let mut invariant = Vec::new();
        let mut seen = Vec::new();
        while !self.is_sym(Sym::LBrace) {
            if invariant.is_empty() && self.word() == "invariant" {
                self.bump();
                invariant = self.fact_list()?;
                continue;
            }
            let at = self.span();
            if unsafe_portable.is_none() && self.eat_kw("unsafe") {
                self.unsafes.push(at);
                if self.word() != "portable" {
                    return self.expected("`portable` after `unsafe`");
                }
                self.bump();
                unsafe_portable =
                    Some(self.opt_list(Sym::LParen, Sym::RParen, |p| p.named(NameRole::Header))?);
                continue;
            }
            self.shape_attr("struct", &mut seen, &mut shape)?;
        }
        let fields = self.comma_list(Sym::LBrace, Sym::RBrace, Self::param)?;
        let drop = if self.eat_kw("drop") {
            let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_param)?;
            Some(DropDecl {
                caps,
                body: self.block()?,
            })
        } else {
            None
        };
        let Shape {
            fix,
            affine,
            copy,
            align,
        } = shape;
        Ok(StructDecl {
            exported: false,
            name,
            shown,
            destr,
            fix,
            affine,
            copy,
            align,
            unsafe_portable,
            invariant,
            fields,
            on_abort,
            drop,
            span: self.close(start),
            tparams,
        })
    }

    /// `: forget|destruct|linear`, a struct's or enum's destruction kind.
    fn destr_decl(&mut self) -> PResult<Destr> {
        self.expect_sym(Sym::Colon)?;
        let Some(destr) = Destr::from_name(self.word()) else {
            return self.expected("`forget`, `destruct` or `linear`");
        };
        self.bump();
        Ok(destr)
    }

    /// One attribute of a struct or enum (`what`) before its `{`.
    fn shape_attr(&mut self, what: &str, seen: &mut Vec<String>, shape: &mut Shape) -> PResult<()> {
        let (a, span) = self.attr(what, seen)?;
        match a.as_str() {
            "fix" => shape.fix = true,
            "affine" => shape.affine = true,
            "copy" => shape.copy = true,
            "align" => {
                self.expect_sym(Sym::LParen)?;
                let n = match *self.peek() {
                    Tok::Int(n) if n >= 0 => n as u64,
                    Tok::IntLit(n, None) => n,
                    _ => return self.expected("an integer literal (the alignment)"),
                };
                self.bump();
                self.expect_sym(Sym::RParen)?;
                shape.align = Some(Align {
                    n,
                    span: self.close(span),
                });
            }
            other => return fail(span, format!("unknown {what} attribute `{other}`")),
        }
        Ok(())
    }

    fn enum_decl(&mut self, start: Span) -> PResult<EnumDecl> {
        let name = self.decl_name("enum", NameRole::Decl)?;
        let shown = self.shown_name()?;
        let tparams = self.type_params(false)?;
        let destr = self.destr_decl()?;
        let mut shape = Shape::default();
        let mut seen = Vec::new();
        while !self.is_sym(Sym::LBrace) {
            self.shape_attr("enum", &mut seen, &mut shape)?;
        }
        let variants = self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            let vstart = p.span();
            let vname = p.decl_name("variant", NameRole::Decl)?;
            let shown = p.shown_name()?;
            // `V(x: T, …)`: every field is named, or none is.
            let mut names = Vec::new();
            let mut unnamed = false;
            let fields = p.opt_list(Sym::LParen, Sym::RParen, |p| {
                let named = p.name_at(0) && *p.peek_at(1) == Tok::Sym(Sym::Colon);
                if named && !unnamed {
                    names.push(p.ident()?);
                    p.expect_sym(Sym::Colon)?;
                } else if named || !names.is_empty() {
                    return p.expected("every field of the variant named, `V(x: T, …)`, or none");
                } else {
                    unnamed = true;
                }
                p.spanned_ty()
            })?;
            Ok(VariantDecl {
                name: vname,
                shown,
                fields,
                names,
                span: p.close(vstart),
            })
        })?;
        let Shape {
            fix,
            affine,
            copy,
            align,
        } = shape;
        Ok(EnumDecl {
            exported: false,
            name,
            shown,
            destr,
            fix,
            affine,
            copy,
            align,
            variants,
            span: self.close(start),
            tparams,
        })
    }

    fn handler_decl(&mut self, start: Span) -> PResult<HandlerDecl> {
        let name = self.decl_name("handler", NameRole::Decl)?;
        let tparams = self.type_params(false)?;
        let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::item_cap_param)?;
        let fields = self.opt_list(Sym::LParen, Sym::RParen, Self::field_param)?;
        self.expect_kw("for")?;
        let effect = self.named(NameRole::Header)?;
        let effect_args = self.type_args_spanned()?;
        let mut attrs = HandlerAttrs::default();
        let mut foreign = None;
        let mut seen = Vec::new();
        while !self.is_sym(Sym::LBrace) {
            let (a, span) = self.attr("handler", &mut seen)?;
            match a.as_str() {
                "shared" => attrs.recv = Recv::Shared,
                "strict" => attrs.policy = Policy::Strict,
                "cross" => attrs.dispatch = Dispatch::Cross,
                "fix" => attrs.fix = true,
                "destruct" => attrs.destr = Destr::Destruct,
                "region" => attrs.region_from = Some(self.named(NameRole::Ref)?),
                "link" | "model" if foreign.is_some() => {
                    return fail(span, "a handler is `link` or `model`, not both");
                }
                "link" => foreign = Some(Foreign::Link),
                "model" => foreign = Some(Foreign::Model),
                other => return fail(span, format!("unknown handler attribute `{other}`")),
            }
        }
        let open = self.span();
        self.expect_sym(Sym::LBrace)?;
        let mut clauses = Vec::new();
        let mut finally = None;
        let mut finally_cap = None;
        while !self.eat_sym(Sym::RBrace) {
            if self.eat_kw("finally") {
                finally_cap = self
                    .is_sym(Sym::LBracket)
                    .then(|| self.bracketed_name(NameRole::Bind))
                    .transpose()?;
                finally = Some(self.block()?);
                if self.is_kw("finally") {
                    return self.err("a handler has at most one `finally` block");
                }
                if !self.is_sym(Sym::RBrace) {
                    return self.expected("`}` (`finally` comes after every clause)");
                }
                continue;
            }
            let mut inline = None;
            for (a, span) in self.attrs()? {
                let Attr::Inline(h) = a else {
                    let msg = "a handler clause takes no attribute but an inline hint: \
                               `#[inline]`, `#[inline(always)]`, `#[inline(never)]` or `#[cold]`";
                    return fail(span, msg);
                };
                if self.is_kw("finally") {
                    let msg = format!(
                        "an inline hint marks a handler clause, not a `finally` block: remove \
                         `#[{}]`",
                        h.name()
                    );
                    return fail(span, msg);
                }
                inline = Some((h, span));
            }
            if let Some((h, span)) = inline
                && self.is_sym(Sym::RBrace)
            {
                let msg = format!(
                    "an inline hint marks the clause after it, and none follows: remove `#[{}]`",
                    h.name()
                );
                return fail(span, msg);
            }
            let inline = inline.map(|(h, _)| h);
            if !matches!(self.peek(), Tok::Ident(_)) {
                return self.expected("a clause, `finally` or `}`");
            }
            let cstart = self.span();
            let kind = self.kind()?;
            let op = self.named(NameRole::Op)?;
            let params = self.comma_list(Sym::LParen, Sym::RParen, Self::param)?;
            let cont = self
                .eat_kw("cont")
                .then(|| self.named(NameRole::Bind))
                .transpose()?;
            let body = self.block()?;
            clauses.push(Clause {
                kind,
                inline,
                op,
                params,
                cont,
                body,
                span: self.close(cstart),
            });
        }
        Ok(HandlerDecl {
            name,
            effect,
            caps,
            fields,
            attrs,
            foreign,
            clauses,
            finally,
            finally_cap,
            span: self.close(start),
            open,
            tparams,
            effect_args,
        })
    }

    /// `use std::m::{A, A::f as g};` lines, before every item: each loads a module of the
    /// embedded std and binds a name to each item it lists.
    pub(super) fn uses(&mut self, prog: &mut Program) -> PResult<()> {
        while self.is_kw("use") {
            let start = self.span();
            self.bump();
            let mut path = vec![self.ident()?];
            loop {
                self.expect_sym(Sym::Colon)?;
                self.expect_sym(Sym::Colon)?;
                if self.eat_sym(Sym::LBrace) {
                    break;
                }
                path.push(self.ident()?);
            }
            if path.len() < 2 || path[0] != "std" || path.iter().any(|s| s.contains("__")) {
                return fail(
                    start,
                    "a Core W `use` imports items of a std module: `use std::<module>::{<item>, ..};`",
                );
            }
            let mut items = Vec::new();
            while !self.eat_sym(Sym::RBrace) {
                let at = self.span();
                let mut last_raw = self.is_raw();
                let mut item = vec![self.ident()?];
                while self.eat_sym(Sym::Colon) {
                    self.expect_sym(Sym::Colon)?;
                    last_raw = self.is_raw();
                    item.push(self.ident()?);
                }
                let (raw, name) = if self.is_kw("as") {
                    self.bump();
                    (self.is_raw(), self.ident()?)
                } else {
                    (last_raw, item.last().expect("a segment").clone())
                };
                let span = self.close(at);
                let bound = prog.uses.iter().flat_map(|u| &u.items).chain(&items);
                if let Some(other) = bound.into_iter().find(|i: &&UseItem| i.name == name) {
                    let msg = format!(
                        "`{name}` names both `{}` and `{}`",
                        other.path.join("::"),
                        item.join("::")
                    );
                    return fail(span, msg);
                }
                items.push(UseItem {
                    path: item,
                    name,
                    raw,
                    core: String::new(),
                    span,
                });
                if !self.eat_sym(Sym::Comma) {
                    self.expect_sym(Sym::RBrace)?;
                    break;
                }
            }
            self.expect_sym(Sym::Semi)?;
            let span = self.close(start);
            prog.uses.push(Use { path, items, span });
        }
        Ok(())
    }

    /// Takes the resolved `use` lines in place of those just parsed, which they are, and reads
    /// each name they bind, from here on, as the Core W name of the item it imports. A name
    /// bound raw is read only where it is written raw, so its bare word keeps its own meaning.
    fn bind_imports(&mut self, prog: &mut Program) {
        prog.uses = std::mem::take(&mut self.imports);
        let bound: HashMap<&str, (&str, bool)> = (prog.uses.iter().flat_map(|u| &u.items))
            .map(|i| (i.name.as_str(), (i.core.as_str(), i.raw)))
            .collect();
        let toks = &mut self.toks[self.pos..];
        let is = |t: &Tok, s: Sym| *t == Tok::Sym(s);
        for i in 0..toks.len() {
            // An attribute's word and a hint's argument name no item (`#[test]`,
            // `#[inline(never)]`); `#[on_abort = f]`'s `f` does.
            let attr_word =
                i >= 2 && is(&toks[i - 1].0, Sym::LBracket) && is(&toks[i - 2].0, Sym::Hash);
            let hint_arg = i >= 4
                && is(&toks[i - 1].0, Sym::LParen)
                && matches!(&toks[i - 2].0, Tok::Ident(w) if w == "inline")
                && is(&toks[i - 3].0, Sym::LBracket)
                && is(&toks[i - 4].0, Sym::Hash);
            if attr_word || hint_arg {
                continue;
            }
            let bare = matches!(toks[i].0, Tok::Ident(_));
            if let Tok::Ident(s) | Tok::Raw(s) = &mut toks[i].0
                && let Some(&(core, raw)) = bound.get(s.as_str())
                && !(bare && raw)
            {
                *s = core.to_string();
            }
        }
    }

    pub(super) fn program(&mut self, prog: &mut Program) -> PResult<()> {
        self.uses(prog)?;
        if !self.imports.is_empty() {
            self.bind_imports(prog);
        }
        for (i, e) in prog.effects.iter().enumerate() {
            self.effect_at.entry(e.name.clone()).or_insert(i);
        }
        while *self.peek() != Tok::Eof {
            self.begin_item();
            let mut start = self.span();
            let mut on_abort = None;
            let mut test = false;
            let mut inline = None;
            for (a, span) in self.attrs()? {
                match a {
                    Attr::Test if !self.is_kw("fn") && !self.is_kw("unsafe") => {
                        return self.err("`#[test]` applies only to non-`pub` functions");
                    }
                    Attr::Test => test = true,
                    Attr::OnAbort(_)
                        if !self.is_kw("struct")
                            && !(self.is_kw("export")
                                && matches!(self.peek_at(2), Tok::Ident(w) if w == "struct")) =>
                    {
                        return self.err("`#[on_abort = …]` applies only to struct declarations");
                    }
                    Attr::OnAbort(g) => on_abort = Some(g),
                    Attr::Inline(h) => inline = Some((h, span)),
                }
            }
            if let Some((h, span)) = inline {
                if let Some(msg) = self.misplaced_hint(h) {
                    return fail(span, msg);
                }
                // The hint is no part of the item's text: adding or removing one moves none of
                // its spans, so the check memo reuses every check across the edit.
                self.reanchor();
                start = self.span();
            }
            let public = self.eat_kw("pub");
            if public && self.is_sym(Sym::Hash) {
                return self
                    .err("an attribute comes before `pub`, not after it: move it before `pub`");
            }
            let marked = self.is_kw("const")
                && match self.peek_at(1) {
                    Tok::Ident(w) if w == "fn" => true,
                    // `const unsafe: T` names a constant.
                    Tok::Ident(w) if w == "unsafe" => {
                        !matches!(self.peek_at(2), Tok::Sym(Sym::Colon))
                    }
                    _ => false,
                };
            let evaluable = match self.eat(marked) {
                true => Evaluable::Declared,
                false => Evaluable::Implied,
            };
            let promised = self.eat_kw("unsafe");
            if promised && !self.is_kw("fn") {
                return self.err("`unsafe` marks a function here: write `unsafe fn`");
            }
            let exported = self.is_kw("export");
            if exported {
                if marked || promised {
                    return self.err("C calls an `export`, which says nothing of `const` or `unsafe`: write `export \"C\" fn` alone");
                }
                self.bump();
                if !matches!(self.peek(), Tok::Str(s) if &**s == "C") {
                    return self.expected("the ABI string `\"C\"` after `export`");
                }
                self.bump();
                if !["fn", "struct", "enum"].contains(&self.word()) {
                    return self.expected("`fn`, `struct` or `enum` after `export \"C\"`");
                }
            }
            if public && !self.is_kw("fn") && !self.is_kw("const") {
                return self.err("`pub` applies only to functions and `const`s");
            }
            if self.is_kw("bound") {
                let at = self.span();
                let fix = ParseFix {
                    title: "write `limit`".into(),
                    edits: vec![(at, "limit".into())],
                };
                let msg = "a limit is declared `limit NAME = …;`: `bound` is its old keyword";
                return fail_fixed(at, msg, fix);
            }
            let item = match self.word() {
                "effect" => ItemKw::Effect,
                "limit" => ItemKw::Limit,
                "struct" => ItemKw::Struct,
                "enum" => ItemKw::Enum,
                "fn" => ItemKw::Fn,
                "extern" => ItemKw::Extern,
                "handler" => ItemKw::Handler,
                "const" => ItemKw::Const,
                "canon" => ItemKw::Canon,
                "static" => ItemKw::Static,
                "use" => return self.err("a `use` comes before every item"),
                _ => {
                    return self.expected(
                        "an item (`effect`, `limit`, `struct`, `enum`, `fn`, `extern`, `static`, `handler`, `const` or `canon`)",
                    );
                }
            };
            self.bump();
            match item {
                ItemKw::Const => {
                    let name = self.decl_name("const", NameRole::Decl)?;
                    self.expect_sym(Sym::Colon)?;
                    let (ty, ty_span) = self.spanned_ty()?;
                    self.expect_sym(Sym::Assign)?;
                    let bstart = self.span();
                    let init = self.expr()?;
                    let end = self.span();
                    self.expect_sym(Sym::Semi)?;
                    let id = self.block_id();
                    let body = Block {
                        stmts: Vec::new(),
                        span: self.close(bstart),
                        tail: Some(Box::new(init)),
                        end,
                        id,
                    };
                    let span = self.close(start);
                    prog.consts.push(ConstDecl {
                        public,
                        caps: Vec::new(),
                        name,
                        ty,
                        ty_span,
                        body,
                        span,
                        eval: ConstEval::Pending,
                    });
                }
                ItemKw::Effect => {
                    let e = self.effect_decl(start, prog)?;
                    self.effect_at
                        .entry(e.name.clone())
                        .or_insert(prog.effects.len());
                    prog.effects.push(e)
                }
                ItemKw::Limit => prog.limits.push(self.limit_item(start)?),
                ItemKw::Struct => prog.structs.push(StructDecl {
                    exported,
                    ..self.struct_decl(on_abort, start)?
                }),
                ItemKw::Enum => prog.enums.push(EnumDecl {
                    exported,
                    ..self.enum_decl(start)?
                }),
                ItemKw::Fn => {
                    let mut f = self.fn_decl((public, evaluable), test, start)?;
                    f.inline = inline.map(|(h, _)| h);
                    f.is_unsafe = promised;
                    if exported && f.export.is_none() {
                        f.export = Some(f.name.clone());
                    } else if !exported && f.export.is_some() {
                        return fail(
                            f.span,
                            "`link` names an `export \"C\" fn`'s symbol, or an `extern`'s",
                        );
                    }
                    prog.fns.push(f)
                }
                ItemKw::Extern if self.eat_kw("static") => {
                    prog.externs.push(self.static_decl(start, true)?)
                }
                ItemKw::Extern => prog.externs.push(self.extern_decl(start)?),
                ItemKw::Static => prog.externs.push(self.static_decl(start, false)?),
                ItemKw::Handler => prog.handlers.push(self.handler_decl(start)?),
                ItemKw::Canon => prog.canons.push(self.canon_decl(start)?),
            }
        }
        Ok(())
    }

    fn effect_decl(&mut self, start: Span, prog: &Program) -> PResult<EffectDecl> {
        let name = self.decl_name("effect", NameRole::Decl)?;
        let tparams = self.type_params(true)?;
        // `effect E : P + Q`: each parent is declared earlier (the prelude's `Alloc : Free`), and
        // their ops become `E`'s first ones (design decision 52, `included_ops`).
        let mut parents = Vec::new();
        let mut found = Vec::new();
        if self.eat_sym(Sym::Colon) {
            loop {
                let at = self.span();
                let p = self.named(NameRole::Ref)?;
                match self.effect_at.get(&p).map(|&i| &prog.effects[i]) {
                    Some(pe) if pe.tparams.is_empty() && tparams.is_empty() => found.push(pe),
                    _ => {
                        let msg = format!("`{p}` is not an earlier effect without type parameters");
                        return fail(at, msg);
                    }
                }
                parents.push(EffectParent {
                    name: p,
                    span: self.close(at),
                    ops: 0,
                });
                if !self.eat_sym(Sym::Plus) {
                    break;
                }
            }
        }
        let effect_at = &self.effect_at;
        let get = |n: &str| effect_at.get(n).map(|&i| &prog.effects[i]);
        let (mut ops, counts) = included_ops(&found, &get);
        for (p, n) in parents.iter_mut().zip(counts) {
            p.ops = n;
        }
        self.expect_sym(Sym::LBrace)?;
        while !self.eat_sym(Sym::RBrace) {
            let ostart = self.span();
            let kind = self.kind()?;
            self.expect_kw("op")?;
            let op = self.named(NameRole::Decl)?;
            let params =
                self.comma_list(Sym::LParen, Sym::RParen, |p| p.param_held(true, false))?;
            self.expect_sym(Sym::Arrow)?;
            let (ret, ret_span) = self.spanned_ty()?;
            let row = if self.eat_kw("row") {
                Some(self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                    let s = p.span();
                    let n = p.named(NameRole::Header)?;
                    Ok((n, p.close(s)))
                })?)
            } else {
                None
            };
            let terminates = self.eat_kw("terminates");
            let ensures = if self.eat_kw("ensures") {
                self.ensure_list()?
            } else {
                Vec::new()
            };
            self.expect_sym(Sym::Semi)?;
            ops.push(OpDecl {
                kind,
                name: op,
                params,
                ret,
                ret_span,
                row,
                terminates,
                ensures,
                span: self.close(ostart),
            });
        }
        Ok(EffectDecl {
            name,
            parents,
            ops,
            span: self.close(start),
            tparams,
        })
    }

    /// `<σ̄> E<τ̄> = H<ā> { f = g, … };` after `canon`.
    fn canon_decl(&mut self, start: Span) -> PResult<CanonDecl> {
        let tparams = self.type_params(false)?;
        let effect_at = self.span();
        let effect = self.named(NameRole::Header)?;
        let effect_span = self.close(effect_at);
        let effect_args = self.type_args_spanned()?;
        self.expect_sym(Sym::Assign)?;
        let handler_at = self.span();
        let handler = self.named(NameRole::Ref)?;
        let handler_span = self.close(handler_at);
        let targs = self.type_args_spanned()?;
        let overrides = match self.is_sym(Sym::LBrace) {
            true => self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                let at = p.span();
                let provided = p.named(NameRole::Ref)?;
                p.expect_sym(Sym::Assign)?;
                let by = p.named(NameRole::Ref)?;
                let span = p.close(at);
                Ok(Override { provided, by, span })
            })?,
            false => Vec::new(),
        };
        self.expect_sym(Sym::Semi)?;
        Ok(CanonDecl {
            tparams,
            effect,
            effect_span,
            effect_args,
            handler,
            handler_span,
            targs,
            overrides,
            span: self.close(start),
        })
    }

    /// `limit NAME = BEXPR;`. A component keyword cannot name a limit: `within names …` would
    /// read as the component.
    fn limit_item(&mut self, start: Span) -> PResult<LimitItem> {
        if BOUND_WORDS.contains(&self.word()) {
            return self.expected("a limit name (not `names`, `ground` or `edges`)");
        }
        let name = self.named(NameRole::Decl)?;
        self.expect_sym(Sym::Assign)?;
        let expr = self.bound_expr()?;
        self.expect_sym(Sym::Semi)?;
        Ok(LimitItem {
            name,
            expr,
            span: self.close(start),
        })
    }

    /// `[within B]` after a function's return type `ret`, spanning `ret_span`. A `within` after
    /// a return type ending in a `fn` type is that type's while its limit slot is open, so one
    /// left over is refused: the function's limit follows the type in parentheses. The old form
    /// `with B` is refused with the fix that writes `within B`, parenthesising such a type.
    fn fn_limit(&mut self, ret: &Ty, ret_span: Span) -> PResult<Option<BoundExpr>> {
        let at = self.span();
        let open = ret.ends_in_fn() && !self.after_paren();
        let parens = || {
            let lo = Span {
                hi: ret_span.lo,
                ..ret_span
            };
            let hi = Span {
                lo: ret_span.hi,
                ..ret_span
            };
            [(lo, "(".to_string()), (hi, ")".to_string())]
        };
        if self.is_kw("with") {
            let mut edits = vec![(at, "within".to_string())];
            if open {
                edits.extend(parens());
            }
            let fix = ParseFix {
                title: "write `within`".into(),
                edits,
            };
            let msg = "a function's limit is written `within B`: `with B` is its old form";
            return fail_fixed(at, msg, fix);
        }
        if !self.is_kw("within") {
            return Ok(None);
        }
        if open {
            let fix = ParseFix {
                title: "parenthesise the return type".into(),
                edits: parens().into(),
            };
            let msg = "this `within` follows a `fn` type whose limit is already written: \
                       parenthesise the return type to give the function a limit";
            return fail_fixed(at, msg, fix);
        }
        self.bump();
        Ok(Some(self.bound_expr()?))
    }

    fn fn_decl(
        &mut self,
        (public, evaluable): (bool, Evaluable),
        test: bool,
        start: Span,
    ) -> PResult<FnDecl> {
        let name = self.named(NameRole::Decl)?;
        let tparams = self.type_params(false)?;
        let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::item_cap_param)?;
        let params = self.comma_list(Sym::LParen, Sym::RParen, Self::fn_param)?;
        self.expect_sym(Sym::Arrow)?;
        let (ret, ret_span) = self.spanned_ty()?;
        let limit_start = self.span();
        let limit = self.fn_limit(&ret, ret_span)?;
        let limit_span = self.close(limit_start);
        let requires = self.requires_clause()?;
        let ensures = if self.eat_kw("ensures") {
            self.ensure_list()?
        } else {
            Vec::new()
        };
        let export = self.link_symbol()?;
        let body = self.block()?;
        Ok(FnDecl {
            public,
            evaluable,
            is_unsafe: false,
            export,
            test,
            inline: None,
            name,
            caps,
            params,
            ret,
            ret_span,
            limit,
            limit_span,
            requires,
            ensures,
            body,
            span: self.close(start),
            tparams,
        })
    }

    /// `link "sym"`, when it comes next.
    fn link_symbol(&mut self) -> PResult<Option<String>> {
        if !self.eat_kw("link") {
            return Ok(None);
        }
        let Tok::Str(s) = self.peek() else {
            return self.expected("symbol string after `link`");
        };
        let s = s.to_string();
        self.bump();
        Ok(Some(s))
    }

    /// `[thread] NAME: T [link "sym"];` after `static` (W-Static).
    fn static_decl(&mut self, start: Span, external: bool) -> PResult<ExternDecl> {
        let thread = self.is_kw("thread") && !matches!(self.peek_at(1), Tok::Sym(Sym::Colon));
        if thread {
            self.bump();
        }
        let name = self.named(NameRole::Decl)?;
        self.expect_sym(Sym::Colon)?;
        let (ty, ty_span) = self.spanned_ty()?;
        let sym = self.link_symbol()?;
        self.expect_sym(Sym::Semi)?;
        let store = StaticStore {
            thread,
            sym,
            external,
        };
        let span = self.close(start);
        Ok(ExternDecl::of_static(name, store, ty, ty_span, span))
    }

    fn extern_decl(&mut self, start: Span) -> PResult<ExternDecl> {
        let abi = match self.peek() {
            Tok::Str(s) => match Abi::from_name(s) {
                Some(abi) => abi,
                None => return self.err(format!("unknown ABI \"{s}\"")),
            },
            _ => return self.expected("ABI string `\"C\"` or `\"C-unwind\"`"),
        };
        self.bump();
        self.expect_kw("fn")?;
        let name = self.named(NameRole::Decl)?;
        let params = self.comma_list(Sym::LParen, Sym::RParen, Self::param)?;
        self.expect_sym(Sym::Arrow)?;
        let (ret, ret_span) = self.spanned_ty()?;
        let row = (self.eat_kw("with"))
            .then(|| self.comma_list(Sym::LBrace, Sym::RBrace, |p| p.named(NameRole::Header)))
            .transpose()?;
        let through = self.is_kw("link") && matches!(self.peek_at(1), Tok::Sym(Sym::Star));
        let link = if through {
            self.bump();
            self.bump();
            Some(ExternLink::Pointer(self.named(NameRole::Ref)?))
        } else {
            self.link_symbol()?.map(ExternLink::Symbol)
        };
        // `;` for no model: a linked extern with authority, whose model is a handler (W-Link).
        let body = if link.is_some() && self.eat_sym(Sym::Semi) {
            None
        } else {
            Some(self.block()?)
        };
        Ok(ExternDecl {
            abi,
            name,
            params,
            ret,
            ret_span,
            row,
            link,
            body,
            span: self.close(start),
        })
    }

    /// `requires A, B, …` before a function body (R-EntryFact); empty when the clause is absent.
    fn requires_clause(&mut self) -> PResult<Vec<Require>> {
        if !self.eat_kw("requires") {
            return Ok(Vec::new());
        }
        self.fact_list()
    }

    /// `A, B, …`: one or more facts, after `requires` or `invariant`.
    fn fact_list(&mut self) -> PResult<Vec<Require>> {
        let mut atoms = vec![self.require()?];
        while self.eat_sym(Sym::Comma) {
            atoms.push(self.require()?);
        }
        Ok(atoms)
    }

    /// `A, B, …` after `ensures`: one or more result facts, each under a payload guard
    /// `V(x) =>` when one leads it (R-EnsureFact clause 1).
    fn ensure_list(&mut self) -> PResult<Vec<Ensure>> {
        let mut out = vec![self.ensure()?];
        while self.eat_sym(Sym::Comma) {
            out.push(self.ensure()?);
        }
        Ok(out)
    }

    /// `[V(x) =>] term op term`: a fact term is never followed by `(`, so one is a guard.
    fn ensure(&mut self) -> PResult<Ensure> {
        let start = self.span();
        let guard = if self.name_at(0) && matches!(self.peek_at(1), Tok::Sym(Sym::LParen)) {
            let variant = self.named(NameRole::Ref)?;
            self.expect_sym(Sym::LParen)?;
            let binder = self.named(NameRole::Fact)?;
            self.expect_sym(Sym::RParen)?;
            self.expect_sym(Sym::FatArrow)?;
            Some(PayloadGuard { variant, binder })
        } else {
            None
        };
        let mut fact = self.require()?;
        fact.span = self.close(start);
        Ok(Ensure { guard, fact })
    }

    /// `term op term`, the op one of `< <= > >= == !=`.
    fn require(&mut self) -> PResult<Require> {
        let start = self.span();
        let lhs = self.fact_term()?;
        let op = match self.peek() {
            Tok::Sym(Sym::Lt) => FactOp::Lt,
            Tok::Sym(Sym::Le) => FactOp::Le,
            Tok::Sym(Sym::Gt) => FactOp::Gt,
            Tok::Sym(Sym::Ge) => FactOp::Ge,
            Tok::Sym(Sym::EqEq) => FactOp::Eq,
            Tok::Sym(Sym::Ne) => FactOp::Ne,
            _ => return self.expected("a comparison `<`, `<=`, `>`, `>=`, `==` or `!=`"),
        };
        self.bump();
        let rhs = self.fact_term()?;
        Ok(Require {
            lhs,
            op,
            rhs,
            span: self.close(start),
        })
    }
}
