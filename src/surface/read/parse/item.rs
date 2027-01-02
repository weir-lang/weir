//! The item grammar: `use` declarations and items, from effects and limits to handlers, traits
//! and impls, with their members and the clauses a signature writes (`requires`, `ensures`,
//! `where`, `invariant`). It calls the cursor, the type grammar and the expression grammar.

use super::ty::{BOUND_COMPONENTS, TpSite};
use super::*;

/// The built-in type names, and `Self`, which names an impl's own type.
fn type_keyword(name: &str) -> bool {
    name == "Self" || type_word(name)
}

/// Why no method of a trait is `unsafe`.
const TRAIT_UNSAFE: &str = "a trait's method takes no `unsafe`: it is called through the trait, by code that sees no promise to answer for; write an `unsafe fn` of the type's own `impl`";

/// The attributes written after a handler's `:`.
const HANDLER_ATTRS: &[&str] = &[
    "shared", "strict", "cross", "fix", "destruct", "link", "model",
];

impl<'s> Parser<'s> {
    pub(super) fn file(&mut self) -> Node {
        let lo = self.all_toks.first().map_or(0, |t| t.lo);
        while self.at_use() {
            self.member(Self::recover_top, |p| {
                // A hint is the typed view's to refuse (S-Inline), so the rest is judged.
                let at = p.span();
                if p.attrs(false)?.iter().any(|&a| !a.is_hint()) {
                    return p.err(at, "a `use` takes no attribute");
                }
                p.use_decl()?;
                Ok(SyntaxKind::Use)
            });
        }
        while !self.is_eof() {
            self.doc_member(Self::recover_top, Self::item);
        }
        self.flush_all();
        let hi = self.all_toks.last().map_or(0, |t| t.hi);
        Node::new(SyntaxKind::File, std::mem::take(&mut self.children), lo, hi)
    }

    fn use_decl(&mut self) -> PResult<()> {
        self.expect_kw("use")?;
        self.ident()?;
        let glob = |p: &Self| {
            p.err_here(
                "there is no glob import: name the items, `use m::{f, T};`; an enum's name brings its variants",
            )
        };
        while self.eat_sym(Sym::ColonColon) {
            if self.is_sym(Sym::LBrace) {
                self.sub(SyntaxKind::UseList, |p| {
                    p.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                        if p.is_sym(Sym::Star) {
                            return glob(p);
                        }
                        p.ident()?;
                        p.use_alias()
                    })
                })?;
                return self.expect_sym(Sym::Semi);
            }
            if self.is_sym(Sym::Star) {
                return glob(self);
            }
            self.ident()?;
        }
        self.use_alias()?;
        self.expect_sym(Sym::Semi)
    }

    /// `as name` after an imported item or module: the name the import binds instead of its
    /// own (reference.md §8.1); nothing when no `as` comes next.
    fn use_alias(&mut self) -> PResult<()> {
        if !self.is_kw("as") {
            return Ok(());
        }
        self.sub(SyntaxKind::UseAlias, |p| {
            p.bump_kw();
            if p.is_kw("_") {
                return p.err_here(
                    "`as _` imports nothing: Weir needs no `use` of a trait to call its methods, so drop the import",
                );
            }
            p.decl_name("import alias")
        })
    }

    /// The attributes before an item or a member, `#[…]` each, every one an `ItemAttr` node; the
    /// kinds written. An item takes any kind; a member (`member`) only an inline hint, and an
    /// inherent method `#[builtin]` too. A name of no kind, or not taken here, is `S-Parse`
    /// naming what is; a second `#[test]`, `#[builtin]` or `#[on_abort = …]` is `S-Parse`. A
    /// misplaced `#[test]` is S-Test's (systems.md §13.1) and every inline hint's place, form
    /// and number is S-Inline's, both reported after the parse.
    fn attrs(&mut self, member: bool) -> PResult<Vec<ItemAttr>> {
        let mut seen = Vec::new();
        while self.is_sym(Sym::Hash) && self.is_sym_at(1, Sym::LBracket) {
            let name = self.word_at(2);
            let taken = ItemAttr::from_name(name)
                .filter(|a| !member || a.is_hint() || *a == ItemAttr::Builtin);
            let Some(a) = taken else {
                self.bump();
                self.bump();
                let takes = match member {
                    false => {
                        "an item takes `#[test]`, `#[inline]`, `#[inline(always)]`, `#[inline(never)]`, `#[cold]`, `#[on_abort = f]` or `#[thread_local]`"
                    }
                    true => {
                        "a method or a clause takes `#[inline]`, `#[inline(always)]`, `#[inline(never)]` or `#[cold]`"
                    }
                };
                return match ItemAttr::from_name(name) {
                    Some(_) => self.err_here(format!("`#[{name}]` is not written here: {takes}")),
                    None if name.is_empty() => self.expected("an attribute name"),
                    None => self.err_here(format!("unknown attribute `{name}`: {takes}")),
                };
            };
            if !a.is_hint() && seen.contains(&a) {
                let at = self.span();
                self.bump();
                self.bump();
                return self.err(
                    Span {
                        lo: at.lo,
                        ..self.span()
                    },
                    format!("`#[{name}]` is written twice: an item takes each attribute once"),
                );
            }
            self.sub(SyntaxKind::ItemAttr, |p| {
                p.bump();
                p.expect_sym(Sym::LBracket)?;
                p.bump_kw();
                match a {
                    ItemAttr::OnAbort => {
                        p.expect_sym(Sym::Assign)?;
                        p.ident()?;
                    }
                    // Any word: the hint's form is S-Inline's (`#[inline(sometimes)]`).
                    ItemAttr::Inline if p.eat_sym(Sym::LParen) => {
                        p.ident()?;
                        p.expect_sym(Sym::RParen)?;
                    }
                    _ => {}
                }
                p.expect_sym(Sym::RBracket)
            })?;
            seen.push(a);
        }
        Ok(seen)
    }

    /// Whether a `use` starts here, after any attributes.
    fn at_use(&self) -> bool {
        let mut n = 0;
        while self.is_sym_at(n, Sym::Hash) && self.is_sym_at(n + 1, Sym::LBracket) {
            n += 2;
            while !self.is_sym_at(n, Sym::RBracket) {
                if matches!(self.peek_at(n).kind, TokenKind::Eof) {
                    return false;
                }
                n += 1;
            }
            n += 1;
        }
        self.word_at(n) == "use"
    }

    /// `[const] [unsafe]` before a `fn`, which its node keeps.
    fn fn_marks(&mut self) {
        let promised = |p: &Self, n| p.word_at(n) == "unsafe" && p.word_at(n + 1) == "fn";
        if self.is_kw("const") && (self.word_at(1) == "fn" || promised(self, 1)) {
            self.bump_kw();
        }
        if promised(self, 0) {
            self.bump_kw();
        }
    }

    pub(super) fn item(&mut self) -> PResult<SyntaxKind> {
        let attrs = self.attrs(false)?;
        let builtin = attrs.contains(&ItemAttr::Builtin);
        let public = self.eat_kw("pub");
        // `const fn` (R-Comptime clause 8): the `const` stays in the item's node.
        self.fn_marks();
        let at = if self.is_kw("export") { 2 } else { 0 };
        if attrs.contains(&ItemAttr::OnAbort) && self.word_at(at) != "struct" {
            return self.err_here("`#[on_abort = …]` applies only to struct declarations");
        }
        let storage = self.is_kw("static") || self.is_kw("extern") && self.word_at(1) == "static";
        if attrs.contains(&ItemAttr::ThreadLocal) && !storage {
            return self.err_here("`#[thread_local]` applies only to a `static`");
        }
        if builtin {
            // `#[builtin]` (surface.md §3 "Built-in declarations"): a bodiless `fn`, a `type`, a
            // prelude effect or a prelude handler's head, `pub`, since it is what std publishes
            // of the compiler and the prelude.
            if !public {
                return self.expected("`pub` after `#[builtin]`");
            }
            return match self.word() {
                "fn" => {
                    self.bump_kw();
                    self.builtin_fn_decl(false)?;
                    Ok(SyntaxKind::Fn)
                }
                "type" => {
                    self.bump_kw();
                    // A built-in type's own name, which `decl_name` reserves.
                    self.ident()?;
                    self.opt_tparams(TpSite::Plain)?;
                    self.expect_sym(Sym::Semi)?;
                    Ok(SyntaxKind::BuiltinType)
                }
                "effect" => {
                    self.bump_kw();
                    self.effect_decl()?;
                    Ok(SyntaxKind::Effect)
                }
                "handler" => {
                    self.bump_kw();
                    self.ident()?;
                    self.opt_tparams(TpSite::Plain)?;
                    self.expect_kw("for")?;
                    self.qual_name()?;
                    self.opt_targs()?;
                    self.expect_sym(Sym::Semi)?;
                    Ok(SyntaxKind::Handler)
                }
                _ => self.expected("a `fn`, `type`, `effect` or `handler` after `#[builtin]`"),
            };
        }
        let (kind, decl): (SyntaxKind, fn(&mut Self) -> PResult<()>) = match self.word() {
            "effect" => (SyntaxKind::Effect, Self::effect_decl),
            "limit" => (SyntaxKind::LimitItem, Self::limit_item),
            "row" => (SyntaxKind::RowItem, Self::row_item),
            "bound" => {
                let at = self.span();
                let msg = "a limit is declared `limit NAME = …;`: `bound` is its old keyword";
                self.old_form(at, msg, ("write `limit`", true), vec![(at, "limit".into())]);
                (SyntaxKind::LimitItem, Self::limit_item)
            }
            "struct" => (SyntaxKind::Struct, Self::struct_decl),
            "enum" => (SyntaxKind::Enum, Self::enum_decl),
            "fn" => {
                if !public {
                    self.value_name_at(1, "function");
                }
                (SyntaxKind::Fn, |p| p.fn_decl(false, false))
            }
            "export" => {
                self.bump_kw();
                if self.peek().text(self.src) != "\"C\"" {
                    return self.expected("the ABI string `\"C\"` after `export`");
                }
                self.bump();
                match self.word() {
                    "struct" => (SyntaxKind::Struct, Self::struct_decl),
                    "enum" => (SyntaxKind::Enum, Self::enum_decl),
                    "fn" => (SyntaxKind::Fn, |p| {
                        p.fn_head(false, false)?;
                        p.extern_link(false)?;
                        p.body()
                    }),
                    _ => {
                        return self.expected("`fn`, `struct` or `enum` after `export \"C\"`");
                    }
                }
            }
            "static" | "extern" if storage => {
                if self.is_kw("extern") {
                    self.bump_kw();
                }
                (SyntaxKind::Static, Self::static_decl)
            }
            "extern" => {
                // `extern "C" fn name`.
                if !public {
                    self.value_name_at(3, "function");
                }
                (SyntaxKind::Extern, Self::extern_decl)
            }
            "handler" => (SyntaxKind::Handler, Self::handler_decl),
            "trait" => (SyntaxKind::Trait, Self::trait_decl),
            "impl" if public => return self.err_here("`pub` is not written on `impl`"),
            "impl" => (SyntaxKind::Impl, Self::impl_decl),
            "const" => (SyntaxKind::Const, Self::const_decl),
            "type" => {
                return self.err_here(
                    "Weir has no type aliases: write the type itself, or a struct wrapping it",
                );
            }
            _ => {
                return self.expected(
                    "an item (`effect`, `limit`, `row`, `struct`, `enum`, `fn`, `extern`, `export`, `static`, `handler`, `trait`, `impl` or `const`)",
                );
            }
        };
        self.bump_kw();
        decl(self)?;
        Ok(kind)
    }

    /// A built-in's declaration after its `fn`: its name, type parameters, parameters (a
    /// receiver when `method`), result and row, and `;` where a body would be.
    fn builtin_fn_decl(&mut self, method: bool) -> PResult<()> {
        self.ident()?;
        self.opt_tparams(TpSite::Plain)?;
        self.params_with_recv(method, false)?;
        if self.eat_sym(Sym::Arrow) {
            self.ty()?;
        }
        self.opt_row()?;
        if self.is_sym(Sym::LBrace) {
            return self.err_here(
                "a `#[builtin]` declaration has no body: the compiler implements it; end it with `;`",
            );
        }
        self.expect_sym(Sym::Semi)
    }

    /// `{ member… }` of an effect, handler, trait or `impl`: each member recovers on its own.
    fn members(&mut self, mut member: impl FnMut(&mut Self)) -> PResult<()> {
        self.expect_sym(Sym::LBrace)?;
        while !self.eat_sym(Sym::RBrace) {
            if self.is_eof() {
                return self.expected("`}`");
            }
            member(self);
        }
        Ok(())
    }

    fn effect_decl(&mut self) -> PResult<()> {
        self.decl_name("effect")?;
        self.opt_tparams(TpSite::Effect)?;
        if self.eat_sym(Sym::Colon) {
            self.qual_name()?;
            while self.eat_sym(Sym::Plus) {
                self.qual_name()?;
            }
        }
        if self.is_kw("default") {
            self.effect_default()?;
        }
        self.members(|p| {
            p.doc_member(Self::recover_stmt, |p| {
                p.member_attrs(false)?;
                p.op_decl()?;
                Ok(SyntaxKind::Op)
            })
        })
    }

    /// `attrs` before a member that is no inherent method: `#[builtin]` is no attribute of it.
    fn member_attrs(&mut self, builtin: bool) -> PResult<bool> {
        let at = self.span();
        let attrs = self.attrs(true)?;
        let has = attrs.contains(&ItemAttr::Builtin);
        if has && !builtin {
            return self.err(
                at,
                "`#[builtin]` declares an item or an inherent method, never this member",
            );
        }
        Ok(has)
    }

    /// `default battr+` of an effect, before its body: each one of the six policy attributes,
    /// at most once (surface.md §3).
    fn effect_default(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::EffectDefault, |p| {
            p.bump_kw();
            let mut seen = Vec::new();
            loop {
                let w = p.word();
                if !POLICY_ATTRS.contains(&w) {
                    if seen.is_empty() {
                        return p.expected("a bound attribute (`shared`, `portable`, `any`, `migrates`, `local` or `cross`)");
                    }
                    return Ok(());
                }
                let (a, span) = p.ident()?;
                if seen.contains(&a) {
                    return p.err(span, format!("duplicate bound attribute `{a}`"));
                }
                seen.push(a);
            }
        })
    }

    fn op_decl(&mut self) -> PResult<()> {
        if Kind::from_name(self.word()).is_some() {
            self.kind()?;
        }
        self.expect_kw("fn")?;
        self.ident()?;
        self.comma_list(Sym::LParen, Sym::RParen, |p| {
            p.sub(SyntaxKind::OpParam, |p| {
                p.ident()?;
                p.expect_sym(Sym::Colon)?;
                if p.is_kw("held") && p.is_sym_at(1, Sym::LParen) {
                    // `held(g)`: the task joins the group of the op's parameter `g: &Group`
                    // (core.md R-Held clause 11).
                    p.bump_kw();
                    p.expect_sym(Sym::LParen)?;
                    p.ident()?;
                    p.expect_sym(Sym::RParen)?;
                } else if (p.is_kw("held") && matches!(p.word_at(1), "fn" | "for"))
                    || (p.is_kw("keep") && p.is_sym_at(1, Sym::Amp))
                {
                    p.bump_kw();
                }
                p.ty()
            })
        })?;
        if self.eat_sym(Sym::Arrow) {
            self.ty()?;
        }
        if self.is_kw("requires") {
            return self.err_here("an effect op takes no `requires`: its handlers' clauses are its bodies, and version 1 declares entry facts on functions only (R-EntryFact)");
        }
        self.opt_ensures()?;
        self.expect_sym(Sym::Semi)
    }

    /// `limit NAME = BEXPR;`, after `limit`. A component keyword names no limit: `within names …`
    /// would read as the component.
    fn limit_item(&mut self) -> PResult<()> {
        if BOUND_COMPONENTS.contains(&self.word()) {
            let w = self.word();
            return self.err_here(format!(
                "`{w}` is a limit component; it cannot name a limit"
            ));
        }
        self.decl_name("limit")?;
        self.expect_sym(Sym::Assign)?;
        self.bound_expr()?;
        self.expect_sym(Sym::Semi)
    }

    /// `Name = atoms;`, after `row`: the atoms are a row whose first token is `=`.
    fn row_item(&mut self) -> PResult<()> {
        self.decl_name("row")?;
        if !self.is_sym(Sym::Assign) {
            return self.expected("`=` after a named row's name");
        }
        self.row(|p| p.expect_sym(Sym::Assign))?;
        self.expect_sym(Sym::Semi)
    }

    /// `const NAME: ty = e;`, after `const`.
    pub(super) fn const_decl(&mut self) -> PResult<()> {
        self.decl_name("const")?;
        self.expect_sym(Sym::Colon)?;
        self.ty()?;
        self.expect_sym(Sym::Assign)?;
        self.expr()?;
        self.expect_sym(Sym::Semi)
    }

    fn type_attrs(&mut self, what: &str) -> PResult<()> {
        if !self.eat_sym(Sym::Colon) {
            return Ok(());
        }
        let mut seen = Vec::new();
        let mut has_destr = false;
        let mut has_align = false;
        // A tuple struct's attributes end at its `;` or its drop glue.
        while !self.is_sym(Sym::LBrace)
            && !self.is_sym(Sym::Semi)
            && !self.is_kw("invariant")
            && !self.is_kw("drop")
            && !self.is_eof()
        {
            if self.is_kw("align") && self.is_sym_at(1, Sym::LParen) {
                if has_align {
                    return self.err_here(format!("duplicate {what} attribute `align`"));
                }
                has_align = true;
                self.sub(SyntaxKind::AlignAttr, |p| {
                    p.bump_kw();
                    p.expect_sym(Sym::LParen)?;
                    if !matches!(p.peek().kind, TokenKind::Int(_, None)) {
                        return p.expected("an integer literal (the alignment)");
                    }
                    p.bump();
                    p.expect_sym(Sym::RParen)
                })?;
                continue;
            }
            if what == "struct" && self.is_kw("unsafe") {
                if seen.contains(&None) {
                    return self.err_here(format!("duplicate {what} attribute `unsafe portable`"));
                }
                seen.push(None);
                self.sub(SyntaxKind::UnsafePortable, |p| {
                    p.bump_kw();
                    p.expect_kw("portable")?;
                    p.opt_list(Sym::LParen, Sym::RParen, |p| p.ident().map(|_| ()))
                })?;
                continue;
            }
            let m = self.begin();
            let ident = self.ident();
            self.end(m, SyntaxKind::Attr);
            let (a, span) = ident?;
            match Attr::from_name(a) {
                Some(Attr::Forget | Attr::Destruct | Attr::Linear) => {
                    if has_destr {
                        return self.err(span, format!("duplicate {what} attribute `{a}`"));
                    }
                    has_destr = true;
                }
                Some(attr @ (Attr::Fix | Attr::Affine | Attr::Copy)) => {
                    if seen.contains(&Some(attr)) {
                        return self.err(span, format!("duplicate {what} attribute `{a}`"));
                    }
                    seen.push(Some(attr));
                }
                None => return self.err(span, format!("unknown {what} attribute `{a}`")),
            }
        }
        if !has_destr && !has_align && seen.is_empty() {
            return self.expected(&format!("{what} attribute"));
        }
        Ok(())
    }

    fn struct_decl(&mut self) -> PResult<()> {
        self.decl_name("struct")?;
        self.opt_tparams(TpSite::Plain)?;
        // `struct N(pub A, B): k;`: a tuple struct, its fields `_0`, `_1`, … (surface.md §3).
        let tuple = self.is_sym(Sym::LParen);
        if tuple {
            if self.is_sym_at(1, Sym::RParen) {
                return self.err_here(
                    "a struct with no fields is written with braces, `struct Name {}`, and its value `Name {}`",
                );
            }
            self.comma_list(Sym::LParen, Sym::RParen, |p| {
                p.doc_sub(SyntaxKind::TupleField, |p| {
                    p.eat_kw("pub");
                    p.item_ty()
                })
            })?;
        }
        self.type_attrs("struct")?;
        if tuple {
            if self.is_kw("invariant") {
                return self.err_here(
                    "a tuple struct takes no `invariant`, which names fields: give the fields names, `struct Name { a: A } invariant …`",
                );
            }
            if !self.is_kw("drop") {
                return self.expect_sym(Sym::Semi);
            }
        } else {
            self.opt_invariant()?;
            if self.is_sym(Sym::Semi) {
                return self.err_here(
                    "a struct with no fields is written with braces, `struct Name {}`, and its value `Name {}`",
                );
            }
            self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                p.doc_sub(SyntaxKind::Param, |p| {
                    p.eat_kw("pub");
                    p.defaulted_field("a struct field")
                })
            })?;
        }
        if self.is_kw("drop") {
            self.sub(SyntaxKind::DropGlue, |p| {
                p.bump_kw();
                p.opt_within()?;
                p.opt_row()?;
                p.body()
            })?;
        }
        Ok(())
    }

    fn enum_decl(&mut self) -> PResult<()> {
        self.decl_name("enum")?;
        self.opt_tparams(TpSite::Plain)?;
        self.type_attrs("enum")?;
        self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            p.doc_sub(SyntaxKind::Variant, |p| {
                // `from V(X)`: a conversion variant (surface.md §3); `from` is contextual.
                if p.is_kw("from") && p.peek_at(1).kind == TokenKind::Ident {
                    p.bump_kw();
                }
                p.decl_name("variant")?;
                if p.is_sym(Sym::LBrace) {
                    return p.variant_fields();
                }
                p.opt_list(Sym::LParen, Sym::RParen, Self::ty)
            })
        })
    }

    /// `{ f: A, g: B = e }` of a variant: a struct's fields, as visible as the enum.
    fn variant_fields(&mut self) -> PResult<()> {
        if self.is_sym_at(1, Sym::RBrace) {
            return self.err_here("a variant with no fields is its name alone, without braces");
        }
        self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            p.doc_sub(SyntaxKind::Param, |p| {
                if p.is_kw("pub") && !p.is_sym_at(1, Sym::Colon) {
                    let msg = "a variant's fields are as visible as its enum: drop the `pub`";
                    p.errors
                        .push(SurfaceError::new(SRule::Parse, p.span(), msg));
                    p.bump_kw();
                }
                p.defaulted_field("a variant's field")
            })
        })
    }

    /// `name: ty [= e]`, a field of `what`; `e` its default, a `const` (surface.md §3).
    fn defaulted_field(&mut self, what: &str) -> PResult<()> {
        self.field_named(what)?;
        if self.eat_sym(Sym::Assign) {
            self.expr()?;
        }
        Ok(())
    }

    /// A `fn` item or an impl's method; `trait_impl`: a method of `impl Tr for T`, which
    /// lowers to a clause of the trait's effect and takes no `requires` or `ensures`
    /// (R-EntryFact, R-EnsureFact, version 1).
    fn fn_decl(&mut self, allow_recv: bool, trait_impl: bool) -> PResult<()> {
        self.fn_head(allow_recv, trait_impl)?;
        self.body()
    }

    /// A function's declaration up to its body.
    fn fn_head(&mut self, allow_recv: bool, trait_impl: bool) -> PResult<()> {
        self.ident()?;
        self.opt_tparams(TpSite::Plain)?;
        self.params_with_recv(allow_recv, true)?;
        let mut ends_fn = None;
        if self.eat_sym(Sym::Arrow) {
            self.ty()?;
            ends_fn = self.ty_ending_in_fn();
        }
        if let Some(ret) = ends_fn
            && self.is_kw("within")
        {
            let msg = "this `within` follows a `fn` type whose limit slot is closed: parenthesise the return type to give the function a limit";
            let edits = vec![
                (self.point(ret.lo), "(".to_string()),
                (self.point(ret.hi), ")".to_string()),
            ];
            self.old_form(
                self.span(),
                msg,
                ("parenthesise the return type", true),
                edits,
            );
        }
        self.opt_within()?;
        self.opt_row()?;
        let requires = self.is_kw("requires").then(|| self.span());
        self.opt_requires()?;
        if trait_impl && let Some(at) = requires {
            let msg = "a trait impl's method takes no `requires`: it is a clause of the trait's effect, which version 1 gives no entry facts, so callers would not be held to it; state the precondition on a function or an inherent method the clause calls, or check it in the body";
            return self.err(at, msg);
        }
        let ensures = self.is_kw("ensures").then(|| self.span());
        self.opt_ensures()?;
        if trait_impl && let Some(at) = ensures {
            let msg = "a trait impl's method takes no `ensures`: it is a clause of the trait's effect, which owes the result facts the trait's method declares; declare them on the trait's method, or on a function or an inherent method the clause calls";
            return self.err(at, msg);
        }
        self.opt_where()
    }

    /// `requires A, B, …` after a `fn`'s row (R-EntryFact), when there is one.
    fn opt_requires(&mut self) -> PResult<()> {
        if !self.is_kw("requires") {
            return Ok(());
        }
        self.sub(SyntaxKind::Requires, |p| {
            p.bump_kw();
            p.fact_atoms()
        })
    }

    /// `ensures A, B, …` after a `fn`'s `requires` (R-EnsureFact), when there is one.
    fn opt_ensures(&mut self) -> PResult<()> {
        if !self.is_kw("ensures") {
            return Ok(());
        }
        self.sub(SyntaxKind::Ensures, |p| {
            p.bump_kw();
            p.ensure_atoms()
        })
    }

    /// `where X::A: bounds, …` after a `fn`'s `requires` (surface.md §10), when there is one: a
    /// bound on an associated type, which no type parameter list can write, or `X: bounds`.
    fn opt_where(&mut self) -> PResult<()> {
        if !self.is_kw("where") {
            return Ok(());
        }
        self.sub(SyntaxKind::Where, |p| {
            p.bump_kw();
            loop {
                p.sub(SyntaxKind::WherePred, |p| {
                    p.ident()?;
                    if p.eat_sym(Sym::ColonColon) {
                        p.ident()?;
                    }
                    p.expect_sym(Sym::Colon)?;
                    let mut seen = Vec::new();
                    let mut has_destr = false;
                    loop {
                        p.tbound(&mut seen, &mut has_destr)?;
                        if !p.eat_sym(Sym::Plus) {
                            return Ok(());
                        }
                    }
                })?;
                if !p.eat_sym(Sym::Comma) || p.is_sym(Sym::LBrace) {
                    return Ok(());
                }
            }
        })
    }

    /// `invariant A, B, …` after a `struct`'s attributes (R-Invariant), when there is one.
    fn opt_invariant(&mut self) -> PResult<()> {
        if !self.is_kw("invariant") {
            return Ok(());
        }
        self.sub(SyntaxKind::Invariant, |p| {
            p.bump_kw();
            p.fact_atoms()
        })
    }

    /// `link "sym"`, or `link *p` where `pointer`, when it comes next; whether it did.
    fn extern_link(&mut self, pointer: bool) -> PResult<bool> {
        if !self.is_kw("link") {
            return Ok(false);
        }
        self.sub(SyntaxKind::ExternLink, |p| {
            p.bump_kw();
            // `link *p`: through the pointer an extern's first parameter is.
            if pointer && p.eat_sym(Sym::Star) {
                p.ident()?;
                return Ok(());
            }
            if p.peek().kind != TokenKind::Str {
                return p.expected("a symbol string after `link`");
            }
            p.bump();
            Ok(())
        })?;
        Ok(true)
    }

    /// `NAME: ty [link "sym"];` after `static`.
    fn static_decl(&mut self) -> PResult<()> {
        self.decl_name("static")?;
        self.expect_sym(Sym::Colon)?;
        self.ty()?;
        if self.is_sym(Sym::Assign) {
            return self.err_here(
                "a `static` starts as zeros and takes no initialiser: what needs code is made at its first use",
            );
        }
        self.extern_link(false)?;
        self.expect_sym(Sym::Semi)
    }

    fn extern_decl(&mut self) -> PResult<()> {
        if self.peek().kind != TokenKind::Str {
            return self.expected("ABI string `\"C\"` or `\"C-unwind\"`");
        }
        let sp = self.span();
        let s = self.peek().text(self.src);
        self.bump();
        let inner = &s[1..s.len() - 1];
        if Abi::from_name(inner).is_none() {
            return self.err(sp, format!("unknown ABI {s}"));
        }
        self.expect_kw("fn")?;
        self.ident()?;
        self.comma_list(Sym::LParen, Sym::RParen, Self::param)?;
        if self.eat_sym(Sym::Arrow) {
            self.ty()?;
        }
        if self.is_kw("within") {
            let at = self.span();
            (self.errors).push(SurfaceError::new(
                SRule::Name,
                at,
                super::super::super::EXTERN_TAKES_NO_LIMIT,
            ));
            self.opt_within()?;
        }
        if self.is_kw("with") {
            self.sub(SyntaxKind::ExternRow, |p| {
                p.bump_kw();
                p.qual_name_list()
            })?;
        }
        // `;` for no model: an authority extern, whose model is a handler (W-Link clause 2).
        if self.extern_link(true)? && self.eat_sym(Sym::Semi) {
            return Ok(());
        }
        self.body()
    }

    /// `handler Name<T̄>(fields) [: attrs] for E<τ̄> [in c] [-> T] [with row] { … }`.
    fn handler_decl(&mut self) -> PResult<()> {
        self.decl_name("handler")?;
        self.opt_tparams(TpSite::Handler)?;
        self.opt_list(Sym::LParen, Sym::RParen, Self::field_param)?;
        if self.eat_sym(Sym::Colon) {
            let mut seen = Vec::new();
            while !self.is_kw("for") && !self.is_eof() {
                let m = self.begin();
                let r = (|| {
                    let (a, span) = self.ident()?;
                    if seen.contains(&a) {
                        return self.err(span, format!("duplicate handler attribute `{a}`"));
                    }
                    let other = match a {
                        "link" => Some("model"),
                        "model" => Some("link"),
                        _ => None,
                    };
                    if let Some(o) = other.filter(|o| seen.contains(o)) {
                        let msg = format!("a handler is `{o}` or `{a}`, not both");
                        return self.err(span, msg);
                    }
                    seen.push(a);
                    if HANDLER_ATTRS.contains(&a) {
                        Ok(())
                    } else {
                        self.err(span, format!("unknown handler attribute `{a}`"))
                    }
                })();
                self.end(m, SyntaxKind::HandlerAttr);
                r?;
            }
            if seen.is_empty() {
                return self.expected("handler attribute");
            }
        }
        self.expect_kw("for")?;
        self.qual_name()?;
        self.opt_targs()?;
        if self.eat_kw("in") {
            self.sub(SyntaxKind::HandlerServes, Self::name)?;
        }
        if self.eat_sym(Sym::Arrow) {
            self.ty()?;
        }
        self.opt_within()?;
        self.opt_row()?;
        self.members(|p| {
            p.doc_member(Self::recover_stmt, |p| {
                p.member_attrs(false)?;
                if p.is_sym(Sym::DotDot) {
                    p.forward()?;
                    Ok(SyntaxKind::Forward)
                } else if p.is_kw("finally") {
                    p.finally_decl()?;
                    Ok(SyntaxKind::Finally)
                } else {
                    p.clause_decl()?;
                    Ok(SyntaxKind::Clause)
                }
            })
        })
    }

    fn finally_decl(&mut self) -> PResult<()> {
        self.bump_kw();
        if self.eat_sym(Sym::LBracket) {
            self.ident()?;
            self.expect_sym(Sym::RBracket)?;
        }
        self.body()?;
        if self.is_kw("finally") {
            return self.err_here("a handler has at most one `finally` block");
        }
        if !self.is_sym(Sym::RBrace) && !self.is_sym(Sym::DotDot) {
            return self.expected("`}` or `..` (`finally` comes after every clause)");
        }
        Ok(())
    }

    /// `..c`, which ends its handler (surface.md §3 "Forwarding").
    fn forward(&mut self) -> PResult<()> {
        self.bump();
        if self.peek().kind != TokenKind::Ident {
            return self.expected("the capability the other operations go to, `..Fs`");
        }
        self.qual_name()?;
        if !self.is_sym(Sym::RBrace) {
            return self.expected("`}` (`..` comes last in a handler)");
        }
        Ok(())
    }

    /// `[kind] fn op(params) [cont k] { … }`, or the generic clause of an effect-generic
    /// handler, `fn _<tparams>(op: Op, args: A) -> R { … }` (surface.md §3): only `_` takes type
    /// parameters and a result type.
    fn clause_decl(&mut self) -> PResult<()> {
        if Kind::from_name(self.word()).is_some() && self.word_at(1) == "fn" {
            self.kind()?;
        }
        self.expect_kw("fn")?;
        let (name, _) = self.ident()?;
        let generic = name == "_";
        if !generic && self.is_sym(Sym::Lt) {
            return self.err_here("only the generic clause `_` takes type parameters");
        }
        self.opt_tparams(TpSite::Plain)?;
        self.comma_list(Sym::LParen, Sym::RParen, Self::clause_param)?;
        if self.is_sym(Sym::Arrow) {
            if !generic {
                let msg = "a clause writes no result type (it is the op's); only the generic clause `_` does";
                return self.err_here(msg);
            }
            self.bump();
            self.ty()?;
        }
        if self.eat_kw("cont") {
            self.ident()?;
        }
        self.body()
    }

    fn trait_decl(&mut self) -> PResult<()> {
        self.decl_name("trait")?;
        self.opt_tparams(TpSite::Plain)?;
        self.members(|p| {
            p.doc_member(Self::recover_stmt, |p| {
                p.member_attrs(false)?;
                if p.eat_kw("type") {
                    p.decl_name("associated type")?;
                    p.expect_sym(Sym::Semi)?;
                    return Ok(SyntaxKind::AssocType);
                }
                if p.is_kw("row") && p.peek_at(1).kind == TokenKind::Ident {
                    p.bump_kw();
                    p.decl_name("associated row")?;
                    p.expect_sym(Sym::Semi)?;
                    return Ok(SyntaxKind::AssocRow);
                }
                if p.is_kw("const") && p.word_at(1) == "fn" {
                    return p.err_here("a trait method takes no `const`: another package's `const` calls a `pub const fn`, which a trait's method is not");
                }
                if p.eat_kw("const") {
                    p.decl_name("const")?;
                    p.expect_sym(Sym::Colon)?;
                    p.ty()?;
                    if p.eat_sym(Sym::Assign) {
                        p.expr()?;
                    }
                    p.expect_sym(Sym::Semi)?;
                    return Ok(SyntaxKind::Const);
                }
                if p.is_kw("unsafe") {
                    return p.err_here(TRAIT_UNSAFE);
                }
                p.expect_kw("fn")?;
                p.ident()?;
                p.opt_tparams(TpSite::Plain)?;
                p.params_with_recv(true, false)?;
                if p.eat_sym(Sym::Arrow) {
                    p.ty()?;
                }
                let terminates = p.span();
                let terminates = p.eat_kw("terminates").then_some(terminates);
                p.opt_within()?;
                p.opt_row()?;
                let requires = p.is_kw("requires");
                p.opt_requires()?;
                p.opt_ensures()?;
                let wheres = p.is_kw("where");
                p.opt_where()?;
                if p.is_sym(Sym::LBrace) {
                    if let Some(at) = terminates {
                        return p.err(at, "a provided method is not `terminates`: only a required one is");
                    }
                    p.body()?;
                    return Ok(SyntaxKind::ImplMethod);
                }
                if requires || wheres {
                    let msg = "a required trait method takes no `requires` and no `where`: bound its type parameters in place (`fn from_iter<I: Iterator<Item = T>>(iter: I) -> Self;`), or give it a body to make it a provided method";
                    return p.err_here(msg);
                }
                p.expect_sym(Sym::Semi)?;
                Ok(SyntaxKind::TraitMethod)
            })
        })
    }

    /// After `impl`: `[<σ̄>] [H<σ̄>] [Tr<τ̄> for] ty`, then the methods or `= H;`.
    fn impl_decl(&mut self) -> PResult<()> {
        let outer = self.is_sym(Sym::Lt);
        self.opt_tparams(TpSite::Plain)?;
        if self.has_impl_name() {
            if outer {
                return self.err_here("a named impl writes its type parameters after its name");
            }
            self.sub(SyntaxKind::ImplName, |p| {
                p.decl_name("impl")?;
                p.opt_tparams(TpSite::Plain)
            })?;
        }
        let trait_impl = self.has_trait_for();
        if trait_impl {
            self.sub(SyntaxKind::ImplTrait, |p| {
                p.qual_name()?;
                p.opt_targs()?;
                p.expect_kw("for")
            })?;
        }
        self.ty()?;
        if self.is_sym(Sym::Assign) {
            self.sub(SyntaxKind::ImplAlias, |p| {
                p.bump();
                p.qual_name()
            })?;
            return self.expect_sym(Sym::Semi);
        }
        self.members(|p| {
            p.doc_member(Self::recover_stmt, |p| {
                let at = p.span();
                let builtin = p.member_attrs(true)?;
                if builtin && trait_impl {
                    return p.err(at, "`#[builtin]` declares an inherent method, never a trait impl's");
                }
                if builtin {
                    p.expect_kw("pub")?;
                    p.expect_kw("fn")?;
                    p.builtin_fn_decl(true)?;
                    return Ok(SyntaxKind::ImplMethod);
                }
                if p.eat_kw("type") {
                    p.decl_name("associated type")?;
                    p.expect_sym(Sym::Assign)?;
                    p.ty()?;
                    p.expect_sym(Sym::Semi)?;
                    return Ok(SyntaxKind::AssocType);
                }
                p.eat_kw("pub");
                if p.is_kw("const") && p.word_at(1) == "fn" && trait_impl {
                    return p.err_here("a trait impl's method takes no `const`: another package's `const` calls a `pub const fn`, which a clause of the trait's effect is not");
                }
                if p.is_kw("unsafe") && trait_impl {
                    return p.err_here(TRAIT_UNSAFE);
                }
                p.fn_marks();
                if p.eat_kw("const") {
                    p.const_decl()?;
                    return Ok(SyntaxKind::Const);
                }
                p.expect_kw("fn")?;
                p.fn_decl(true, trait_impl)?;
                Ok(SyntaxKind::ImplMethod)
            })
        })
    }

    /// Lookahead in `impl`: whether `Ident [<...>] Ident` (an impl's name, then its trait)
    /// starts here.
    fn has_impl_name(&self) -> bool {
        if self.peek().kind != TokenKind::Ident || type_keyword(self.word()) {
            return false;
        }
        let n = self.path_end(0);
        let after = match self.angle_end(n) {
            Some(n) => n + 1,
            None => n,
        };
        let w = self.word_at(after);
        !w.is_empty() && w != "for" && w != "in"
    }

    /// The offset just past `ident (:: ident)*` starting at offset `n`.
    fn path_end(&self, mut n: usize) -> usize {
        n += 1;
        while self.is_sym_at(n, Sym::ColonColon) && self.peek_at(n + 1).kind == TokenKind::Ident {
            n += 2;
        }
        n
    }

    /// The offset of the `>` closing a `<` at offset `n`, when one is there; a `drops {…}`
    /// bound's braces lie inside.
    fn angle_end(&self, n: usize) -> Option<usize> {
        if !self.is_sym_at(n, Sym::Lt) {
            return None;
        }
        let mut n = n;
        let mut depth = 0i32;
        while self.pos + n < self.non_trivia.len() {
            match &self.peek_at(n).kind {
                TokenKind::Sym(Sym::Lt) => depth += 1,
                TokenKind::Sym(Sym::Gt) => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(n);
                    }
                }
                TokenKind::Sym(Sym::LBrace) if self.word_at(n.saturating_sub(1)) != "drops" => {
                    return None;
                }
                TokenKind::Sym(Sym::Semi) | TokenKind::Eof => return None,
                _ => {}
            }
            n += 1;
        }
        None
    }

    /// Lookahead in `impl`: whether `path [<...>] for` precedes the target type.
    fn has_trait_for(&self) -> bool {
        if self.peek().kind != TokenKind::Ident || type_keyword(self.word()) {
            return false;
        }
        let n = self.path_end(0);
        match self.angle_end(n) {
            Some(n) => self.word_at(n + 1) == "for",
            None => self.word_at(n) == "for",
        }
    }
}
