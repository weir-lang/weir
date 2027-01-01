//! A name or a path in expression position, dispatched by what it resolves to: `self`, a local,
//! a variant (`construct`), a `const`, a `comptime for` binder, a capability used as a value, a
//! function item (the closure over its parameters); an integer type's bound (`arith`), an
//! inherent or associated const (`calls`).

use super::*;

impl<'a> BodyLowerer<'a> {
    /// A name: `self`, a local, a nullary variant, a `const`, or a capability used as a value.
    pub(super) fn lower_name(
        &mut self,
        id: &ast::Ident,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if id.name == "self" {
            if self.local_key(id) == SELF_PARAM
                && let Some(Local { ty, core, .. }) = self.local(SELF_PARAM).cloned()
            {
                self.caps.mark_moved(&core);
                self.unify_expected(expected, &ty);
                return self.typed(ExprKind::Var(core), span, ty);
            }
            // A handler's state is no value: Core W types `self` whole as an error, and
            // the `Field` arm reads `self.f` from the clause context.
            let ty = self.self_ty.as_ref().map_or(ITy::Error, ITy::from_ty);
            return self.typed(ExprKind::Var("self".into()), span, ty);
        }
        if let Some(Local { ty, core, .. }) = self.use_local(id) {
            self.caps.mark_moved(&core);
            self.unify_expected(expected, &ty);
            return self.typed(ExprKind::Var(core), span, ty);
        }
        let resolved_item = self.env.lookup_in_file(id.span.file, id);
        if resolved_item.is_none() && self.env.report.ambiguous_at(id.span) {
            return self.error_node(span);
        }
        if resolved_item.as_deref().is_none_or(|c| *c == id.name)
            && let Some(exp) = expected.map(|t| self.infer.resolve(t))
            && let Some(e) = self.env.shadowed_variant(id, &exp)
        {
            self.errors.push(e);
            return self.error_node(span);
        }
        let v_lookup = resolved_item.as_deref().unwrap_or(&id.name);
        let unseen =
            resolved_item.is_none() && self.env.scope.root_item_unseen(id.span.file, &id.name);
        if !unseen && self.env.decls.is_variant(v_lookup) {
            return self.lower_variant_construct(
                v_lookup,
                None,
                None,
                &[],
                true,
                None,
                span,
                expected,
            );
        }
        if let Some(core) = resolved_item.as_deref()
            && self.env.decls.has_const(core)
        {
            return self.lower_const_use(core, span, expected);
        }
        // A `static`'s name is its address.
        if let Some(core) = resolved_item.as_deref()
            && self.env.decls.is_static(core)
        {
            return self.lower_fn_call(core, None, None, &[], span, expected);
        }
        self.use_cap(&id.name, id.span);
        if let Some(b) = self.reflect_binder(&id.name) {
            let (target, field) = (b.target(), b.field);
            self.env.nav.record_use(id.span, target);
            // What each kind of binder is written in (W-FieldLoop clauses 4–6); a variant
            // binder's value is its variant, built by a reflected literal (clause 5).
            let msg = if field {
                format!(
                    "`{0}` is a field binder: write `x.[{0}]`, `{0}.name` or `{0}.index`",
                    id.name
                )
            } else {
                format!(
                    "`{0}` is a variant binder: write `[{0}](p)`, `{0}.fields()`, `{0}.name` or `{0}.index`; the variant itself is `[{0}] {{}}` where no variant of the type has a payload field, else `[{0}] {{ [f]: e }}` builds it from a value per field",
                    id.name
                )
            };
            self.err(SRule::Type, id.span, msg);
            return self.error_node(span);
        }
        // If it's a capability in scope used as a value, pass it through so Core W reports R-Cap/R-NoMove
        if let Some(c) = self.caps.lookup_by_name(&id.name) {
            let core = c.arg_kind.to_string();
            let msg = format!("`{}` is not a value in scope", id.name);
            self.env.report.no_field(span, msg);
            return self.typed(ExprKind::Var(core), span, ITy::Error);
        }
        // A variant of the expected enum no name in scope is (decision 4295).
        let path = std::slice::from_ref(id);
        if let Some(exp) = expected.map(|t| self.infer.resolve(t))
            && let Some((_, core)) = self.env.variant_of_type(path, &exp)
        {
            return self.lower_variant_construct(
                &core,
                None,
                None,
                &[],
                true,
                None,
                span,
                expected,
            );
        }
        // A function item named as a value is the closure `|a…| f(a…)` over its parameters
        // (surface.md §5, decision 9274): Core W has no function values. A tuple struct's name
        // is the closure `|a…| N(a…)` over its fields, as Rust's constructor is a function;
        // `Self` in its `impl` too, as `Self(a…)` is.
        let self_struct = (id.name == "Self").then(|| self.self_struct()).flatten();
        if let Some(core) = resolved_item.as_deref().or(self_struct.as_deref())
            && let Some(n) = (self.env.decls.fn_sig(core).map(|sig| sig.params.len()))
                .or_else(|| self.env.decls.tuple_arity(core))
        {
            let at = |name: String| ast::Ident {
                name,
                span: id.span,
            };
            let names: Vec<_> = (0..n).map(|i| at(format!("__f{i}"))).collect();
            let params = (names.iter())
                .map(|name| ast::Param {
                    name: name.clone(),
                    ty: None,
                    out: false,
                    mutable: false,
                    public: false,
                    default: None,
                    span: id.span,
                })
                .collect();
            let args = (names.into_iter())
                .map(|name| ast::Expr {
                    kind: ast::ExprKind::Name(name),
                    span,
                })
                .collect();
            let callee = ast::Expr {
                kind: ast::ExprKind::Name(id.clone()),
                span,
            };
            let call = ast::ExprKind::Call {
                callee: Box::new(callee),
                targs: None,
                caps: None,
                args,
            };
            let closure = ast::Expr {
                kind: ast::ExprKind::Closure {
                    rparams: Vec::new(),
                    params,
                    ret: None,
                    row: Vec::new(),
                    body: Box::new(ast::Expr { kind: call, span }),
                    moves: Vec::new(),
                },
                span,
            };
            return self.lower_expr(&closure, expected);
        }
        let hint = self.env.variant_hint(path);
        let msg = format!("`{}` is not in scope{hint}", id.name);
        // The name of a `pub` item of std's or of a loaded module: reported once per file, naming
        // its `use` when nothing of that name is in scope (`Env::unresolved`).
        if hint.is_empty() && self.env.has_import(id) {
            self.env.unresolved(id, msg);
        } else {
            self.err(SRule::Name, id.span, msg);
        }
        (
            self.mk(ExprKind::Var(id.name.clone()), span, ITy::Error),
            ITy::Error,
        )
    }

    /// A path: an integer type's bound, an associated const, a variant or a `const`.
    pub(super) fn lower_path(
        &mut self,
        path: &[ast::Ident],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let [ty_id, name] = path
            && let Some(r) = self.lower_int_bound(ty_id, name, span, expected)
        {
            return r;
        }
        // An inherent associated const before a trait's of the same name, as Rust resolves them.
        if let [ty_id, name] = path
            && let Some(core) = self.inherent_const(ty_id, name)
        {
            return self.lower_const_use(&core, span, expected);
        }
        if let [ty_id, name] = path
            && let Some(r) = self.lower_assoc_const(ty_id, name, span, expected)
        {
            return r;
        }
        if let Some((_, vname)) = self.resolve_variant_path(path) {
            return self.lower_variant_construct(
                &vname,
                None,
                None,
                &[],
                true,
                None,
                span,
                expected,
            );
        }
        if let Some(exp) = expected.map(|t| self.infer.resolve(t))
            && let Some((_, core)) = self.env.variant_of_type(path, &exp)
        {
            return self.lower_variant_construct(
                &core,
                None,
                None,
                &[],
                true,
                None,
                span,
                expected,
            );
        }
        if let [en, _] = path
            && !self.env.peek_variant_path(path)
        {
            let hint = self.env.variant_hint(path);
            if !hint.is_empty() {
                self.err(
                    SRule::Name,
                    en.span,
                    format!("`{}` is not in scope{hint}", en.name),
                );
                return self.error_node(span);
            }
        }
        if let Some(last) = self.resolve_item_path(path) {
            if self.env.decls.has_const(&last.name) {
                return self.lower_const_use(&last.name, span, expected);
            }
            if self.env.decls.is_static(&last.name) {
                return self.lower_fn_call(&last.name, None, None, &[], span, expected);
            }
            let name = last.name.clone();
            let span_last = last.span;
            self.err(SRule::Name, span_last, format!("`{name}` is not a value"));
        }
        self.error_node(span)
    }

    /// `T::N` or `Self::N` naming an associated const of `T`'s inherent `impl`: its Core W name,
    /// visibility checked. `None`, reporting nothing, when `T` has no such const.
    fn inherent_const(&mut self, ty_id: &ast::Ident, name: &ast::Ident) -> Option<String> {
        let declared =
            (self.env.decls.all_inherent_consts()).any(|(_, cs)| cs.contains_key(&name.name));
        if !declared {
            return None;
        }
        let head = match ty_id.name.as_str() {
            "Self" => self.self_head()?,
            t if builtin_type(t) && !self.env.names_item(ty_id.span.file, ty_id) => t.to_string(),
            _ => self.env.lookup_in_file(ty_id.span.file, ty_id)?,
        };
        let consts = self.env.decls.inherent_consts(&head)?;
        if !consts.contains_key(&name.name) {
            return None;
        }
        let file = ty_id.span.file;
        Some((self.env.resolve_method(file, &head, &ty_id.name, name)?).name)
    }
}
