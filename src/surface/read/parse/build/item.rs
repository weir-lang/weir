//! The file and its items in the typed view, from their nodes: `use` declarations, effects,
//! bounds, structs and enums, functions, externs, handlers, traits and impls. They call the
//! builder's tokens and types (`build.rs`) and the expressions (`expr.rs`).

use super::*;

/// Why an inline hint is refused on a `#[builtin]` declaration (S-Inline).
const BUILTIN: &str = "a `#[builtin]` declaration: the compiler implements it, so native code has no Weir body of it to inline or keep out of line";
/// On an `extern` function, linked or not (ruling 6 of round r14255).
const EXTERN: &str = "an `extern` function: its body stands for foreign code: where the program links it the body is not compiled at all, and whether a build links it is the build's choice, so a hint there could mean something in one build and nothing in another";
/// On a `const`, a module's or an associated one.
const CONST: &str = "a `const`, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own";
/// On an associated type.
const ASSOC_TYPE: &str = "an associated type, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own";

impl<'s> Builder<'s> {
    pub(super) fn file(&self, n: &Node, bodies: Bodies) -> File {
        let mut uses = Vec::new();
        let mut items = Vec::new();
        self.hide_types(n);
        for ch in n.child_nodes() {
            match ch.kind {
                SyntaxKind::Use => {
                    self.hint(ch, Some("a `use`, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own"));
                    uses.push(self.use_decl(ch));
                }
                SyntaxKind::Effect
                | SyntaxKind::LimitItem
                | SyntaxKind::RowItem
                | SyntaxKind::Struct
                | SyntaxKind::Enum
                | SyntaxKind::Fn
                | SyntaxKind::BuiltinType
                | SyntaxKind::Extern
                | SyntaxKind::Static
                | SyntaxKind::Handler
                | SyntaxKind::Trait
                | SyntaxKind::Impl
                | SyntaxKind::Const => items.push(self.item(ch, items.len())),
                _ => {}
            }
        }
        items.extend(self.lifted.take());
        File {
            file: self.file,
            uses,
            items,
            bodies,
            refused: self.refused.take(),
        }
    }

    /// Notes the built-in types' names the file under `n` gives a type of its own, or imports
    /// from a module outside std, whose `#[builtin]` types are the built-in ones.
    fn hide_types(&self, n: &Node) {
        let mut hidden = self.hidden.borrow_mut();
        for ch in n.child_nodes() {
            match ch.kind {
                SyntaxKind::Struct | SyntaxKind::Enum => {
                    let name = self.first_ident(ch).name;
                    hidden.extend(super::super::hidable_type(&name).then_some(name));
                }
                SyntaxKind::Use => {
                    let u = self.use_decl(ch);
                    let named = match u.names {
                        UseNames::Module(_) => Vec::new(),
                        UseNames::One(n) => vec![n],
                        UseNames::List(ns) => ns,
                    };
                    if u.path.first().is_some_and(|p| p.name != "std") {
                        let names = named.iter().map(|n| n.bound().name.clone());
                        hidden.extend(names.filter(|n| super::super::hidable_type(n)));
                    }
                }
                _ => {}
            }
        }
    }

    fn use_decl(&self, n: &Node) -> Use {
        // Direct ident tokens after `use` are path segments (or path + single name).
        let mut segs = self.ident_toks(n);
        let alias =
            |m: &Node| (m.child_node(SyntaxKind::UseAlias)).and_then(|a| self.ident_toks(a).pop());
        let names = if let Some(list) = n.child_node(SyntaxKind::UseList) {
            // Each name, and the `as` after it.
            let mut names: Vec<UseName> = Vec::new();
            for c in &list.children {
                match c {
                    Child::Token(t) if t.kind == TokenKind::Ident => names.push(UseName {
                        name: self.ident_tok(t),
                        alias: None,
                    }),
                    // A list's only nodes are its aliases (`parse::use_alias`).
                    Child::Node(a) => {
                        if let Some(last) = names.last_mut() {
                            last.alias = self.ident_toks(a).pop();
                        }
                    }
                    _ => {}
                }
            }
            UseNames::List(names)
        } else if segs.len() > 1 {
            let name = segs.pop().expect("a path has a segment");
            UseNames::One(UseName {
                name,
                alias: alias(n),
            })
        } else {
            UseNames::Module(alias(n))
        };
        Use {
            path: segs,
            names,
            span: n.span(self.file),
        }
    }

    pub(super) fn item(&self, n: &Node, index: usize) -> Item {
        // A reached std item must elaborate identically when built without its siblings.
        self.cmp_temps.set(0);
        let public = self.has_kw(n, "pub");
        let builtin = n.has_attr(self.src, ItemAttr::Builtin);
        let refusal = match n.kind {
            _ if builtin => Some(BUILTIN),
            SyntaxKind::Fn => None,
            SyntaxKind::Extern => Some(EXTERN),
            SyntaxKind::Effect => Some(
                "an effect, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own; write it before the clause of the handler it is for",
            ),
            SyntaxKind::LimitItem => Some(
                "a limit, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own",
            ),
            SyntaxKind::RowItem => Some(
                "a named row, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own",
            ),
            SyntaxKind::Struct => Some(
                "a struct, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own",
            ),
            SyntaxKind::Enum => Some(
                "an enum, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own",
            ),
            SyntaxKind::Handler => Some(
                "a handler, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own; write it before the clause it is for",
            ),
            SyntaxKind::Trait => Some(
                "a trait, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own; write it before the provided method it is for",
            ),
            SyntaxKind::Impl => Some(
                "an `impl` block, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own; write it before the method it is for",
            ),
            SyntaxKind::Static => Some(
                "a `static`, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own",
            ),
            _ => Some(CONST),
        };
        if let Some(why) = refusal {
            self.hint(n, Some(why));
        }
        let kind = match n.kind {
            _ if builtin => ItemKind::Builtin(self.builtin_decl(n)),
            SyntaxKind::Effect => ItemKind::Effect(self.effect_decl(n)),
            SyntaxKind::LimitItem => ItemKind::Limit(self.limit_item(n)),
            SyntaxKind::RowItem => ItemKind::Row(RowItem {
                name: self.first_ident(n),
                atoms: self.row_in(n),
            }),
            SyntaxKind::Struct => ItemKind::Struct(self.struct_decl(n)),
            SyntaxKind::Enum => ItemKind::Enum(self.enum_decl(n)),
            SyntaxKind::Fn => ItemKind::Fn(self.fn_decl(n)),
            SyntaxKind::Extern => ItemKind::Extern(self.extern_decl(n)),
            SyntaxKind::Static => ItemKind::Extern(self.static_decl(n)),
            SyntaxKind::Handler => ItemKind::Handler(self.handler_decl(n)),
            SyntaxKind::Trait => ItemKind::Trait(self.trait_decl(n)),
            SyntaxKind::Impl => ItemKind::Impl(self.impl_decl(n)),
            SyntaxKind::Const => ItemKind::Const(self.const_decl(n, index)),
            _ => unreachable!("unexpected item kind {:?}", n.kind),
        };
        let test = (n.attrs(self.src))
            .find(|(k, _)| *k == ItemAttr::Test)
            .map(|(_, a)| a.span(self.file));
        // A leading inline hint is outside the item's text, as Core W's is (syntax.md): its
        // spans count from the token after it, so a hint edit moves none of them and the check
        // memo reuses its check.
        let mut span = n.span(self.file);
        let after_hints = (n.children.iter()).find_map(|c| match c {
            Child::Token(t) if t.is_trivia() => None,
            Child::Token(t) => Some(t.lo),
            Child::Node(a) if a.kind == SyntaxKind::ItemAttr => {
                let hint = a.tokens().nth(2).map(|t| self.text(t));
                (!matches!(hint, Some("inline" | "cold"))).then_some(a.lo)
            }
            Child::Node(m) => Some(m.lo),
        });
        span.lo = after_hints.unwrap_or(span.lo);
        Item {
            public,
            test,
            kind,
            span,
        }
    }

    /// A `#[builtin]` function, method, type, effect or handler: `n` holds its attribute.
    fn builtin_decl(&self, n: &Node) -> BuiltinDecl {
        let (_, attr) = (n.attrs(self.src))
            .find(|(k, _)| *k == ItemAttr::Builtin)
            .expect("a #[builtin] node");
        let form = match n.kind {
            SyntaxKind::BuiltinType => BuiltinForm::Type,
            SyntaxKind::Effect => BuiltinForm::Effect,
            SyntaxKind::Handler => BuiltinForm::Handler,
            _ => BuiltinForm::Fn {
                recv: n.child_node(SyntaxKind::Recv).is_some(),
                params: n.child_nodes_of(SyntaxKind::Param).count(),
            },
        };
        BuiltinDecl {
            name: self.first_ident(n),
            form,
            attr: attr.span(self.file),
        }
    }

    fn effect_decl(&self, n: &Node) -> Effect {
        let name = self.first_ident(n);
        let parents = self.qual_names_in(n);
        let tparams = self.tparams_in(n);
        let default = (n.child_node(SyntaxKind::EffectDefault)).map(|d| self.bound_decl(d));
        let ops = n
            .child_nodes_of(SyntaxKind::Op)
            .map(|op| {
                self.hint(op, Some("an effect's op, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own; write it before the clause of the handler it is for"));
                self.op_decl(op, &tparams)
            })
            .collect();
        Effect {
            name,
            tparams,
            parents,
            default,
            ops,
        }
    }

    fn op_decl(&self, n: &Node, tparams: &[TParam]) -> Op {
        let kind = self.kind_kw(n);
        let name = self.first_ident(n);
        let params: Vec<OpParam> = n
            .child_nodes_of(SyntaxKind::OpParam)
            .map(|p| {
                let pname = self.first_ident(p);
                let held = self.has_kw(p, "held");
                let keep = self.has_kw(p, "keep");
                // `held(g)`: the second of the parameter's own identifiers.
                let group = self.ident_toks(p).into_iter().nth(1);
                let ty = self.ty(p.child_node(SyntaxKind::Ty).unwrap());
                OpParam {
                    name: pname,
                    held,
                    group,
                    keep,
                    ty,
                    span: p.span(self.file),
                }
            })
            .collect();
        let ret = n.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
        let value = |x: &str| params.iter().any(|p| p.name.name == x);
        let tparam = |x: &str| tparams.iter().any(|t| t.name.name == x);
        let ensures = self.ensures(n.child_node(SyntaxKind::Ensures), &value, &tparam);
        Op {
            kind,
            name,
            params,
            ret,
            ensures,
            span: n.span(self.file),
        }
    }

    fn limit_item(&self, n: &Node) -> Limit {
        let name = self.first_ident(n);
        let expr = self.bound_expr(n.child_node(SyntaxKind::BoundExpr).unwrap());
        Limit { name, expr }
    }

    /// The item's index, unlike its byte offset, survives formatting and inline hints.
    fn const_decl(&self, n: &Node, index: usize) -> Const {
        let mut name = self.first_ident(n);
        let lifted = (name.name == "_").then(|| {
            name.name = format!("check__{index}");
            Lifted {
                shown: "_".to_string(),
                from: LiftedFrom::Check,
            }
        });
        self.const_item(n, name, lifted)
    }

    /// The `const` node `n` declares, named `name`.
    pub(super) fn const_item(&self, n: &Node, name: Ident, lifted: Option<Lifted>) -> Const {
        let ty = Some(self.ty(n.child_node(SyntaxKind::Ty).unwrap()));
        let init_node = (n.child_nodes())
            .find(|c| !matches!(c.kind, SyntaxKind::Ty | SyntaxKind::ItemAttr))
            .unwrap();
        Const {
            name,
            ty,
            init: self.expr(init_node),
            span: n.span(self.file),
            lifted,
        }
    }

    fn attrs_in(&self, n: &Node) -> Vec<(Attr, Span)> {
        n.child_nodes_of(SyntaxKind::Attr)
            .map(|a| {
                let t = a.tokens().next().expect("an attribute name");
                let attr = Attr::from_name(self.text(t)).expect("the parser checked it");
                (attr, t.span(self.file))
            })
            .collect()
    }

    /// `align(N)` among a struct's or enum's attributes.
    fn align_in(&self, n: &Node) -> Option<crate::syntax::Align> {
        let a = n.child_node(SyntaxKind::AlignAttr)?;
        let n = a.tokens().find_map(|t| match t.kind {
            TokenKind::Int(v, _) => Some(v),
            _ => None,
        })?;
        Some(crate::syntax::Align {
            n,
            span: a.span(self.file),
        })
    }

    fn struct_decl(&self, n: &Node) -> Struct {
        let on_abort = (n.attrs(self.src))
            .find(|(k, _)| *k == ItemAttr::OnAbort)
            .map(|(_, a)| self.first_ident(a));
        let name = self.first_ident(n);
        let tparams = self.tparams_in(n);
        let attrs = self.attrs_in(n);
        // `struct N(pub A, B);`: the fields `_0`, `_1`, … (surface.md §3), each named where its
        // type starts, so a field's uses reach its declaration.
        let positional = (n.child_nodes_of(SyntaxKind::TupleField).enumerate()).map(|(i, f)| {
            let ty = f.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
            let at = ty.as_ref().map_or(f.span(self.file), |t| t.span);
            Param {
                name: Ident {
                    name: format!("_{i}"),
                    span: at,
                },
                ty,
                out: false,
                mutable: false,
                public: self.has_kw(f, "pub"),
                default: None,
                span: f.span(self.file),
            }
        });
        // A struct's fields are all positional or all named (`parse::struct_decl`).
        let fields: Vec<Param> = positional
            .chain(self.named_fields(n, &name.name, (&name.name, &tparams)))
            .collect();
        let drop = n.child_node(SyntaxKind::DropGlue).map(|d| DropGlue {
            within: self.within_in(d),
            row: self.row_in(d),
            body: self.block_in(d),
            span: d.span(self.file),
        });
        let value = |x: &str| fields.iter().any(|f| f.name.name == x);
        let tparam = |x: &str| tparams.iter().any(|t| t.name.name == x);
        let scope = FactScope {
            value: &value,
            result: false,
            payload: &[],
            tparam: &tparam,
        };
        let invariant = self.facts(n.child_node(SyntaxKind::Invariant), &scope);
        let unsafe_portable = n
            .child_node(SyntaxKind::UnsafePortable)
            .map(|u| (self.ident_toks(u), u.span(self.file)));
        Struct {
            exported: self.has_kw(n, "export"),
            on_abort,
            name,
            tparams,
            attrs,
            invariant,
            fields,
            drop,
            unsafe_portable,
            align: self.align_in(n),
        }
    }

    /// The braced fields under `n`, a struct or a variant, with their defaults, each lifted to a
    /// `const` of `owner`; `of` is the type declared, by name, with its type parameters.
    fn named_fields(&self, n: &Node, owner: &str, of: (&str, &[TParam])) -> Vec<Param> {
        let (ty_name, tparams) = of;
        let mut seen = std::collections::HashSet::new();
        n.child_nodes_of(SyntaxKind::Param)
            .map(|p| {
                let mut f = self.param(p);
                // Only defaults need a unique lifted name. Core W diagnoses duplicate fields.
                let default = p.child_nodes().find(|c| c.kind != SyntaxKind::Ty);
                if let Some(e) = default.filter(|_| seen.insert(f.name.name.clone())) {
                    let ty = p.child_node(SyntaxKind::Ty);
                    match ty.and_then(|t| self.names_tparam(t, tparams)) {
                        Some(tp) => self.refuse_default(ty_name, &f, &tp),
                        None => {
                            let e = self.expr(e);
                            f.default = Some(self.field_default(owner, &f.name, f.ty.clone(), e));
                        }
                    }
                }
                f
            })
            .collect()
    }

    /// The first of `tparams` type `ty` names, by an identifier no `::` qualifies.
    fn names_tparam(&self, ty: &Node, tparams: &[TParam]) -> Option<String> {
        let mut prev: Option<&Token> = None;
        let mut found = None;
        ty.each_token(&mut |t| {
            if t.is_trivia() {
                return;
            }
            let qualified = prev.is_some_and(|p| p.kind == TokenKind::Sym(Sym::ColonColon));
            if found.is_none() && t.kind == TokenKind::Ident && !qualified {
                let x = self.text(t);
                found = (tparams.iter().find(|tp| tp.name.name == x)).map(|_| x.to_string());
            }
            prev = Some(t);
        });
        found
    }

    /// `S-Type` at field `f` of the struct or enum `sn`, whose type names its type parameter `tp`
    /// and which writes a default: a default is a `const`, one value of one type (surface.md §3).
    fn refuse_default(&self, sn: &str, f: &Param, tp: &str) {
        let fname = &f.name.name;
        let msg = format!(
            "field `{fname}`'s type names `{sn}`'s type parameter `{tp}`, so it takes no default: \
             a default is a `const`, one value for every `{sn}`"
        );
        let at = f.ty.as_ref().map_or(f.span, |t| t.span);
        (self.refused.borrow_mut()).push(SurfaceError::new(SRule::Type, at, msg));
    }

    fn enum_decl(&self, n: &Node) -> Enum {
        let name = self.first_ident(n);
        let tparams = self.tparams_in(n);
        let attrs = self.attrs_in(n);
        let variants = n
            .child_nodes_of(SyntaxKind::Variant)
            .map(|v| {
                let vname = self.first_ident(v);
                let payload = if v.child_node(SyntaxKind::Param).is_some() {
                    let owner = format!("{}__0{}", name.name, vname.name);
                    Payload::Named(self.named_fields(v, &owner, (&name.name, &tparams)))
                } else {
                    let tys = v.child_nodes_of(SyntaxKind::Ty);
                    Payload::Positional(tys.map(|t| self.ty(t)).collect())
                };
                Variant {
                    name: vname,
                    payload,
                    converts: self.has_kw(v, "from"),
                    span: v.span(self.file),
                }
            })
            .collect();
        Enum {
            exported: self.has_kw(n, "export"),
            name,
            tparams,
            attrs,
            variants,
            align: self.align_in(n),
        }
    }

    /// A function, an inherent or impl method, or a trait's provided method.
    fn fn_decl(&self, n: &Node) -> Fn {
        let name = self.first_ident(n);
        let inline = self.hint(n, None);
        let mut tparams = self.tparams_in(n);
        let recv = n.child_node(SyntaxKind::Recv).map(|r| self.recv(r));
        let (params, binds) = self.params_apart(n);
        let ret_node = n.child_node(SyntaxKind::Ty);
        let ret = ret_node.map(|t| self.ty(t));
        let ret_ends_fn = ret_node.is_some_and(|t| super::super::ends_in_fn_ty(t, self.src));
        let limit = self.within_in(n);
        let row = self.row_in(n);
        let value =
            |x: &str| (x == "self" && recv.is_some()) || params.iter().any(|p| p.name.name == x);
        let tps = &tparams;
        let tparam = |x: &str| tps.iter().any(|t| t.name.name == x);
        let scope = FactScope {
            value: &value,
            result: false,
            payload: &[],
            tparam: &tparam,
        };
        let requires = self.facts(n.child_node(SyntaxKind::Requires), &scope);
        let ensures = self.ensures(n.child_node(SyntaxKind::Ensures), &value, &tparam);
        let mut wheres: Vec<WherePred> = (n.child_node(SyntaxKind::Where).into_iter())
            .flat_map(|w| w.child_nodes_of(SyntaxKind::WherePred))
            .map(|p| {
                let mut ids = (p.tokens())
                    .filter(|t| t.kind == TokenKind::Ident)
                    .map(|t| self.ident_tok(t));
                let owner = ids.next().expect("a `where` predicate names its owner");
                let name = ids.next();
                WherePred {
                    owner,
                    name,
                    bounds: self.bounds_in(p),
                    span: p.span(self.file),
                }
            })
            .collect();
        // `where X: bounds` is sugar for the bounds written on type parameter `X`.
        wheres.retain(|w| {
            let tp =
                (tparams.iter_mut()).find(|tp| w.name.is_none() && tp.name.name == w.owner.name);
            let Some(TParamKind::Type(bs)) = tp.map(|tp| &mut tp.kind) else {
                return true;
            };
            bs.extend(w.bounds.iter().cloned());
            false
        });
        let mut body = self.block_in(n);
        body.stmts.splice(..0, binds);
        Fn {
            evaluable: match self.has_kw(n, "const") {
                true => crate::syntax::Evaluable::Declared,
                false => crate::syntax::Evaluable::Implied,
            },
            is_unsafe: self.has_kw(n, "unsafe"),
            export: (self.has_kw(n, "export"))
                .then(|| self.extern_link(n).unwrap_or_else(|| name.name.clone())),
            name,
            tparams,
            recv,
            params,
            ret,
            ret_ends_fn,
            limit,
            row,
            requires,
            ensures,
            wheres,
            body,
            inline,
        }
    }

    fn extern_decl(&self, n: &Node) -> Extern {
        let abi_str = n
            .tokens()
            .find(|t| t.kind == TokenKind::Str)
            .map(|t| unquote(self.text(t)))
            .unwrap();
        let abi = Abi::from_name(abi_str).expect("the parser admits only known ABIs");
        let name = self.first_ident(n);
        let params = n
            .child_nodes_of(SyntaxKind::Param)
            .map(|p| self.param(p))
            .collect();
        let ret = n.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
        let row = n
            .child_node(SyntaxKind::ExternRow)
            .map(|r| self.qual_names_in(r));
        let body = (n.child_nodes())
            .find(|c| matches!(c.kind, SyntaxKind::Block | SyntaxKind::Skipped))
            .map(|b| self.block(b));
        Extern {
            abi,
            name,
            params,
            ret,
            row,
            link: self.extern_link(n),
            through: (n.child_node(SyntaxKind::ExternLink))
                .and_then(|l| l.tokens().find(|t| t.kind == TokenKind::Ident))
                .map(|t| self.ident_tok(t)),
            storage: None,
            body,
        }
    }

    fn extern_link(&self, n: &Node) -> Option<String> {
        (n.child_node(SyntaxKind::ExternLink))
            .and_then(|l| l.tokens().find(|t| t.kind == TokenKind::Str))
            .map(|t| crate::syntax::decode_str(unquote(self.text(t))).unwrap_or_default())
    }

    fn static_decl(&self, n: &Node) -> Extern {
        Extern {
            abi: Abi::C,
            name: self.first_ident(n),
            params: Vec::new(),
            ret: n.child_node(SyntaxKind::Ty).map(|t| self.ty(t)),
            row: None,
            link: self.extern_link(n),
            through: None,
            storage: Some(Storage {
                thread: n.has_attr(self.src, ItemAttr::ThreadLocal),
                external: self.has_kw(n, "extern"),
            }),
            body: None,
        }
    }

    fn handler_decl(&self, n: &Node) -> Handler {
        let name = self.first_ident(n);
        let effect = self.first_qual_name(n);
        // The first `E: effect` is the handler's effect parameter, no type parameter (surface.md
        // §3); a second stays a type parameter, which lowering reports.
        let mut tparams = self.tparams_in(n);
        let effect_param = (tparams.iter())
            .position(|tp| self.effect_bound(n, &tp.name))
            .map(|i| Box::new(tparams.remove(i).name));
        let fields = n
            .child_nodes_of(SyntaxKind::Param)
            .map(|p| self.param(p))
            .collect();
        let effect_args = self.targs_in(n).unwrap_or_default();
        let serves = n
            .child_node(SyntaxKind::HandlerServes)
            .map(|s| self.first_ident(s));
        let answer = n.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
        let within = self.within_in(n);
        let row = self.row_in(n);
        let attrs = n
            .child_nodes_of(SyntaxKind::HandlerAttr)
            .map(|a| {
                let attr = match self.text(a.tokens().next().unwrap()) {
                    "shared" => HandlerAttr::Shared,
                    "strict" => HandlerAttr::Strict,
                    "cross" => HandlerAttr::Cross,
                    "fix" => HandlerAttr::Fix,
                    "destruct" => HandlerAttr::Destruct,
                    "link" => HandlerAttr::Link,
                    "model" => HandlerAttr::Model,
                    _ => unreachable!(),
                };
                (attr, a.span(self.file))
            })
            .collect();
        let clauses = n
            .child_nodes_of(SyntaxKind::Clause)
            .map(|c| self.clause(c))
            .collect();
        let finally = n.child_node(SyntaxKind::Finally).map(|f| {
            self.hint(f, Some("a `finally` block, which is no call: it runs where its handler's `with` ends; an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own"));
            let cap = f
                .tokens()
                .find(|t| t.kind == TokenKind::Ident)
                .map(|t| self.ident_tok(t));
            Finally {
                cap,
                body: self.block_in(f),
                span: f.span(self.file),
            }
        });
        let forward = n.child_node(SyntaxKind::Forward).map(|f| {
            self.hint(f, Some("`..`, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own"));
            Box::new(Forward {
                cap: self.first_qual_name(f),
                span: f.span(self.file),
            })
        });
        Handler {
            name,
            tparams,
            effect_param,
            fields,
            effect,
            effect_args,
            serves,
            answer,
            within,
            row,
            attrs,
            attr_at: match n.child_nodes_of(SyntaxKind::HandlerAttr).last() {
                Some(a) => {
                    let s = a.span(self.file);
                    AttrAt::After(Span { lo: s.hi, ..s })
                }
                None => {
                    let s = (n.tokens())
                        .find(|t| t.kind == TokenKind::Kw && self.text(t) == "for")
                        .expect("a parsed handler has `for`")
                        .span(self.file);
                    AttrAt::BeforeFor(Span { hi: s.lo, ..s })
                }
            },
            clauses,
            finally,
            forward,
        }
    }

    fn clause(&self, n: &Node) -> Clause {
        let kind = self.kind_kw(n);
        let mut idents = self.ident_toks(n).into_iter();
        let op = idents.next();
        let cont = idents.next();
        let params = n
            .child_nodes_of(SyntaxKind::Param)
            .map(|p| self.param(p))
            .collect();
        let body = self.block_in(n);
        Clause {
            kind,
            inline: self.hint(n, None),
            op: op.unwrap(),
            tparams: self.tparams_in(n),
            params,
            ret: n.child_node(SyntaxKind::Ty).map(|t| self.ty(t)),
            cont,
            body,
            span: n.span(self.file),
        }
    }

    /// Whether handler `n`'s type parameter `name` is written `name: effect`.
    fn effect_bound(&self, n: &Node, name: &Ident) -> bool {
        let tps = n.child_node(SyntaxKind::TParams).into_iter();
        (tps.flat_map(|t| t.child_nodes_of(SyntaxKind::TParam)))
            .filter(|tp| self.first_ident(tp) == *name)
            .flat_map(|tp| tp.child_nodes_of(SyntaxKind::TBound))
            .any(|b| {
                b.tokens()
                    .any(|t| t.kind == TokenKind::Kw && self.text(t) == "effect")
            })
    }

    fn trait_decl(&self, n: &Node) -> Trait {
        let name = self.first_ident(n);
        let tparams = self.tparams_in(n);
        for m in n.child_nodes_of(SyntaxKind::TraitMethod) {
            self.hint(m, Some("a trait method with no body: there is nothing to inline; write the hint before each impl's method, or give this one a body to make it a provided method"));
        }
        for t in n.child_nodes_of(SyntaxKind::AssocType) {
            self.hint(t, Some(ASSOC_TYPE));
        }
        for r in n.child_nodes_of(SyntaxKind::AssocRow) {
            self.hint(r, Some("an associated row, which is no call: an inline hint goes before a function, a method or a handler clause, each compiled as a call of its own"));
        }
        for c in n.child_nodes_of(SyntaxKind::Const) {
            self.hint(c, Some(CONST));
        }
        let methods = n
            .child_nodes_of(SyntaxKind::TraitMethod)
            .map(|m| {
                let mname = self.first_ident(m);
                let recv = m.child_node(SyntaxKind::Recv).map(|r| self.recv(r));
                let params: Vec<Param> = m
                    .child_nodes_of(SyntaxKind::Param)
                    .map(|p| self.param(p))
                    .collect();
                let ret = m.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
                let within = self.within_in(m);
                let row = self.row_in(m);
                let value = |x: &str| {
                    (x == "self" && recv.is_some()) || params.iter().any(|p| p.name.name == x)
                };
                let mtparams = self.tparams_in(m);
                // A trait's `Self` names no type at module scope, where a constant is read.
                let tparam = |x: &str| {
                    x == "Self" || (tparams.iter().chain(&mtparams)).any(|t| t.name.name == x)
                };
                let ensures = self.ensures(m.child_node(SyntaxKind::Ensures), &value, &tparam);
                TraitMethod {
                    name: mname,
                    tparams: mtparams,
                    recv,
                    params,
                    ret,
                    within,
                    row,
                    terminates: self.has_kw(m, "terminates"),
                    ensures,
                    span: m.span(self.file),
                }
            })
            .collect();
        let types = (n.child_nodes_of(SyntaxKind::AssocType))
            .map(|t| self.first_ident(t))
            .collect();
        let rows = (n.child_nodes_of(SyntaxKind::AssocRow))
            .map(|t| self.first_ident(t))
            .collect();
        let consts = (n.child_nodes_of(SyntaxKind::Const))
            .map(|c| TraitConst {
                name: self.first_ident(c),
                ty: self.ty(c.child_node(SyntaxKind::Ty).unwrap()),
                default: (c.child_nodes())
                    .find(|ch| !matches!(ch.kind, SyntaxKind::Ty | SyntaxKind::ItemAttr))
                    .map(|e| self.expr(e)),
                span: c.span(self.file),
            })
            .collect();
        let provided = (n.child_nodes_of(SyntaxKind::ImplMethod))
            .map(|m| self.fn_decl(m))
            .collect();
        Trait {
            name,
            tparams,
            types,
            rows,
            consts,
            methods,
            provided,
        }
    }

    fn impl_decl(&self, n: &Node) -> Impl {
        let named = n.child_node(SyntaxKind::ImplName);
        let tparams = self.tparams_in(named.unwrap_or(n));
        let name = named.map(|h| self.first_ident(h));
        let trait_ = n.child_node(SyntaxKind::ImplTrait).map(|tr| {
            let tr_name = self.first_qual_name(tr);
            let args = self.targs_in(tr).unwrap_or_default();
            (tr_name, args)
        });
        let ty = self.ty(n.child_node(SyntaxKind::Ty).unwrap());
        let alias = (n.child_node(SyntaxKind::ImplAlias)).map(|a| self.first_qual_name(a));
        let (builtin, plain): (Vec<&Node>, Vec<&Node>) = (n.child_nodes_of(SyntaxKind::ImplMethod))
            .partition(|m| m.has_attr(self.src, ItemAttr::Builtin));
        for m in &builtin {
            self.hint(m, Some(BUILTIN));
        }
        for t in n.child_nodes_of(SyntaxKind::AssocType) {
            self.hint(t, Some(ASSOC_TYPE));
        }
        for c in n.child_nodes_of(SyntaxKind::Const) {
            self.hint(c, Some(CONST));
        }
        let methods = (plain.into_iter())
            .map(|m| {
                let pub_m = self.has_kw(m, "pub");
                (pub_m, self.fn_decl(m))
            })
            .collect();
        let builtins = builtin.into_iter().map(|m| self.builtin_decl(m)).collect();
        let types = (n.child_nodes_of(SyntaxKind::AssocType))
            .map(|t| {
                let ty = self.ty(t.child_node(SyntaxKind::Ty).unwrap());
                (self.first_ident(t), ty)
            })
            .collect();
        let consts = (n.child_nodes_of(SyntaxKind::Const))
            .enumerate()
            .map(|(i, c)| (self.has_kw(c, "pub"), self.const_decl(c, i)))
            .collect();
        Impl {
            tparams,
            name,
            trait_,
            ty,
            alias,
            methods,
            overrides: Vec::new(),
            builtins,
            types,
            consts,
        }
    }
}
