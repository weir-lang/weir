//! Pass 1 of lowering (surface.md §11): every user item's name registered in its module, then
//! each file's `use` declarations resolved against them.

use super::super::super::nav::Target;
use super::super::super::{SRule, SourceFile, SurfaceError, read::ast};
use super::super::unused::{Import, ImportId, Uses};
use super::{Env, ItemEntry, StructVis, is_expr_form, reserved_decl_name};
use crate::syntax::{FileId, Span, Ty};

/// What an item name declares, as a message names it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclKind {
    Effect,
    Struct,
    Enum,
    Function,
    Extern,
    Handler,
    Trait,
    Limit,
    Row,
    Const,
}

impl DeclKind {
    fn name(self) -> &'static str {
        match self {
            DeclKind::Effect => "effect",
            DeclKind::Struct => "struct",
            DeclKind::Enum => "enum",
            DeclKind::Function => "function",
            DeclKind::Extern => "extern function",
            DeclKind::Handler => "handler",
            DeclKind::Trait => "trait",
            DeclKind::Limit => "limit",
            DeclKind::Row => "named row",
            DeclKind::Const => "const",
        }
    }
}

impl Env {
    /// Pass 1: the module scopes of `files` (the items a rejected program's lowering leaves out
    /// being `removed`); then, per module, which variant names its enums share, every item's
    /// name with its `__`, reserved-name and duplicate checks (1a); then each file's `use`
    /// declarations, and the paths it writes from a root checked against the names they bring
    /// in (1b).
    pub fn register_names(
        &mut self,
        source_files: &[SourceFile],
        files: &[ast::File],
        removed: std::collections::HashSet<String>,
    ) {
        self.scope.init_modules(source_files, files, removed);
        for file in files {
            self.nav.cover(file.file);
        }
        self.scope.find_shared_variants(files);
        for file in files {
            // S-Inline: each hint the build found where it takes none.
            for e in &file.refused {
                self.report.push(e.clone());
            }
            for item in &file.items {
                self.register_item_name(file.file, item);
            }
        }
        self.resolve_uses(source_files, files);
        self.ambiguous_roots(source_files);
    }

    /// S-Test (systems.md §13.1): `#[test]` only on a `fn` that is not `pub`, with no type
    /// parameters, no parameters, no `requires` and result `Unit`, each departure at its own
    /// place.
    fn check_test(&mut self, item: &ast::Item) {
        let Some(at) = item.test else { return };
        let ast::ItemKind::Fn(f) = &item.kind else {
            self.err(SRule::Test, at, "`#[test]` applies only to a `fn`");
            return;
        };
        let name = &f.name.name;
        if item.public {
            self.err(SRule::Test, at, format!("test `{name}` may not be `pub`"));
        }
        if let Some(t) = f.tparams.first() {
            let msg = format!("test `{name}` takes no type parameters");
            self.err(SRule::Test, t.span, msg);
        }
        if let Some(p) = f.params.first() {
            self.err(
                SRule::Test,
                p.name.span,
                format!("test `{name}` takes no parameters"),
            );
        }
        if let Some(r) = f.requires.first() {
            self.err(
                SRule::Test,
                r.span,
                format!("test `{name}` may not have `requires`"),
            );
        }
        if let Some(t) = f.ret.as_ref().filter(|t| t.kind != ast::TyKind::Unit) {
            self.err(
                SRule::Test,
                t.span,
                format!("test `{name}` must return `Unit`"),
            );
        }
    }

    /// Declares item name `id` of `file`'s module, public as `public`: its Core W name.
    fn declare_item_name(
        &mut self,
        file: FileId,
        public: bool,
        id: &ast::Ident,
        kind: DeclKind,
    ) -> String {
        let core_name = self.scope.mangle(file, &id.name);
        self.nav
            .record_decl(Target::Item(core_name.clone()), id.span);
        let hides =
            matches!(kind, DeclKind::Struct | DeclKind::Enum) && super::hidable_type(&id.name);
        if let Some(reason) =
            reserved_decl_name(&id.name, kind == DeclKind::Handler).filter(|_| !hides)
        {
            let what = crate::syntax::articled(kind.name());
            self.err(
                SRule::Name,
                id.span,
                format!("`{}` is {reason}; it cannot name {what}", id.name),
            );
        }
        let dup_in_mod = (self.scope.module(file)).is_some_and(|m| m.items.contains_key(&id.name));
        if self.scope.is_prelude(&core_name) {
            let what = crate::syntax::articled(kind.name());
            let msg = format!(
                "`{}` is declared by the prelude; it cannot name {what}",
                id.name
            );
            self.report
                .prelude_clash(SurfaceError::new(SRule::Name, id.span, msg));
        } else if dup_in_mod || !self.scope.claim_item_name(&core_name) {
            self.err(
                SRule::Name,
                id.span,
                format!("`{}` is declared more than once", id.name),
            );
        }
        self.scope.declare_item(file, &id.name, &core_name, public);
        core_name
    }

    fn register_item_name(&mut self, file: FileId, item: &ast::Item) {
        self.check_test(item);
        let public = item.public;
        match &item.kind {
            ast::ItemKind::Effect(e) => {
                self.declare_item_name(file, public, &e.name, DeclKind::Effect);
                self.scope.declare_ops(file, e);
            }
            ast::ItemKind::Limit(a) => {
                self.declare_item_name(file, public, &a.name, DeclKind::Limit);
            }
            ast::ItemKind::Row(r) => {
                self.declare_item_name(file, public, &r.name, DeclKind::Row);
            }
            ast::ItemKind::Struct(s) => {
                let core_name = self.declare_item_name(file, public, &s.name, DeclKind::Struct);
                let private: Vec<String> = (s.fields.iter())
                    .filter(|f| !f.public)
                    .map(|f| f.name.name.clone())
                    .collect();
                if !private.is_empty() {
                    let vis = StructVis {
                        name: s.name.name.clone(),
                        file,
                        private,
                    };
                    self.scope.declare_struct_vis(core_name, vis);
                }
            }
            ast::ItemKind::Enum(e) => {
                let core_name = self.declare_item_name(file, public, &e.name, DeclKind::Enum);
                let mut cores = Vec::with_capacity(e.variants.len());
                for (i, v) in e.variants.iter().enumerate() {
                    let v_core = self.declare_variant(file, public, &core_name, &e.name, v);
                    self.decls
                        .declare_variant(v_core.clone(), (core_name.clone(), i));
                    cores.push(v_core);
                }
                let names = e.variants.iter().map(|v| v.name.name.clone()).collect();
                self.decls.set_variant_names(core_name.clone(), names);
                self.decls.set_variant_cores(core_name, cores);
            }
            ast::ItemKind::Fn(f) => {
                self.declare_item_name(file, public, &f.name, DeclKind::Function);
            }
            ast::ItemKind::Extern(x) => {
                self.declare_item_name(file, public, &x.name, DeclKind::Extern);
            }
            ast::ItemKind::Handler(h) => {
                self.declare_item_name(file, public, &h.name, DeclKind::Handler);
            }
            ast::ItemKind::Trait(tr) => {
                self.declare_item_name(file, public, &tr.name, DeclKind::Trait);
            }
            // A named impl is a handler other modules' `impl … = H` may name: `pub` is not
            // written on an `impl`, so it is visible wherever its trait is.
            ast::ItemKind::Impl(imp) => {
                if let Some(h) = &imp.name {
                    let core = self.declare_item_name(file, public, h, DeclKind::Handler);
                    self.scope.publish(file, &h.name, core);
                }
                self.check_builtin_methods(file, imp);
            }
            ast::ItemKind::Const(c) => {
                if public && super::is_check(c) {
                    let msg = "no other module can name a `const _`: it cannot be `pub`";
                    self.err(SRule::Name, c.name.span, msg);
                }
                let core_name = self.declare_item_name(file, public, &c.name, DeclKind::Const);
                self.decls.declare_const(core_name, Ty::Error);
            }
            ast::ItemKind::Builtin(b) => self.register_builtin(file, b),
        }
    }

    /// Registers `c`, lifted out of a body of std's file `file` that its declarations lacked.
    pub fn register_lifted(&mut self, file: FileId, c: &ast::Const) {
        let core = self.declare_item_name(file, false, &c.name, DeclKind::Const);
        self.decls.declare_const(core, Ty::Error);
    }

    /// S-Builtin (surface.md §3 "Built-in declarations"): a `#[builtin]` item is std's, and
    /// declares a built-in function of its own arity, or a built-in or prelude type, effect or
    /// handler. A function is an item of its module, which a call resolving to it calls.
    fn register_builtin(&mut self, file: FileId, b: &ast::BuiltinDecl) {
        if !self.scope.in_std(file) {
            let msg =
                "`#[builtin]` declares what the compiler implements, which only std's modules do";
            self.err(SRule::Builtin, b.attr, msg);
            return;
        }
        let name = &b.name.name;
        let ast::BuiltinForm::Fn {
            recv: false,
            params,
        } = b.form
        else {
            let (known, what) = match b.form {
                ast::BuiltinForm::Type => (
                    super::builtin_type(name)
                        || super::core_type_word(name)
                        || self.scope.is_prelude(name),
                    "type",
                ),
                ast::BuiltinForm::Effect => (self.scope.is_prelude(name), "effect"),
                _ => (self.scope.is_prelude(name), "handler"),
            };
            if !known {
                let msg = format!("`{name}` is no built-in or prelude {what}");
                self.err(SRule::Builtin, b.name.span, msg);
            }
            return;
        };
        let Some(builtin) = crate::syntax::Builtin::from_name(name) else {
            let msg = format!("`{name}` is no built-in function");
            self.err(SRule::Builtin, b.name.span, msg);
            return;
        };
        let spec = builtin.spec();
        if params != spec.arity + spec.optional {
            let msg = format!(
                "`{name}` takes {} arguments, so its declaration has as many parameters, not {params}",
                spec.arity + spec.optional
            );
            self.err(SRule::Builtin, b.name.span, msg);
        }
        let core = self.declare_item_name(file, true, &b.name, DeclKind::Function);
        self.decls.declare_builtin_fn(core, builtin);
    }

    /// S-Builtin for an `impl`'s `#[builtin]` methods: std's alone, each with a receiver and a
    /// built-in method the surface finds on the impl's type (`methods::builtin_methods`).
    fn check_builtin_methods(&mut self, file: FileId, imp: &ast::Impl) {
        let Some(first) = imp.builtins.first() else {
            return;
        };
        if !self.scope.in_std(file) {
            let msg =
                "`#[builtin]` declares what the compiler implements, which only std's modules do";
            self.err(SRule::Builtin, first.attr, msg);
            return;
        }
        let head = builtin_head(&imp.ty);
        let known = head
            .map(super::methods::builtin_methods)
            .unwrap_or_default();
        for b in &imp.builtins {
            let name = &b.name.name;
            let msg = match (b.form, head) {
                (ast::BuiltinForm::Fn { recv: false, .. }, _) => format!(
                    "`{name}` takes no receiver: a built-in method's declaration takes `self`, and a path form (`Box::new`) is documented on its type"
                ),
                (_, None) => "a built-in method is declared on a built-in type".to_string(),
                (_, Some(h)) if !known.contains(&name.as_str()) => {
                    format!("`{name}` is no built-in method of `{h}`")
                }
                _ => continue,
            };
            self.err(SRule::Builtin, b.name.span, msg);
        }
    }

    fn resolve_uses(&mut self, source_files: &[SourceFile], files: &[ast::File]) {
        for file in files {
            let fid = file.file;
            let loads = source_files
                .iter()
                .find(|sf| sf.id == fid)
                .map(|sf| &sf.uses);
            let judged = self.uses.judged(fid);
            for u in &file.uses {
                let seg_names: Vec<String> = u.path.iter().map(|s| s.name.clone()).collect();
                let Some(&target_fid) = loads.and_then(|l| l.get(&seg_names)) else {
                    self.err(
                        SRule::Name,
                        u.span,
                        format!("unknown module `{}`", seg_names.join("::")),
                    );
                    continue;
                };
                let import = |uses: &mut Uses, bound: &ast::Ident, written: Span| {
                    judged.then(|| {
                        uses.import(Import {
                            bound: bound.span,
                            written,
                            statement: u.span,
                        })
                    })
                };
                match &u.names {
                    ast::UseNames::Module(alias) => {
                        if let Some(bound) = alias.as_ref().or(u.path.last()) {
                            let via = import(&mut self.uses, bound, bound.span);
                            self.import_module(fid, bound, alias.is_some(), target_fid, via);
                        }
                    }
                    ast::UseNames::One(one) => {
                        let via = import(&mut self.uses, one.bound(), one.bound().span);
                        self.import_single_name(fid, target_fid, one, via);
                    }
                    ast::UseNames::List(names) => {
                        for one in names {
                            let written = Span {
                                lo: one.name.span.lo,
                                ..one.bound().span
                            };
                            let via = import(&mut self.uses, one.bound(), written);
                            self.import_single_name(fid, target_fid, one, via);
                        }
                    }
                }
            }
        }
    }

    /// `S-Name` at each path a file writes from `std` or a dependency's name that reaches a
    /// module (`SourceFile::rooted`) when the file also declares or imports a name the root is
    /// spelled as: the path is ambiguous, as Rust 2018 makes an ambiguous name (surface.md §11
    /// "Rooted paths"). The path keeps its root's reading, so nothing else is reported of it.
    fn ambiguous_roots(&mut self, source_files: &[SourceFile]) {
        for sf in source_files {
            for (root, at) in &sf.rooted {
                let Some(m) = self.scope.module(sf.id) else {
                    continue;
                };
                let other = if m.items.contains_key(root) {
                    "declares an item"
                } else if m.imported_modules.contains_key(root) {
                    "imports a module"
                } else if m.imported_items.contains_key(root) {
                    "imports an item"
                } else {
                    continue;
                };
                let reached = match root.as_str() {
                    crate::stdlib::NAME => "the standard library".to_string(),
                    dep => format!("dependency `{dep}`"),
                };
                let msg = format!(
                    "`{root}` is ambiguous: this path starts at {reached}, and this module also {other} `{root}`; rename that one"
                );
                self.err(SRule::Name, *at, msg);
            }
        }
    }

    /// `use`: module `target` is `bound` in `from_file`, an alias when `alias`; `S-Name` when
    /// the file binds that name to another module already, naming that import.
    fn import_module(
        &mut self,
        from_file: FileId,
        bound: &ast::Ident,
        alias: bool,
        target: FileId,
        via: Option<ImportId>,
    ) {
        if alias {
            self.nav.record_decl(Target::Alias(bound.span), bound.span);
        }
        let earlier = (self.scope.module(from_file))
            .filter(|m| {
                m.imported_modules
                    .get(&bound.name)
                    .is_some_and(|&(f, _)| f != target)
            })
            .and_then(|m| m.module_bound_at.get(&bound.name))
            .map(|&(at, _)| at);
        if let Some(at) = earlier {
            self.already_in_scope(bound, (at, "imported"));
            return;
        }
        (self.scope).import_module(from_file, bound, alias, target, via);
    }

    /// `S-Name` at `bound`, a second binding of its name in its file, with a note at `other`,
    /// the first: where it is declared or imported.
    fn already_in_scope(&mut self, bound: &ast::Ident, (other, how): (Span, &str)) {
        let mut e = SurfaceError::new(
            SRule::Name,
            bound.span,
            format!("`{}` is already in scope", bound.name),
        );
        let note = format!("`{}` is {how} here", bound.name);
        e.notes.push((other, note));
        self.report.push(e);
    }

    fn import_single_name(
        &mut self,
        from_file: FileId,
        target_file: FileId,
        one: &ast::UseName,
        via: Option<ImportId>,
    ) {
        let id = &one.name;
        let entry_opt =
            (self.scope.module(target_file)).and_then(|tm| tm.items.get(&id.name).cloned());
        let mut entry = match entry_opt {
            Some(entry) => {
                self.check_vis(from_file, &entry, &id.name, id.span);
                self.nav
                    .record_use(id.span, Target::Item(entry.core_name.clone()));
                entry
            }
            // A variant by its name: the one so named of the module's enums (surface.md §11).
            None if (self.scope.module(target_file))
                .is_some_and(|tm| tm.variants.contains_key(&id.name)) =>
            {
                let Some(core) = self.module_variant(from_file, target_file, id) else {
                    return;
                };
                let public = self.scope.vis(&core).is_some_and(|(_, p)| p);
                ItemEntry {
                    core_name: core,
                    public,
                    file: target_file,
                    via: None,
                }
            }
            None => {
                let msg = if id.name == "self" {
                    let module = self.scope.module_display(target_file);
                    format!("a `use` of a module itself is its path alone: write `use {module};`")
                } else {
                    let module = self.scope.module(target_file);
                    let stem = module.map_or("?", |tm| tm.stem.as_str());
                    let name = &id.name;
                    let of = (module.and_then(|tm| tm.ops.get(name)))
                        .map_or(String::new(), |es| {
                            format!(": `{name}` is an op of its effect `{}`: import the effect, and call `{name}(…)` where the row has it", es.join("` and of `"))
                        });
                    format!("module `{stem}` has no item `{name}`{of}")
                };
                self.err(SRule::Name, id.span, msg);
                return;
            }
        };
        let bound = one.bound();
        if let Some(alias) = &one.alias {
            self.nav.record_decl(Target::Alias(alias.span), alias.span);
            self.nav
                .record_alias(alias.span, Target::Item(entry.core_name.clone()));
        }
        let earlier = self.scope.module(from_file).and_then(|m| {
            match (m.items.get(&bound.name), m.item_bound_at.get(&bound.name)) {
                (Some(own), _) => {
                    let at = self.nav.decl(&Target::Item(own.core_name.clone()));
                    Some((at.unwrap_or(bound.span), "declared"))
                }
                (None, Some(&at)) => Some((at, "imported")),
                (None, None) => None,
            }
        });
        if let Some(other) = earlier {
            self.already_in_scope(bound, other);
            return;
        }
        // An enum by its type name brings its variants, below the module's own (step 5).
        let variants: Vec<(String, String)> = (self.decls.variant_names_of(&entry.core_name))
            .into_iter()
            .flatten()
            .filter_map(|v| {
                Some((
                    v.clone(),
                    self.decls.variant_core(&entry.core_name, v)?.to_string(),
                ))
            })
            .collect();
        let name = one.alias.as_ref().map(|_| id);
        entry.via = via;
        (self.scope).import_item(from_file, (bound, name), entry, variants);
    }

    /// Declares variant `v` of enum `en` (Core W name `en_core`) of `file`'s module in its
    /// enum's namespace (surface.md §11 "Variant names"); its Core W name. Declaring a name
    /// another declaration has is no error, but declaring it twice in one enum is.
    fn declare_variant(
        &mut self,
        file: FileId,
        public: bool,
        en_core: &str,
        en: &ast::Ident,
        v: &ast::Variant,
    ) -> String {
        let id = &v.name;
        let core = self.scope.variant_core_name(file, en_core, &id.name);
        self.nav.record_decl(Target::Item(core.clone()), id.span);
        if is_expr_form(&id.name) {
            let msg = format!(
                "`{}` is a built-in expression form; it cannot name a variant",
                id.name
            );
            self.err(SRule::Name, id.span, msg);
        }
        if !self.scope.claim_item_name(&core) {
            let msg = format!(
                "enum `{}` declares variant `{}` more than once",
                en.name, id.name
            );
            self.err(SRule::Name, id.span, msg);
        }
        self.scope.declare_variant(file, &id.name, &core, public);
        core
    }
}

/// The name of the built-in type an `impl` of `#[builtin]` methods is for, as
/// `methods::builtin_methods` reads it (`u8`, `Simd`, `Mask`, `Atomic`, `Option`).
fn builtin_head(ty: &ast::Ty) -> Option<&str> {
    use ast::TyKind as T;
    Some(match &ty.kind {
        T::Int => "Int",
        T::Fixed(it) => it.name(),
        T::Float(ft) => ft.name(),
        T::Char => "char",
        T::Str => "Str",
        T::Array(elem, None) if matches!(elem.kind, T::Fixed(crate::syntax::IntTy::U8)) => "[u8]",
        T::Arena => "Arena",
        T::Tracked(_) => "Tracked",
        T::Pool(_) => "Pool",
        T::Atomic(_) => "Atomic",
        T::Mutex(_) => "Mutex",
        T::Simd { mask: false, .. } => "Simd",
        T::Simd { mask: true, .. } => "Mask",
        T::Named { path, .. } => path.last()?.name.as_str(),
        _ => return None,
    })
}
