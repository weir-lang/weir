//! The module scopes (surface.md §11): each file's own and imported items, modules and variant
//! names, every user item's visibility and Core W name, the prelude's names, and the type
//! parameter and associated type binders by scope. Pass 1 (`Env::register_names`) builds it;
//! everything after reads it.

use std::collections::{HashMap, HashSet};

use super::super::unused::ImportId;
use super::layered::Layered;
use super::{ItemEntry, ModuleInfo, StructVis, TParamBinder, builtin_type};
use crate::surface::SourceFile;
use crate::surface::read::ast;
use crate::syntax::{FileId, Span, Ty};

#[derive(Clone, Default)]
pub struct Scope {
    /// Module info per file (`FileId::User(k)`).
    modules: Layered<FileId, ModuleInfo>,
    /// Prelude item names (always public, unmangled).
    prelude_names: Layered<String, ()>,
    /// The names of the items a rejected program's lowering leaves out (surface.md §1 "Errors
    /// of every phase"): a type naming one is an error of the program without it.
    removed: HashSet<String>,
    /// Visibility of each user item by core_name (`core_name` -> `(FileId, public)`).
    item_vis: Layered<String, (FileId, bool)>,
    /// Each user struct with a private field, by Core W name (surface.md §11).
    struct_vis: Layered<String, StructVis>,
    /// The Core W names user items (variants and inherent methods included) took, for duplicate
    /// checking (`claim_item_name`).
    item_names: Layered<String, ()>,
    /// Each module's variant names its enums share with another declaration of the module, a
    /// prelude item or a built-in type: those variants are `E__m__0V` in Core W.
    shared_variants: Layered<(FileId, String), ()>,
    /// Type and region parameter binders by name, each name's ordered by where their scope
    /// starts (`add_tparam_binder`); innermost-scope lookup via `tparam_binder`.
    tparam_binders: Layered<String, Vec<TParamBinder>>,
    /// Each associated type a type parameter's bound or a trait or impl names, by its scope's
    /// file, then scope.
    assoc_binders: Layered<FileId, Vec<AssocBinder>>,
}

/// What `owner::name` names as a type where `scope` covers it: `I::X` for a type parameter
/// `I` bound by a trait with associated type `X`, or `Self::X` in a trait or trait impl.
#[derive(Clone)]
struct AssocBinder {
    scope: Span,
    owner: String,
    name: String,
    ty: Ty,
}

impl Scope {
    /// The scopes with every table frozen (`Layered::freeze`): what lowerings over std's share.
    pub fn freeze(self) -> Scope {
        Scope {
            modules: self.modules.freeze(),
            prelude_names: self.prelude_names.freeze(),
            removed: self.removed,
            item_vis: self.item_vis.freeze(),
            struct_vis: self.struct_vis.freeze(),
            item_names: self.item_names.freeze(),
            shared_variants: self.shared_variants.freeze(),
            tparam_binders: self.tparam_binders.freeze(),
            assoc_binders: self.assoc_binders.freeze(),
        }
    }
}
impl Scope {
    /// Prelude item `name`.
    pub fn add_prelude(&mut self, name: String) {
        self.prelude_names.insert(name, ());
    }

    /// The module scopes of `ast_files`, the items a rejected program's lowering leaves out
    /// being `removed`.
    pub fn init_modules(
        &mut self,
        source_files: &[SourceFile],
        ast_files: &[ast::File],
        removed: HashSet<String>,
    ) {
        self.removed = removed;
        for (idx, af) in ast_files.iter().enumerate() {
            let sf = source_files.iter().find(|sf| sf.id == af.file);
            let segments = sf.map(|sf| sf.module.clone()).unwrap_or_default();
            let file_stem = sf.and_then(|sf| {
                let stem = std::path::Path::new(&sf.name).file_stem()?;
                stem.to_str().map(str::to_string)
            });
            let stem = (segments.last().cloned())
                .or(file_stem)
                .unwrap_or_else(|| format!("mod{idx}"));
            // A suffix keeps a type's initial capital, which Core W's struct literals need, and
            // is unambiguous because no surface identifier or package name contains `__`.
            let suffix = if segments.is_empty() {
                String::new()
            } else {
                format!("__{}", segments.join("__"))
            };
            self.modules.insert(
                af.file,
                ModuleInfo {
                    stem,
                    path: segments,
                    suffix,
                    unsafe_denied: sf.and_then(|sf| sf.unsafe_denied.clone()),
                    loaded: sf.map(|sf| sf.uses.clone()).unwrap_or_default(),
                    deps: sf.map(|sf| sf.deps.clone()).unwrap_or_default(),
                    package: sf.is_some_and(|sf| sf.package),
                    ..Default::default()
                },
            );
        }
    }

    /// Finds the variant names each module's enums share (surface.md §11 "Variant names"): with
    /// another enum's variant or another item of the module, a prelude item or a built-in type.
    /// Every sharer is named `E__m__0V` in Core W, whichever is declared first.
    pub fn find_shared_variants(&mut self, files: &[ast::File]) {
        fn declared(item: &ast::Item) -> Option<&ast::Ident> {
            Some(match &item.kind {
                ast::ItemKind::Effect(x) => &x.name,
                ast::ItemKind::Limit(x) => &x.name,
                ast::ItemKind::Row(x) => &x.name,
                ast::ItemKind::Struct(x) => &x.name,
                ast::ItemKind::Enum(x) => &x.name,
                ast::ItemKind::Fn(x) => &x.name,
                ast::ItemKind::Extern(x) => &x.name,
                ast::ItemKind::Handler(x) => &x.name,
                ast::ItemKind::Trait(x) => &x.name,
                ast::ItemKind::Impl(x) => return x.name.as_ref(),
                ast::ItemKind::Const(x) => &x.name,
                ast::ItemKind::Builtin(x) => match x.form {
                    ast::BuiltinForm::Fn { .. } => &x.name,
                    ast::BuiltinForm::Type
                    | ast::BuiltinForm::Effect
                    | ast::BuiltinForm::Handler => return None,
                },
            })
        }
        for f in files {
            let mut count: HashMap<&str, usize> = HashMap::new();
            for item in &f.items {
                if let ast::ItemKind::Enum(e) = &item.kind {
                    let own: HashSet<&str> =
                        (e.variants.iter()).map(|v| v.name.name.as_str()).collect();
                    for v in own {
                        *count.entry(v).or_default() += 1;
                    }
                }
                if let Some(id) = declared(item) {
                    *count.entry(&id.name).or_default() += 1;
                }
            }
            for item in &f.items {
                let ast::ItemKind::Enum(e) = &item.kind else {
                    continue;
                };
                for v in &e.variants {
                    let n = v.name.name.as_str();
                    if count[n] > 1 || self.prelude_names.contains_key(n) || builtin_type(n) {
                        self.shared_variants.insert((f.file, n.to_string()), ());
                    }
                }
            }
        }
    }

    /// Claims Core W item name `core` for a user item: false when a prelude item or another
    /// user item has it.
    pub fn claim_item_name(&mut self, core: &str) -> bool {
        !self.prelude_names.contains_key(core) && self.item_names.add(core.to_string())
    }

    /// Declares item `name` of `file`'s module, Core W name `core`.
    pub fn declare_item(&mut self, file: FileId, name: &str, core: &str, public: bool) {
        if let Some(m) = self.modules.get_mut(&file) {
            let entry = ItemEntry {
                core_name: core.to_string(),
                public,
                file,
                via: None,
            };
            m.items.insert(name.to_string(), entry);
        }
        self.item_vis.insert(core.to_string(), (file, public));
    }

    /// Item `name` of `file`'s module, Core W name `core`, is visible wherever its module is.
    pub fn publish(&mut self, file: FileId, name: &str, core: String) {
        self.item_vis.insert(core, (file, true));
        if let Some(e) = (self.modules.get_mut(&file)).and_then(|m| m.items.get_mut(name)) {
            e.public = true;
        }
    }

    /// Struct `core` has fields private to its module.
    pub fn declare_struct_vis(&mut self, core: String, vis: StructVis) {
        self.struct_vis.insert(core, vis);
    }

    /// Declares the ops of effect `e` of `file`'s module.
    pub fn declare_ops(&mut self, file: FileId, e: &ast::Effect) {
        if let Some(m) = self.modules.get_mut(&file) {
            for o in &e.ops {
                (m.ops.entry(o.name.name.clone()).or_default()).push(e.name.name.clone());
            }
        }
    }

    /// Declares variant `name`, Core W name `core`, of an enum of `file`'s module.
    pub fn declare_variant(&mut self, file: FileId, name: &str, core: &str, public: bool) {
        if let Some(m) = self.modules.get_mut(&file) {
            (m.variants.entry(name.to_string()).or_default()).push(core.to_string());
        }
        self.item_vis.insert(core.to_string(), (file, public));
    }

    /// `use`: module `target` is `bound` in `file`, an alias when `alias`, by import `via` when
    /// the file is judged.
    pub fn import_module(
        &mut self,
        file: FileId,
        bound: &ast::Ident,
        alias: bool,
        target: FileId,
        via: Option<ImportId>,
    ) {
        if let Some(m) = self.modules.get_mut(&file) {
            m.imported_modules.insert(bound.name.clone(), (target, via));
            m.module_bound_at
                .insert(bound.name.clone(), (bound.span, alias));
            m.import_targets.extend(via.map(|i| (target, i)));
        }
    }

    /// `use`: item `entry` is `bound` in `file` (by the import `entry.via` names), and its
    /// enum's `variants` (surface name, Core W name) with it; `name` is the item's own name in
    /// the `use` when `bound` is its alias.
    pub fn import_item(
        &mut self,
        file: FileId,
        (bound, name): (&ast::Ident, Option<&ast::Ident>),
        entry: ItemEntry,
        variants: Vec<(String, String)>,
    ) {
        if let Some(m) = self.modules.get_mut(&file) {
            for (v, core) in variants {
                m.enum_variants
                    .entry(v)
                    .or_default()
                    .push((core, entry.via));
            }
            if let Some(name) = name {
                (m.item_aliases).push((bound.clone(), name.clone()));
            }
            m.item_bound_at.insert(bound.name.clone(), bound.span);
            m.import_targets.extend(entry.via.map(|i| (entry.file, i)));
            m.imported_items.insert(bound.name.clone(), entry);
        }
    }

    /// The item `file` declares or imports as `name`.
    pub fn item_named(&self, file: FileId, name: &str) -> Option<&ItemEntry> {
        let m = self.modules.get(&file)?;
        (m.items.get(name)).or_else(|| m.imported_items.get(name))
    }

    /// The scope of `file`'s module.
    pub fn module(&self, file: FileId) -> Option<&ModuleInfo> {
        self.modules.get(&file)
    }

    /// Every module, with its file.
    pub fn modules(&self) -> impl Iterator<Item = (FileId, &ModuleInfo)> {
        self.modules.iter().map(|(&f, m)| (f, m))
    }

    /// Whether `name` is a prelude item's.
    pub fn is_prelude(&self, name: &str) -> bool {
        self.prelude_names.contains_key(name)
    }

    /// Whether item `name` is one a rejected program's lowering leaves out.
    pub fn is_removed(&self, name: &str) -> bool {
        self.removed.contains(name)
    }

    /// Where user item `core` is declared, and whether it is public.
    pub fn vis(&self, core: &str) -> Option<(FileId, bool)> {
        self.item_vis.get(core).copied()
    }

    /// What the program shows outside each module: the Core W name of each user item visible
    /// there (written `pub`, or a named `impl`, visible wherever its trait is: `publish`) and
    /// each struct's fields not written `pub`.
    pub fn exposure(&self) -> crate::surface::Shown {
        let items = (self.item_vis.iter())
            .filter(|(_, (_, public))| *public)
            .map(|(core, _)| core.clone())
            .collect();
        let private_fields = (self.struct_vis.iter())
            .map(|(core, v)| (core.clone(), v.private.clone()))
            .collect();
        crate::surface::Shown {
            items,
            private_fields,
        }
    }

    /// The file declaring user item `core`.
    pub fn home_file(&self, core: &str) -> Option<FileId> {
        self.item_vis.get(core).map(|&(f, _)| f)
    }

    /// Whether `core` is a user item's Core W name.
    pub fn is_user_item(&self, core: &str) -> bool {
        self.item_vis.contains_key(core)
    }

    /// Whether `file`'s module declares or imports an item named `name` (a variant is none).
    pub fn names_own_item(&self, file: FileId, name: &str) -> bool {
        (self.modules.get(&file))
            .is_some_and(|m| m.items.contains_key(name) || m.imported_items.contains_key(name))
    }

    /// Whether `name` is in `file`'s scope in any namespace: an item it declares or imports, a
    /// variant of its own enums or of one it imports, or a module it imports. Prelude items are
    /// not looked at: no std item takes a prelude item's name, and std's are all its caller asks.
    pub fn binds_name(&self, file: FileId, name: &str) -> bool {
        self.modules.get(&file).is_some_and(|m| {
            m.items.contains_key(name)
                || m.imported_items.contains_key(name)
                || m.variants.contains_key(name)
                || m.enum_variants.contains_key(name)
                || m.imported_modules.contains_key(name)
        })
    }

    /// The paths of the `pub` items named `name` that loaded modules declare, std's, the entry
    /// and `from` aside, in order: what a `use` in `from` could bring in.
    pub fn importable(&self, from: FileId, name: &str) -> Vec<String> {
        let mut found: Vec<String> = (self.modules.iter())
            .filter(|&(&f, m)| f != from && f != FileId::ENTRY && !m.path.is_empty())
            .filter(|&(&f, m)| !self.in_std(f) && m.items.get(name).is_some_and(|e| e.public))
            .filter_map(|(&f, _)| {
                Some(format!("{}::{name}", self.module_from(from, f)?.join("::")))
            })
            .collect();
        found.sort();
        found
    }

    /// The path a `use` in `from` names module `to` by: one it loads it by already; else, in one
    /// package, the path after the package's name; else through the dependency its package
    /// reaches `to`'s by, under the name its `dep` line gives. `None` where no `use` would load it.
    fn module_from(&self, from: FileId, to: FileId) -> Option<Vec<String>> {
        let (a, b) = (self.modules.get(&from)?, self.modules.get(&to)?);
        if self.in_std(to) {
            return Some(b.path.clone());
        }
        let loaded = (a.loaded.iter()).filter(|&(_, f)| *f == to).map(|(p, _)| p);
        if let Some(path) = loaded.min_by_key(|p| (p.len(), *p)) {
            return Some(path.clone());
        }
        if !b.package {
            return (!a.package).then(|| b.path.clone());
        }
        let (package, rest) = b.path.split_first()?;
        if a.package && a.path.first() == Some(package) {
            return Some(rest.to_vec());
        }
        let own = |m: &ModuleInfo| {
            m.package == a.package && (!a.package || m.path.first() == a.path.first())
        };
        let dep = (self
            .modules
            .values()
            .filter(|m| own(m))
            .flat_map(|m| &m.loaded))
        .filter(|&(path, f)| {
            let to = self.modules.get(f);
            path.len() > 1 && to.is_some_and(|t| t.package && t.path.first() == Some(package))
        })
        .map(|(path, _)| &path[0])
        .min()?;
        Some([std::slice::from_ref(dep), rest].concat())
    }

    /// Item `core` as `from` would import it (`module_from`), else its `item_path`.
    pub fn path_from(&self, from: FileId, core: &str) -> String {
        let module = (self.home_file(core))
            .filter(|f| *f != FileId::ENTRY)
            .and_then(|f| self.module_from(from, f))
            .filter(|m| !m.is_empty());
        match module {
            Some(m) => format!("{}::{}", m.join("::"), self.declared_name(core)),
            None => self.item_path(core),
        }
    }

    /// Whether `core` is a user item declared outside std.
    pub fn declared_outside_std(&self, core: &str) -> bool {
        (self.item_vis.get(core))
            .and_then(|(file, _)| self.modules.get(file))
            .is_some_and(|m| m.path.first().is_none_or(|p| p != crate::stdlib::NAME))
    }

    /// Whether `file` is a module of std.
    pub fn in_std(&self, file: FileId) -> bool {
        (self.modules.get(&file))
            .is_some_and(|m| m.path.first().is_some_and(|p| p == crate::stdlib::NAME))
    }

    /// The file of the module whose path is `path`.
    pub fn file_of_module(&self, path: &[&str]) -> Option<FileId> {
        (self.modules.iter())
            .find(|(_, m)| m.path.iter().map(String::as_str).eq(path.iter().copied()))
            .map(|(&f, _)| f)
    }

    /// Whether variant name `name` is one `file`'s module shares (`find_shared_variants`).
    pub fn shares_variant(&self, file: FileId, name: &str) -> bool {
        self.shared_variants.contains_key(&(file, name.to_string()))
    }

    /// The Core W name of item `surface_name` of `file`: suffixed by its module path, except the
    /// entry's `main`, the program's root (surface.md §11). A root-module item named as a
    /// built-in takes `__0`, which no module path spells: Core W reads a call of a built-in's
    /// name as the built-in whatever binds it, and the item shadows it in its module (§7). So
    /// does one named by a type word of Core W's (`Slice`, `Mutex`).
    pub fn mangle(&self, file: FileId, surface_name: &str) -> String {
        let builtin = || {
            crate::syntax::Builtin::from_name(surface_name).is_some()
                || super::core_type_word(surface_name)
                || super::hidable_type(surface_name)
        };
        match self.modules.get(&file) {
            Some(_) if file == FileId::ENTRY && surface_name == "main" => "main".to_string(),
            Some(m) if m.suffix.is_empty() && builtin() => format!("{surface_name}__0"),
            Some(m) => format!("{surface_name}{}", m.suffix),
            None => surface_name.to_string(),
        }
    }

    /// The Core W name of variant `name` of enum `enum_core` declared in `file`: `mangle`'s,
    /// or `E__m__0V` when the module shares the name (`find_shared_variants`). The segment `0V`
    /// begins with a digit, which no identifier does and elaboration's counters (`__2`, `__0`)
    /// follow only with `__` or the name's end, so no method (`E__m__V`), const or other item
    /// is spelled so (surface.md §11 "Variant names").
    pub fn variant_core_name(&self, file: FileId, enum_core: &str, name: &str) -> String {
        match self.shares_variant(file, name) {
            true => format!("{enum_core}__0{name}"),
            false => self.mangle(file, name),
        }
    }

    /// How messages name `file`'s module: its path, else its stem.
    pub fn module_display(&self, file: FileId) -> String {
        self.modules.get(&file).map_or_else(String::new, |m| {
            if m.path.is_empty() {
                m.stem.clone()
            } else {
                m.path.join("::")
            }
        })
    }

    /// The fields of struct `strukt` (a Core W name) code in `from` may not name: its private
    /// ones outside its module (surface.md §11), with the struct's visibility record.
    pub fn hidden_fields(&self, strukt: &str, from: FileId) -> Option<&StructVis> {
        self.struct_vis.get(strukt).filter(|v| v.file != from)
    }

    /// The module `segs` names from `from_file`: one it `use`s by its last segment (`use
    /// std::fs;`, then `fs`), or one a `use` line of the file loads, by its full path
    /// (`std::fs`). Modules are reached only through the file's own `use` lines.
    pub fn module_named(&self, from_file: FileId, segs: &[ast::Ident]) -> Option<FileId> {
        let m = self.modules.get(&from_file)?;
        if let [one] = segs
            && let Some(&(f, _)) = m.imported_modules.get(&one.name)
        {
            return Some(f);
        }
        let key: Vec<String> = segs.iter().map(|s| s.name.clone()).collect();
        m.loaded.get(&key).copied()
    }

    /// The Core W name of the item `q` names in `file`, recording nothing.
    pub fn peek_item(&self, file: FileId, q: &ast::QualName) -> Option<String> {
        let name = &q.name.name;
        let entry = match q.module.is_empty() {
            true => {
                let m = self.modules.get(&file)?;
                (m.items.get(name)).or_else(|| m.imported_items.get(name))?
            }
            false => self
                .modules
                .get(&self.module_named(file, &q.module)?)?
                .items
                .get(name)?,
        };
        Some(entry.core_name.clone())
    }

    /// Whether `file` declares or imports the item named `core` in Core W (a trait or a handler:
    /// its two callers' tie-breaks, which never ask of a variant).
    pub fn names_item(&self, file: FileId, core: &str) -> bool {
        self.name_in(file, core).is_some()
    }

    /// The name `file` gives the item named `core` in Core W: its own declaration's, else the
    /// one its `use` binds (an alias, `use ast::{Expr as E}`; the least of several).
    pub fn name_in(&self, file: FileId, core: &str) -> Option<&str> {
        fn named<'m>(items: &'m HashMap<String, ItemEntry>, core: &str) -> Option<&'m str> {
            (items.iter())
                .filter(|(_, e)| e.core_name == core)
                .map(|(n, _)| n.as_str())
                .min()
        }
        let m = self.modules.get(&file)?;
        named(&m.items, core).or_else(|| named(&m.imported_items, core))
    }

    /// Whether `name`, which `lookup_in_file` left unresolved in `from_file`, is an item of the
    /// root module seen from another: its Core W name is the bare name, so a fallback to the
    /// written name would reach it (decision 5310).
    pub fn root_item_unseen(&self, from_file: FileId, name: &str) -> bool {
        from_file != FileId::ENTRY
            && (self.modules.get(&FileId::ENTRY))
                .is_some_and(|m| m.items.contains_key(name) || m.variants.contains_key(name))
    }

    /// The name item `core` is declared with in its module (without its module's suffix).
    pub fn declared_name<'c>(&self, core: &'c str) -> &'c str {
        let module = (self.item_vis.get(core)).and_then(|(f, _)| self.modules.get(f));
        (module.and_then(|m| core.strip_suffix(m.suffix.as_str()))).unwrap_or(core)
    }

    /// Item `core`'s path from the root module: its module's path, then its declared name.
    pub fn item_path(&self, core: &str) -> String {
        let name = self.declared_name(core);
        let module = (self.item_vis.get(core))
            .filter(|(f, _)| *f != FileId::ENTRY)
            .and_then(|(f, _)| self.modules.get(f))
            .filter(|m| !m.path.is_empty());
        match module {
            Some(m) => format!("{}::{name}", m.path.join("::")),
            None => name.to_string(),
        }
    }

    /// How the root module writes Core W item `core`: a prelude item's name, or the surface name
    /// of one of the root module's own (whose Core W name carries its package's suffix, or
    /// `mangle`'s `__0`).
    pub fn root_spelling<'c>(&self, core: &'c str) -> Option<&'c str> {
        if self.prelude_names.contains_key(core) {
            return Some(core);
        }
        let &(file, _) = self.item_vis.get(core)?;
        let suffix = &self
            .modules
            .get(&file)
            .filter(|_| file == FileId::ENTRY)?
            .suffix;
        Some(match suffix.is_empty() {
            true => core.strip_suffix("__0").unwrap_or(core),
            false => core.strip_suffix(suffix.as_str()).unwrap_or(core),
        })
    }

    /// How `file` may write Core W item `core`: the name it declares or imports it by, a prelude
    /// item's name, else its path from the module declaring it, which a private item has none of.
    pub fn spelling_in(&self, file: FileId, core: &str) -> Option<String> {
        let m = self.modules.get(&file)?;
        let named = |t: &HashMap<String, ItemEntry>| {
            (t.iter().filter(|(_, e)| e.core_name == core))
                .map(|(n, _)| n)
                .min()
                .cloned()
        };
        if let Some(n) = named(&m.items).or_else(|| named(&m.imported_items)) {
            return Some(n);
        }
        if self.prelude_names.contains_key(core) {
            return Some(core.to_string());
        }
        let &(home, public) = self.item_vis.get(core)?;
        let home = self.modules.get(&home).filter(|_| public)?;
        let name = (home.items.iter())
            .find(|(_, e)| e.core_name == core)?
            .0
            .clone();
        Some(format!("{}::{name}", home.path.join("::")))
    }

    /// Declares a type or region parameter binder.
    pub fn add_tparam_binder(&mut self, b: TParamBinder) {
        let named = self.tparam_binders.or_default(b.name.clone());
        // After every binder of the same file whose scope starts no later.
        let key = |x: &TParamBinder| (x.scope.file, x.scope.lo);
        let at = named.partition_point(|x| key(x) <= key(&b));
        named.insert(at, b);
    }

    /// The innermost parameter named `name` whose item scope contains `at`: of the binders
    /// whose scope does, the one starting last (the last declared of those).
    pub fn tparam_binder(&self, name: &str, at: Span) -> Option<Span> {
        let named = self.tparam_binders.get(name)?;
        let end = named.partition_point(|b| (b.scope.file, b.scope.lo) <= (at.file, at.lo));
        (named[..end].iter().rev())
            .take_while(|b| b.scope.file == at.file)
            .find(|b| at.hi <= b.scope.hi)
            .map(|b| b.at)
    }

    /// Records that `owner::name` is `ty` where `scope` covers it, once.
    pub fn bind_assoc(&mut self, scope: Span, owner: &str, name: &str, ty: Ty) {
        let known = (self.assoc_binders.get(&scope.file).into_iter().flatten())
            .any(|b| b.scope == scope && b.owner == owner && b.name == name);
        if !known {
            self.assoc_binders.or_default(scope.file).push(AssocBinder {
                scope,
                owner: owner.to_string(),
                name: name.to_string(),
                ty,
            });
        }
    }

    /// What `owner::name` is where `at` is: what the innermost scope covering it binds.
    pub fn assoc(&self, owner: &str, name: &str, at: Span) -> Option<&Ty> {
        (self.assoc_binders.get(&at.file).into_iter().flatten())
            .filter(|b| {
                b.owner == owner && b.name == name && b.scope.lo <= at.lo && at.hi <= b.scope.hi
            })
            .max_by_key(|b| b.scope.lo)
            .map(|b| &b.ty)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A declared item's visibility is its own; an undeclared name is no user item, so it is
    /// declared neither in std nor outside it.
    #[test]
    fn declared_items_have_their_visibility() {
        let mut scope = Scope::default();
        scope.declare_item(FileId::ENTRY, "a", "a__m", false);
        assert_eq!(scope.vis("a__m"), Some((FileId::ENTRY, false)));
        assert!(scope.is_user_item("a__m") && !scope.is_user_item("b"));
        assert_eq!(scope.vis("b"), None);
        assert!(!scope.declared_outside_std("b"));
    }

    /// An item is declared outside std when its module's path does not start at `std`: the
    /// root module's and a user module's items are, a std module's are not.
    #[test]
    fn std_items_are_not_declared_outside_std() {
        let mut scope = Scope::default();
        let (util, cmp) = (FileId::User(2), FileId::User(3));
        let at = |path: &[&str]| ModuleInfo {
            path: path.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        };
        scope.modules.insert(FileId::ENTRY, at(&[]));
        scope.modules.insert(util, at(&["util"]));
        scope.modules.insert(cmp, at(&[crate::stdlib::NAME, "cmp"]));
        scope.declare_item(FileId::ENTRY, "a", "a", false);
        scope.declare_item(util, "b", "b__util", true);
        scope.declare_item(cmp, "Order", "Order__std__cmp", true);
        assert!(scope.declared_outside_std("a") && scope.declared_outside_std("b__util"));
        assert!(!scope.declared_outside_std("Order__std__cmp"));
    }
}
