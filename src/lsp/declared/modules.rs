//! The modules of a document's package and of the packages its manifest's `dep` lines name,
//! which completion offers whether or not the document's program loads them (reference.md §8.2):
//! each `.weir` file under the package's root by its path from that root, and each under a
//! dependency's root by that path after the dependency's alias. A package is enumerated once and
//! kept in `Published` until a manifest, or a module file it does not list or that is gone, is
//! opened, saved or closed (L-Cache); a module's file is read and its declarations parsed the
//! first time its items are asked for, and kept until its own file is opened, saved or closed.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use crate::lsp::DocEntry;
use crate::package::{self, Site};
use crate::surface::read::ast::Bodies;
use crate::surface::read::cst::Node;
use crate::surface::read::{lex, parse};
use crate::surface::{DepRoot, MANIFEST, is_module_segment};
use crate::syntax::FileId;

/// A package's modules and its dependencies', as its root and theirs held them when enumerated.
#[derive(Clone)]
pub(in crate::lsp) struct Modules {
    /// The package's root, canonical.
    root: PathBuf,
    /// The aliases its `dep` lines give, in the manifest's order.
    pub(in crate::lsp) deps: Vec<String>,
    /// Its own modules, then each dependency's, each in path order.
    pub(in crate::lsp) list: Vec<Arc<Module>>,
    /// How many of `list` are its own.
    pub(in crate::lsp) own: usize,
}

/// A module of a package or of one of its dependencies.
pub(in crate::lsp) struct Module {
    /// Its path as a `use` of a file of the package writes it: from the package's root, or from
    /// the dependency's after its alias.
    pub(in crate::lsp) path: Vec<String>,
    /// Its file.
    file: PathBuf,
    /// Its file's text and declarations, once read.
    read: OnceLock<Read>,
}

struct Read {
    text: String,
    tree: Node,
}

/// The declarations of `text`, bodies skipped.
pub(super) fn declarations(text: &str) -> Node {
    let (tokens, errors) = lex::lex(FileId::ENTRY, text);
    parse::parse_tokens(FileId::ENTRY, text, tokens, errors, Bodies::Skip).0
}

impl Module {
    fn new(path: Vec<String>, file: PathBuf) -> Module {
        Module {
            path,
            file,
            read: OnceLock::new(),
        }
    }

    fn read(&self) -> &Read {
        self.read.get_or_init(|| {
            // A file removed since the enumeration has no items.
            let text = std::fs::read_to_string(&self.file).unwrap_or_default();
            let tree = declarations(&text);
            Read { text, tree }
        })
    }

    /// Its text on disk, read the first time.
    pub(super) fn text(&self) -> &str {
        &self.read().text
    }

    /// Its declarations, parsed the first time.
    pub(super) fn tree(&self) -> &Node {
        &self.read().tree
    }
}

impl Modules {
    /// The modules of the package at `site` and of its dependencies; a dependency `weir fetch`
    /// has not fetched has none.
    pub(in crate::lsp) fn enumerate(site: &Site) -> Modules {
        fn under(root: &Path, alias: Option<&str>, out: &mut Vec<Arc<Module>>) {
            let root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
            out.extend(package::modules(&root).into_iter().map(|rel| {
                let mut file = root.join(rel.join("/"));
                file.set_extension("weir");
                let path = alias.map(str::to_string).into_iter().chain(rel).collect();
                Arc::new(Module::new(path, file))
            }));
        }
        let mut list = Vec::new();
        under(&site.canon, None, &mut list);
        let own = list.len();
        for dep in &site.package.deps {
            if let DepRoot::Dir(root) = package::dep_root(&site.written, dep) {
                under(&root, Some(&dep.name), &mut list);
            }
        }
        Modules {
            root: site.canon.clone(),
            deps: site.package.deps.iter().map(|d| d.name.clone()).collect(),
            list,
            own,
        }
    }

    /// The place in `list` of the module whose file is `file`, canonical.
    pub(in crate::lsp) fn position(&self, file: &Path) -> Option<usize> {
        self.list.iter().position(|m| m.file == file)
    }

    /// These modules with module `i`'s file to be read again.
    pub(in crate::lsp) fn reread(&self, i: usize) -> Modules {
        let mut again = self.clone();
        let m = &self.list[i];
        again.list[i] = Arc::new(Module::new(m.path.clone(), m.file.clone()));
        again
    }
}

/// A module of the package as a request reads it.
pub(in crate::lsp) enum Text<'a> {
    /// Its file on disk.
    Disk(&'a Module),
    /// An open document's text, which wins over the file.
    Open(&'a str),
}

/// What a request on a document reads of its package: its modules but the document's own, each
/// with the open document's text where one is, and the open documents under its root that are
/// on no disk yet, each placed by its path through its nearest directory on disk made canonical,
/// as the root is: a link above both (`/var` to `/private/var` on macOS) names the same place.
pub(in crate::lsp) struct Package<'a> {
    pub(in crate::lsp) modules: &'a Modules,
    /// Each of `modules.list`'s, `None` for the document itself.
    pub(in crate::lsp) texts: Vec<Option<Text<'a>>>,
    /// The open documents of the package's own that are not on disk, by module path.
    pub(in crate::lsp) unsaved: Vec<(Vec<String>, &'a str)>,
}

impl<'a> Package<'a> {
    /// The package `modules` as document `doc` reads it with `docs` open.
    pub(in crate::lsp) fn new(
        modules: &'a Modules,
        doc: &DocEntry,
        docs: &'a HashMap<String, DocEntry>,
    ) -> Package<'a> {
        let mut open: HashMap<&Path, &'a DocEntry> = HashMap::with_capacity(docs.len() * 2);
        for d in docs.values() {
            open.insert(Path::new(&d.path), d);
            if let Some(canon) = &d.canon {
                open.insert(canon, d);
            }
        }
        let mine = |file: &Path| doc.canon.as_deref() == Some(file) || Path::new(&doc.path) == file;
        let texts = (modules.list.iter())
            .map(|m| match open.get(m.file.as_path()) {
                _ if mine(&m.file) => None,
                Some(d) if d.path == doc.path => None,
                Some(d) => Some(Text::Open(&d.text)),
                None => Some(Text::Disk(m)),
            })
            .collect();
        let unsaved = (docs.values())
            .filter(|d| d.canon.is_none() && d.path != doc.path)
            .filter_map(|d| {
                let file = canonical_through_disk(Path::new(&d.path));
                Some((module_path(&modules.root, &file)?, &*d.text))
            })
            .filter(|(p, _)| !modules.list.iter().any(|m| m.path == *p))
            .collect();
        Package {
            modules,
            texts,
            unsaved,
        }
    }
}

/// `file`, which is on no disk, with its nearest ancestor that is made canonical; `file` itself
/// when none is.
fn canonical_through_disk(file: &Path) -> PathBuf {
    for dir in file.ancestors().skip(1) {
        if let (Ok(canon), Ok(rest)) = (std::fs::canonicalize(dir), file.strip_prefix(dir)) {
            return canon.join(rest);
        }
    }
    file.to_path_buf()
}

/// The module path of the `.weir` file at `file` under `root`, when each segment is one and no
/// directory between them holds a manifest: one there makes the file another package's.
fn module_path(root: &Path, file: &Path) -> Option<Vec<String>> {
    let rel = file.strip_prefix(root).ok()?;
    let dirs = file.ancestors().skip(1).take_while(|d| *d != root);
    if dirs.into_iter().any(|d| d.join(MANIFEST).exists()) {
        return None;
    }
    let stem = rel.file_stem()?.to_str()?;
    if rel.extension()? != "weir" {
        return None;
    }
    let dirs = rel.parent().into_iter().flat_map(Path::components);
    let path: Option<Vec<String>> = (dirs.map(|c| c.as_os_str().to_str().map(str::to_string)))
        .chain([Some(stem.to_string())])
        .collect();
    path.filter(|p| p.iter().all(|s| is_module_segment(s)))
}
