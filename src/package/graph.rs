//! The dependency graph (decisions 4100, 4101, 4103, 4106): the packages of a program's files
//! and, transitively, the packages their `dep` lines name, each read from its own manifest. A
//! package is identified by its source (its canonical root: a directory, or a fetched git
//! revision); a `dep` line's name is the depender's local alias for it. The graph's rules are
//! judged on the manifests alone, so they hold whichever files a program loads: a graph holds
//! one package per declared name, since a package's items and `.iface` are named by it
//! (R-DepName), no package depends on itself (R-DepCycle), a dependency's source holds a
//! package and a git package's dependencies are git revisions (R-DepSource), a dependency whose
//! manifest grants `unsafe` is accepted on its `dep` line (R-UnsafeDep), and each git package is
//! pinned at its revision in the lockfile of every root that reaches it and fetched (R-Lock).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use super::lock::{self, LOCKFILE};
use super::{Dep, Package, Rev, Source, read_manifest};
use crate::diagnostics::{Code, Diagnostic, Location, PackageRule, Severity};
use crate::surface::MANIFEST;
use crate::syntax::FileId;

/// A package of the graph: its root, canonical and as messages show it, its manifest, and
/// whether it was fetched by git (and so lives in the cache).
pub(crate) struct Node {
    pub canon: PathBuf,
    pub shown: PathBuf,
    pub package: Package,
    pub git: bool,
}

/// A resolved `dep` line: the depending node, the line's index among its `deps`, and the node
/// it names.
#[derive(Clone, Copy)]
pub(crate) struct Edge {
    pub from: usize,
    pub dep: usize,
    pub to: usize,
}

/// A rule broken at a line of a manifest or lockfile.
pub(crate) struct Problem {
    pub rule: PackageRule,
    pub file: PathBuf,
    pub line: usize,
    pub width: usize,
    pub msg: String,
}

impl Problem {
    pub fn diagnostic(&self) -> Diagnostic {
        Diagnostic {
            code: Code::Package(self.rule),
            severity: Severity::Error,
            primary: line_location(&self.file, self.line, self.width),
            message: self.msg.clone(),
            notes: Vec::new(),
            chain: Vec::new(),
            fixes: Vec::new(),
            tag: None,
        }
    }
}

/// Line `line` of the manifest or lockfile `file`, `width` characters wide.
pub(crate) fn line_location(file: &Path, line: usize, width: usize) -> Location {
    let line = line.max(1) as u32;
    Location {
        file_id: FileId::OUTSIDE,
        file: file.display().to_string(),
        line,
        col: 1,
        end_line: line,
        end_col: width as u32 + 1,
    }
}

#[derive(Default)]
pub(crate) struct Graph {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    pub problems: Vec<Problem>,
}

/// A package to start the walk from: its root, canonical and as shown, and its manifest.
pub(crate) struct Start {
    pub canon: PathBuf,
    pub shown: PathBuf,
    pub package: Package,
}

impl Graph {
    /// The node rooted at canonical `canon`.
    pub fn node(&self, canon: &Path) -> Option<usize> {
        self.nodes.iter().position(|n| n.canon == canon)
    }

    /// The `dep` line of `e`.
    pub fn dep(&self, e: Edge) -> &Dep {
        &self.nodes[e.from].package.deps[e.dep]
    }

    /// The manifest of node `n`, as shown.
    pub fn manifest(&self, n: usize) -> PathBuf {
        self.nodes[n].shown.join(MANIFEST)
    }
}

/// How a walk finds the tree of a git dependency (its line, URL and revision): its directory,
/// `None` when it is not fetched, or why the walk stops.
pub(crate) type FindGit<'a, E> = dyn FnMut(&Dep, &str, &Rev) -> Result<Option<PathBuf>, E> + 'a;

impl Graph {
    /// Walks the graph from `starts`, following each `dep` line: a `path` directory from its
    /// package's root, a `git` revision as `git` finds it (`Ok(None)`: not fetched, R-Lock). An
    /// unreadable or invalid manifest stops the walk (`E::from`), as the program's own does.
    pub fn walk<E: From<String>>(starts: Vec<Start>, git: &mut FindGit<'_, E>) -> Result<Graph, E> {
        let mut g = Graph::default();
        for s in starts {
            if g.node(&s.canon).is_none() {
                g.nodes.push(Node {
                    canon: s.canon,
                    shown: s.shown,
                    package: s.package,
                    git: false,
                });
            }
        }
        let mut i = 0;
        while i < g.nodes.len() {
            let manifest = g.manifest(i);
            for (d, dep) in g.nodes[i].package.deps.clone().iter().enumerate() {
                let at = |rule, msg| Problem {
                    rule,
                    file: manifest.clone(),
                    line: dep.line,
                    width: dep.width,
                    msg,
                };
                let name = &dep.name;
                let (dir, fetched) = match &dep.source {
                    Source::Path(_) if g.nodes[i].git => {
                        let msg = format!(
                            "package `{}` is fetched by git, so its dependency `{name}` must be a git revision, not a path",
                            g.nodes[i].package.name
                        );
                        g.problems.push(at(PackageRule::DepSource, msg));
                        continue;
                    }
                    Source::Path(p) => (g.nodes[i].shown.join(p), false),
                    Source::Git { url, rev } => match git(dep, url, rev)? {
                        Some(dir) => (dir, true),
                        None => {
                            let msg = format!(
                                "dependency `{name}` (rev {rev}) is not fetched: run `weir fetch`"
                            );
                            g.problems.push(at(PackageRule::Lock, msg));
                            continue;
                        }
                    },
                };
                let Ok(canon) = std::fs::canonicalize(&dir).map(|c| c.to_path_buf()) else {
                    let msg = format!(
                        "dependency `{name}`: `{}` is not a directory",
                        dir.display()
                    );
                    g.problems.push(at(PackageRule::DepSource, msg));
                    continue;
                };
                let to = match g.node(&canon) {
                    Some(to) => to,
                    None => {
                        let manifest = canon.join(MANIFEST);
                        if !manifest.is_file() {
                            let msg = format!(
                                "dependency `{name}`: `{}` holds no {MANIFEST}, so it is no package's root",
                                dir.display()
                            );
                            g.problems.push(at(PackageRule::DepSource, msg));
                            continue;
                        }
                        let package = read_manifest(&manifest).map_err(E::from)?;
                        g.nodes.push(Node {
                            canon,
                            shown: dir.clone(),
                            package,
                            git: fetched,
                        });
                        g.nodes.len() - 1
                    }
                };
                let to_package = &g.nodes[to].package;
                if !to_package.unsafe_modules.is_empty() && !dep.unsafe_ok {
                    let modules: Vec<String> = (to_package.unsafe_modules.iter())
                        .map(|m| format!("`{}`", m.join("::")))
                        .collect();
                    let msg = format!(
                        "dependency `{name}` (package `{}`) permits `unsafe` in its modules {}: accept them by writing `unsafe` after its `dep` line's source, before any `with`",
                        to_package.name,
                        modules.join(", ")
                    );
                    g.problems.push(at(PackageRule::UnsafeDep, msg));
                }
                g.edges.push(Edge {
                    from: i,
                    dep: d,
                    to,
                });
            }
            i += 1;
        }
        g.duplicate_names();
        g.cycles();
        Ok(g)
    }

    /// R-DepName: a second package of a name already in the graph, at its `package` line.
    fn duplicate_names(&mut self) {
        let mut first: HashMap<&str, usize> = HashMap::new();
        let mut found = Vec::new();
        for (n, node) in self.nodes.iter().enumerate() {
            match first.get(node.package.name.as_str()) {
                Some(&m) => found.push((n, m)),
                None => {
                    first.insert(&node.package.name, n);
                }
            }
        }
        for (n, m) in found {
            let name = &self.nodes[n].package.name;
            let msg = format!(
                "package `{name}` at `{}` and package `{name}` at `{}` are both in one dependency graph, which holds one package per name",
                self.nodes[n].shown.display(),
                self.nodes[m].shown.display()
            );
            let line = self.nodes[n].package.line;
            self.problems.push(Problem {
                rule: PackageRule::DepName,
                file: self.manifest(n),
                line,
                width: format!("package {name}").chars().count(),
                msg,
            });
        }
    }

    /// R-DepCycle: each `dep` line closing a cycle, at that line.
    fn cycles(&mut self) {
        #[derive(Clone, Copy, PartialEq)]
        enum Mark {
            New,
            Open,
            Done,
        }
        fn visit(
            g: &Graph,
            n: usize,
            marks: &mut [Mark],
            stack: &mut Vec<usize>,
            out: &mut Vec<(Edge, Vec<usize>)>,
        ) {
            marks[n] = Mark::Open;
            stack.push(n);
            for &e in g.edges.iter().filter(|e| e.from == n) {
                match marks[e.to] {
                    Mark::New => visit(g, e.to, marks, stack, out),
                    Mark::Open => {
                        let at = stack
                            .iter()
                            .position(|&s| s == e.to)
                            .expect("open is stacked");
                        out.push((e, stack[at..].to_vec()));
                    }
                    Mark::Done => {}
                }
            }
            stack.pop();
            marks[n] = Mark::Done;
        }
        let mut marks = vec![Mark::New; self.nodes.len()];
        let mut found = Vec::new();
        for n in 0..self.nodes.len() {
            if marks[n] == Mark::New {
                visit(self, n, &mut marks, &mut Vec::new(), &mut found);
            }
        }
        for (e, cycle) in found {
            let names: Vec<&str> = (cycle.iter().chain([&e.to]))
                .map(|&n| self.nodes[n].package.name.as_str())
                .collect();
            let dep = self.dep(e);
            let msg = format!(
                "package `{}` depends on itself: {}",
                self.nodes[e.to].package.name,
                names.join(" → ")
            );
            self.problems.push(Problem {
                rule: PackageRule::DepCycle,
                file: self.manifest(e.from),
                line: dep.line,
                width: dep.width,
                msg,
            });
        }
    }

    /// R-Lock: each git package a root reaches must be pinned at its revision in the root's
    /// lockfile. A root is a node no `dep` line names, the package of an entry or of a module
    /// an entry outside every package loads by its directory.
    pub fn lock_problems(&self) -> Vec<Problem> {
        let mut out = Vec::new();
        for root in (0..self.nodes.len()).filter(|&n| !self.edges.iter().any(|e| e.to == n)) {
            let mut reached = vec![root];
            let mut git_edges = Vec::new();
            let mut k = 0;
            while k < reached.len() {
                let from = reached[k];
                for &e in self.edges.iter().filter(|e| e.from == from) {
                    if matches!(self.dep(e).source, Source::Git { .. }) {
                        git_edges.push(e);
                    }
                    if !reached.contains(&e.to) {
                        reached.push(e.to);
                    }
                }
                k += 1;
            }
            if git_edges.is_empty() {
                continue;
            }
            let lockfile = self.nodes[root].shown.join(LOCKFILE);
            let lock = match lock::read(&self.nodes[root].canon) {
                Ok(lock) => lock.unwrap_or_default(),
                Err((line, why)) => {
                    out.push(Problem {
                        rule: PackageRule::Lock,
                        file: lockfile.clone(),
                        line,
                        width: 0,
                        msg: format!("`{}` {why}; `weir fetch` rewrites it", lockfile.display()),
                    });
                    continue;
                }
            };
            for e in git_edges {
                let dep = self.dep(e);
                let Source::Git { url, rev } = &dep.source else {
                    continue;
                };
                if lock.pins(url, rev).is_some() {
                    continue;
                }
                let msg = format!(
                    "dependency `{}` at rev {rev} is not pinned in `{}`: run `weir fetch` in `{}`",
                    dep.name,
                    lockfile.display(),
                    self.nodes[root].shown.display()
                );
                out.push(Problem {
                    rule: PackageRule::Lock,
                    file: self.manifest(e.from),
                    line: dep.line,
                    width: dep.width,
                    msg,
                });
            }
        }
        out
    }
}
