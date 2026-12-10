//! What a schema build compiled, the one definition of when a kept build (`prove`, `pass.json`)
//! and a kept recording (`suite`, `store`) still stand for the checkout. Its files are those
//! `inputs::global` names (the library's and the build's) and those each target's dep-info lists
//! in the tree (its test sources and the files they include), each by its content as the pass
//! copied it, before the schema was written; beside them each target's compile-time variables.
//! A kept build stands while every file hashes the same in the checkout; a kept recording also
//! needs the toolchain, the driver and the test environment unchanged (`suite::global_key`), and
//! what its test read (`inputs`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::inputs::{self, Hasher};

/// A target's compile inputs outside the global files.
#[derive(Debug, PartialEq)]
struct Compiled {
    files: Vec<String>,
    /// `# env-dep:` lines, the tree's path written `<tree>`.
    vars: Vec<String>,
}

#[derive(Debug, PartialEq)]
pub struct Sources {
    /// From the tree's root: each file the build depends on, and its `inputs::file_key`.
    files: BTreeMap<String, u128>,
    /// Per target of the build, in its order; `None` without dep-info.
    targets: Vec<Option<Compiled>>,
}

impl Sources {
    /// The sources of the build of `tree` whose test executables are `exes`; `copied` keys every
    /// file of the tree as copied.
    pub fn new(tree: &Path, copied: &BTreeMap<String, u128>, exes: &[PathBuf]) -> Sources {
        let mut files: BTreeMap<String, u128> = (copied.iter())
            .filter(|(rel, _)| inputs::global(rel))
            .map(|(rel, &k)| (rel.clone(), k))
            .collect();
        let at = tree.to_str().unwrap_or_default();
        let targets = (exes.iter())
            .map(|exe| {
                let mut d = exe.clone().into_os_string();
                d.push(".d");
                let text = std::fs::read_to_string(PathBuf::from(d)).ok()?;
                let (deps, vars) = inputs::dep_info(&text);
                let mut own = Vec::new();
                for dep in deps {
                    // cargo names the package's own sources from its root, others' absolutely.
                    let p = Path::new(&dep);
                    let Some(rel) = (match p.strip_prefix(tree) {
                        Ok(rel) => rel.to_str(),
                        Err(_) => p.is_relative().then_some(dep.as_str()),
                    }) else {
                        continue;
                    };
                    if let Some(&k) = copied.get(rel)
                        && !inputs::global(rel)
                    {
                        files.insert(rel.to_string(), k);
                        own.push(rel.to_string());
                    }
                }
                own.sort();
                own.dedup();
                Some(Compiled {
                    files: own,
                    vars: vars.iter().map(|v| v.replace(at, "<tree>")).collect(),
                })
            })
            .collect();
        Sources { files, targets }
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// The key of the library's and the build's files.
    pub fn global(&self) -> u128 {
        let mut h = Hasher::new();
        for (rel, &k) in self.files.iter().filter(|(rel, _)| inputs::global(rel)) {
            h.str(rel).u128(k);
        }
        h.finish()
    }

    /// The key of target `t`'s own compile inputs; `None` without its dep-info.
    pub fn compiled(&self, t: usize) -> Option<u128> {
        let c = self.targets.get(t)?.as_ref()?;
        let mut h = Hasher::new();
        for rel in &c.files {
            h.str(rel).u128(self.files[rel]);
        }
        for v in &c.vars {
            h.str(v);
        }
        Some(h.finish())
    }

    /// The files whose content in `root` is no longer what was built.
    pub fn changed(&self, root: &Path) -> Vec<&str> {
        (self.files.iter())
            .filter(|(rel, k)| inputs::content(&root.join(rel)) != Some(**k))
            .map(|(rel, _)| rel.as_str())
            .collect()
    }

    pub fn to_json(&self) -> Value {
        let files: BTreeMap<&str, String> = (self.files.iter())
            .map(|(rel, k)| (rel.as_str(), format!("{k:032x}")))
            .collect();
        let targets: Vec<Value> = (self.targets.iter())
            .map(|c| match c {
                Some(c) => json!({ "files": c.files, "vars": c.vars }),
                None => Value::Null,
            })
            .collect();
        json!({ "files": files, "targets": targets })
    }

    pub fn from_json(v: &Value) -> Option<Sources> {
        let files = (v["files"].as_object()?.iter())
            .map(|(rel, k)| Some((rel.clone(), u128::from_str_radix(k.as_str()?, 16).ok()?)))
            .collect::<Option<BTreeMap<_, _>>>()?;
        let strings = |v: &Value| -> Option<Vec<String>> {
            (v.as_array()?.iter())
                .map(|s| s.as_str().map(str::to_string))
                .collect()
        };
        let targets = (v["targets"].as_array()?.iter())
            .map(|c| match c {
                Value::Null => Some(None),
                c => Some(Some(Compiled {
                    files: strings(&c["files"])?,
                    vars: strings(&c["vars"])?,
                })),
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Sources { files, targets })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Global files and those a target's dep-info lists are sources, the target's own apart;
    /// a file no build read is not; the record reads back as written.
    #[test]
    fn sources_are_the_global_files_and_the_dep_info() {
        let root = std::env::temp_dir().join(format!("weir-mutants-src-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let tree = root.join("tree");
        std::fs::create_dir_all(tree.join("src")).unwrap();
        std::fs::create_dir_all(tree.join("tests")).unwrap();
        for (rel, text) in [
            ("Cargo.toml", "[package]"),
            ("src/lib.rs", "fn f() {}"),
            ("tests/t.rs", "#[test] fn t() {}"),
            ("tests/case.w", "a"),
        ] {
            std::fs::write(tree.join(rel), text).unwrap();
            std::fs::create_dir_all(root.join(rel).parent().unwrap()).unwrap();
            std::fs::write(root.join(rel), text).unwrap();
        }
        let copied: BTreeMap<String, u128> =
            ["Cargo.toml", "src/lib.rs", "tests/t.rs", "tests/case.w"]
                .into_iter()
                .map(|r| (r.to_string(), inputs::content(&tree.join(r)).unwrap()))
                .collect();
        let exe = root.join("t-1");
        std::fs::write(
            root.join("t-1.d"),
            format!(
                "{}: src/lib.rs tests/t.rs {}/tests/t.rs /home/x/.cargo/dep.rs\n# env-dep:CARGO_MANIFEST_DIR={}\n",
                exe.display(),
                tree.display(),
                tree.display()
            ),
        )
        .unwrap();
        let s = Sources::new(&tree, &copied, &[exe, root.join("gone")]);
        assert_eq!(
            s.files.keys().collect::<Vec<_>>(),
            ["Cargo.toml", "src/lib.rs", "tests/t.rs"]
        );
        assert!(s.compiled(0).is_some() && s.compiled(1).is_none());
        assert_eq!(
            s.targets[0].as_ref().unwrap().vars,
            ["CARGO_MANIFEST_DIR=<tree>"]
        );
        assert_eq!(Sources::from_json(&s.to_json()).as_ref(), Some(&s));
        assert!(s.changed(&root).is_empty());
        std::fs::write(root.join("tests/case.w"), "b").unwrap();
        assert!(s.changed(&root).is_empty(), "a file no build read");
        let (global, compiled) = (s.global(), s.compiled(0));
        std::fs::write(root.join("tests/t.rs"), "").unwrap();
        assert_eq!(s.changed(&root), ["tests/t.rs"]);
        std::fs::write(tree.join("tests/t.rs"), "").unwrap();
        let copied2: BTreeMap<String, u128> = (copied.keys())
            .map(|r| (r.clone(), inputs::content(&tree.join(r)).unwrap()))
            .collect();
        let s2 = Sources::new(&tree, &copied2, &[root.join("t-1")]);
        assert_eq!(s2.global(), global, "a test source is no global file");
        assert_ne!(s2.compiled(0), compiled);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
