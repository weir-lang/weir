//! The tests a branch added or edited, which a mutant tries before the rest (a pass's own new
//! tests made 8 to 84 percent of its kills, spikes/r11904-mutants finding 7): from the paths
//! `git diff <rev>` and the untracked files name, a libtest test whose module's file changed, or
//! a case of a case-file harness whose file changed. Coarse by design: a module edited anywhere
//! brings all its tests forward.

use std::path::Path;
use std::process::Command;

/// A changed path, as the tests it can name.
#[derive(Debug, PartialEq, Eq)]
pub enum Touch {
    /// A Rust file of target `target` (`lib` for `src/`), holding module `module` (`a::b`, or
    /// empty for the crate root, whose descendants it does not claim).
    Module { target: String, module: String },
    /// Any other file: the case of a case-file harness named by it.
    File(String),
}

impl Touch {
    /// Reads a path from the tree's root; `None` for one no test is named by (shared helpers).
    pub fn parse(path: &str) -> Option<Touch> {
        let Some(rs) = path.strip_suffix(".rs") else {
            return Some(Touch::File(path.to_string()));
        };
        let module = |rest: &str| {
            let rest = rest.strip_suffix("/mod").unwrap_or(rest);
            rest.replace('/', "::")
        };
        if let Some(rest) = rs.strip_prefix("src/") {
            if rest == "main" || rest.starts_with("bin/") {
                return None;
            }
            let rest = if rest == "lib" { "" } else { rest };
            return Some(Touch::Module {
                target: "lib".into(),
                module: module(rest),
            });
        }
        let rest = rs.strip_prefix("tests/")?;
        let (target, inner) = rest.split_once('/').unwrap_or((rest, ""));
        (target != "common").then(|| Touch::Module {
            target: target.to_string(),
            module: module(inner),
        })
    }

    /// Whether test `name` of target `target` is one this change names.
    pub fn names(&self, target: &str, name: &str) -> bool {
        match self {
            Touch::Module { target: t, module } => {
                t == target
                    && match name.rsplit_once("::") {
                        None => module.is_empty(),
                        Some((parent, _)) => {
                            !module.is_empty()
                                && (parent == module
                                    || parent
                                        .strip_prefix(module.as_str())
                                        .is_some_and(|r| r.starts_with("::")))
                        }
                    }
            }
            // `accept/A-x.w`, `tests/std/x.weir (Headers)`: the case's file, from some directory.
            Touch::File(path) => {
                let case = name.split(' ').next().unwrap_or(name);
                !case.is_empty()
                    && (path == case
                        || path
                            .strip_suffix(case)
                            .is_some_and(|dir| dir.ends_with('/')))
            }
        }
    }
}

/// The paths changed in `root`'s working tree since `rev`, and the untracked ones, parsed.
pub fn touched(root: &Path, rev: &str) -> Result<Vec<Touch>, String> {
    let git = |args: &[&str]| -> Result<String, String> {
        let out = Command::new("git")
            .current_dir(root)
            .args(args)
            .output()
            .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
        if !out.status.success() {
            return Err(format!(
                "git {}: {}",
                args.join(" "),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let changed = git(&["diff", "--name-only", "--diff-filter=AMR", rev, "--"])?;
    let new = git(&["ls-files", "--others", "--exclude-standard"])?;
    Ok((changed.lines().chain(new.lines()))
        .filter_map(Touch::parse)
        .collect())
}

#[cfg(test)]
mod tests {
    use super::Touch;

    fn names(path: &str, target: &str, name: &str) -> bool {
        Touch::parse(path).is_some_and(|t| t.names(target, name))
    }

    #[test]
    fn a_libtest_module_names_its_tests_and_its_submodules() {
        let f = "src/check/units/declared.rs";
        assert!(names(f, "lib", "check::units::declared::tests::reads_back"));
        assert!(names(f, "lib", "check::units::declared::x"));
        assert!(!names(f, "lib", "check::units::declared_more::tests::x"));
        assert!(!names(f, "lib", "check::units::tests::x"));
        assert!(!names(f, "cli", "check::units::declared::tests::x"));
        let m = "src/surface/read/parse/tests/mod.rs";
        assert!(names(m, "lib", "surface::read::parse::tests::sweep::x"));
    }

    #[test]
    fn a_test_target_file_names_its_own_tests() {
        assert!(names("tests/cli.rs", "cli", "exit_codes"));
        assert!(!names("tests/cli.rs", "cli", "fixes::applies"));
        assert!(!names("tests/cli.rs", "lsp", "exit_codes"));
        assert!(names("tests/lsp/hover.rs", "lsp", "hover::over_a_field"));
        assert!(!names("tests/lsp/hover.rs", "lsp", "over_a_field"));
        // The crate root and shared helpers name nothing past themselves.
        assert!(!names("src/lib.rs", "lib", "check::tests::x"));
        assert_eq!(Touch::parse("tests/common/mod.rs"), None);
        assert_eq!(Touch::parse("src/main.rs"), None);
    }

    #[test]
    fn a_case_file_names_its_case() {
        let c = "tests/corpus/accept/A-x.w";
        assert!(names(c, "corpus", "accept/A-x.w"));
        assert!(!names(c, "corpus", "accept/A-xy.w"));
        assert!(!names(c, "corpus", "x.w"));
        let s = "tests/std/buf_sort.weir";
        assert!(names(s, "std_base", "tests/std/buf_sort.weir (Headers)"));
        assert!(names(s, "std_base", "tests/std/buf_sort.weir (Bodies)"));
        assert!(!names(s, "std_base", "tests/std/sort.weir (Headers)"));
    }
}
