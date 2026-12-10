//! `--only-test`: the proof that a test kills a mutant, without a pass's fixed cost. A pass keeps
//! its schema build, the tree it was built from (`target/weir-mutants/tree`) and `pass.json`
//! beside them: each test executable, the build's sources (`sources.rs`, the definition the kept
//! recordings share) and each mutant's route. While every source in the checkout still hashes
//! the same, the named tests run under the named mutants on that build, the checkout's other
//! files (a new case file) copied into its tree first; otherwise the mutants are listed and the
//! schema built again, without recording. Writes nothing to `mutants.out`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use serde_json::{Value, json};

use crate::compile;
use crate::exec::{Cap, Exit};
use crate::run;
use crate::schema::{Mode, SetAside};
use crate::sources::Sources;
use crate::standalone::Slot;
use crate::suite::{self, Env};

/// Where a pass's schema build, its tree and `pass.json` live, from the checkout's root.
pub const BUILD_DIR: &str = "target/weir-mutants";
const STATE: &str = "pass.json";
/// A test run with no recorded CPU time to scale its timeout by.
const TIMEOUT: Duration = Duration::from_secs(3600);

/// A test named `target::name`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Label {
    pub target: String,
    pub test: String,
}

impl Label {
    pub fn parse(s: &str) -> Result<Label, String> {
        match s.split_once("::") {
            Some((target, test)) if !target.is_empty() && !test.is_empty() => Ok(Label {
                target: target.into(),
                test: test.into(),
            }),
            _ => Err(format!("--only-test {s}: expected <target>::<test name>")),
        }
    }
}

/// How the kept build tests a mutant.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Route {
    /// `WEIR_SCHEMA_MUTANT=<id>`.
    Arm(u32),
    /// Built alone: `replacement` over bytes `at` of `file`.
    Standalone {
        file: String,
        at: (usize, usize),
        replacement: String,
    },
    Unviable,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Mutant {
    pub name: String,
    /// What a test must evaluate to observe it (`Plan::identity` of its `Plan::reach`), when the
    /// build records it.
    pub reach: Option<String>,
    pub route: Route,
}

/// A pass's build as `pass.json` records it.
#[derive(Debug)]
pub struct Kept {
    pub tree: PathBuf,
    /// Per target, its test executable.
    pub exes: Vec<(String, PathBuf)>,
    /// What the build compiled.
    pub sources: Sources,
    /// Files of the tree the schema rewrote, which a refresh leaves alone.
    pub rewritten: BTreeSet<String>,
    pub mutants: Vec<Mutant>,
    /// What the build's plan set aside, which the next pass over the same plan starts from.
    pub set_aside: SetAside,
}

impl Kept {
    pub fn save(&self, root: &Path) -> Result<(), String> {
        let mutants: Vec<Value> = (self.mutants.iter())
            .map(|m| match &m.route {
                Route::Arm(id) => json!({ "name": m.name, "reach": m.reach, "arm": id }),
                Route::Standalone {
                    file,
                    at,
                    replacement,
                } => json!({
                    "name": m.name,
                    "reach": m.reach,
                    "standalone": { "file": file, "at": [at.0, at.1], "replacement": replacement },
                }),
                Route::Unviable => json!({ "name": m.name, "reach": m.reach, "unviable": true }),
            })
            .collect();
        let v = json!({
            "tree": self.tree,
            "exes": self.exes,
            "sources": self.sources.to_json(),
            "rewritten": self.rewritten,
            "mutants": mutants,
            "set_aside": {
                "key": format!("{:032x}", self.set_aside.key),
                "fns": (self.set_aside.fns.iter())
                    .map(|(f, mode, why)| json!([f, mode.name(), why]))
                    .collect::<Vec<_>>(),
                "sites": self.set_aside.sites,
                "arms": self.set_aside.arms,
            },
        });
        let path = root.join(BUILD_DIR).join(STATE);
        std::fs::write(&path, serde_json::to_string(&v).expect("json"))
            .map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn load(root: &Path) -> Result<Kept, String> {
        let path = root.join(BUILD_DIR).join(STATE);
        let text = std::fs::read_to_string(&path)
            .map_err(|_| format!("no pass has left a build ({} is missing)", path.display()))?;
        let bad = || format!("{} is not a pass's record", path.display());
        let v: Value = serde_json::from_str(&text).map_err(|_| bad())?;
        let mutants = (v["mutants"].as_array().ok_or_else(bad)?.iter())
            .map(|m| {
                let name = m["name"].as_str()?.to_string();
                let s = &m["standalone"];
                let route = if let Some(id) = m["arm"].as_u64() {
                    Route::Arm(u32::try_from(id).ok()?)
                } else if s.is_object() {
                    let at = |i: usize| usize::try_from(s["at"][i].as_u64()?).ok();
                    Route::Standalone {
                        file: s["file"].as_str()?.to_string(),
                        at: (at(0)?, at(1)?),
                        replacement: s["replacement"].as_str()?.to_string(),
                    }
                } else {
                    Route::Unviable
                };
                let reach = m["reach"].as_str().map(str::to_string);
                Some(Mutant { name, reach, route })
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(bad)?;
        let field = |k: &str| v[k].clone();
        let a = &v["set_aside"];
        let set_aside = SetAside {
            key: (a["key"].as_str())
                .and_then(|k| u128::from_str_radix(k, 16).ok())
                .ok_or_else(bad)?,
            fns: (a["fns"].as_array().ok_or_else(bad)?.iter())
                .map(|f| {
                    let f = f.as_array()?;
                    let mode = Mode::named(f.get(1)?.as_str()?)?;
                    Some((
                        usize::try_from(f.first()?.as_u64()?).ok()?,
                        mode,
                        f.get(2)?.as_str()?.to_string(),
                    ))
                })
                .collect::<Option<_>>()
                .ok_or_else(bad)?,
            sites: serde_json::from_value(a["sites"].clone()).map_err(|_| bad())?,
            arms: serde_json::from_value(a["arms"].clone()).map_err(|_| bad())?,
        };
        Ok(Kept {
            tree: serde_json::from_value(field("tree")).map_err(|_| bad())?,
            exes: serde_json::from_value(field("exes")).map_err(|_| bad())?,
            sources: Sources::from_json(&v["sources"]).ok_or_else(bad)?,
            rewritten: serde_json::from_value(field("rewritten")).map_err(|_| bad())?,
            mutants,
            set_aside,
        })
    }

    /// Why this build cannot prove `chosen` in `root` now, if it cannot.
    pub fn stale(&self, root: &Path, chosen: usize) -> Option<String> {
        if chosen == 0 {
            return Some("no mutant of the last pass's build matches --re".into());
        }
        if let Some((_, exe)) = self.exes.iter().find(|(_, e)| !e.is_file()) {
            return Some(format!("{} is gone", exe.display()));
        }
        let changed = self.sources.changed(root);
        (!changed.is_empty()).then(|| {
            let more = match changed.len() {
                1 => String::new(),
                n => format!(" and {} more", n - 1),
            };
            format!("{}{more} changed since the last pass's build", changed[0])
        })
    }

    /// Brings the kept tree to `root`'s files, but for those the schema rewrote.
    fn refresh(&self, root: &Path) -> Result<(), String> {
        crate::sync_tree(root, &self.tree, &self.rewritten).map(drop)
    }
}

/// What `--only-test` was given.
pub struct Proof<'a> {
    pub root: &'a Path,
    pub scratch: &'a Path,
    pub filters: &'a [String],
    pub tests: &'a [Label],
    pub jobs: usize,
    pub threads: usize,
}

/// A mutant's verdict under the named tests.
#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Caught {
        by: String,
        how: Option<String>,
    },
    Missed,
    /// No named test reaches what it changes, by the kept recording: none ran.
    Unreached,
    Timeout,
    Unviable(String),
}

/// Of the named tests (`groups`, per target index of `targets`), those a mutant whose reach is
/// `reach` (`Plan::identity`) may fail: all but those whose kept recording, still standing
/// (`reached`), does not hold it.
fn reaching<'a>(
    groups: &BTreeMap<usize, Vec<&'a str>>,
    targets: &[(String, PathBuf)],
    reach: Option<&str>,
    reached: &HashMap<(String, String), BTreeSet<String>>,
) -> BTreeMap<usize, Vec<&'a str>> {
    (groups.iter())
        .map(|(&t, names)| {
            let kept = (names.iter().copied())
                .filter(|&n| {
                    let label = (targets[t].0.clone(), n.to_string());
                    match (reach, reached.get(&label)) {
                        (Some(r), Some(ids)) => ids.contains(r),
                        _ => true,
                    }
                })
                .collect::<Vec<_>>();
            (t, kept)
        })
        .filter(|(_, names)| !names.is_empty())
        .collect()
}

/// Runs `p.tests` under each mutant `p.filters` names, on the kept build or the one `rebuild`
/// makes; exit 0 when every mutant is caught (or unviable), 2 when one is missed, 3 when none is
/// but one timed out.
pub fn prove(p: &Proof, rebuild: impl FnOnce() -> Result<Kept, String>) -> Result<u8, String> {
    let res = (p.filters.iter())
        .map(|f| regex::Regex::new(f).map_err(|e| format!("--re {f}: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    let chosen = |k: &Kept| -> Vec<Mutant> {
        (k.mutants.iter())
            .filter(|m| res.iter().any(|r| r.is_match(&m.name)))
            .cloned()
            .collect()
    };
    let kept = match Kept::load(p.root) {
        Ok(k) => match k.stale(p.root, chosen(&k).len()) {
            None => {
                println!(
                    "weir-mutants: on the last pass's build ({BUILD_DIR}): the {} sources it compiled are unchanged",
                    k.sources.len()
                );
                k
            }
            Some(why) => {
                println!("weir-mutants: rebuilding: {why}");
                rebuild()?
            }
        },
        Err(why) => {
            println!("weir-mutants: rebuilding: {why}");
            rebuild()?
        }
    };
    kept.refresh(p.root)?;
    let mutants = chosen(&kept);
    if mutants.is_empty() {
        return Err("no mutant matches --re".into());
    }
    let cap = Cap::from_env()?.map(std::sync::Arc::new);
    let env = Env {
        vars: suite::config_env(&kept.tree)?,
        cwd: kept.tree.clone(),
        cache: suite::cache_dir(p.scratch)?,
        cap,
    };
    // Per target the build has, its index and the tests named in it.
    let mut groups: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
    for l in p.tests {
        let Some(i) = kept.exes.iter().position(|(t, _)| *t == l.target) else {
            return Err(format!(
                "--only-test {}: no target {} in the build",
                l.test, l.target
            ));
        };
        let listed = listed(&env, &kept.exes[i].1)?;
        if !listed.contains(&l.test) {
            return Err(format!(
                "--only-test {}::{}: {} lists no such test",
                l.target, l.test, l.target
            ));
        }
        groups.entry(i).or_default().push(&l.test);
    }
    // What the kept recording says each named test reaches, where it still stands.
    let wanted: Vec<(usize, (String, String))> = (groups.iter())
        .flat_map(|(&t, names)| {
            let target = &kept.exes[t].0;
            names
                .iter()
                .map(move |n| (t, (target.clone(), n.to_string())))
        })
        .collect();
    let reached = suite::kept_reach(p.root, &kept.tree, &kept.sources, &env, &wanted);
    let logs = p.scratch.join("prove");
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    let next = AtomicUsize::new(0);
    let verdicts: Mutex<Vec<(usize, Verdict)>> = Mutex::new(Vec::new());
    let failure: Mutex<Option<String>> = Mutex::new(None);
    std::thread::scope(|s| {
        for w in 0..p.jobs.min(mutants.len()) {
            let (next, verdicts, failure, env, groups, logs) =
                (&next, &verdicts, &failure, &env, &groups, &logs);
            let (kept, mutants, reached) = (&kept, &mutants, &reached);
            s.spawn(move || {
                let mut slot: Option<(Slot, Env)> = None;
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(m) = mutants.get(i) else { break };
                    let tag = logs.join(i.to_string());
                    let groups = &reaching(groups, &kept.exes, m.reach.as_deref(), reached);
                    let v = match &m.route {
                        _ if groups.is_empty() => Ok(Verdict::Unreached),
                        Route::Unviable => Ok(Verdict::Unviable("its arm did not compile".into())),
                        Route::Arm(id) => {
                            let exes: Vec<&Path> =
                                kept.exes.iter().map(|e| e.1.as_path()).collect();
                            judge(env, p.threads, &exes, Some(*id), groups, &kept.exes, &tag)
                        }
                        Route::Standalone {
                            file,
                            at,
                            replacement,
                        } => standalone(p, w, &mut slot, env, (file, *at, replacement), &kept.exes)
                            .and_then(|built| match built {
                                Err(why) => Ok(Verdict::Unviable(why)),
                                Ok((slot_env, exes)) => {
                                    let exes: Vec<&Path> =
                                        exes.iter().map(PathBuf::as_path).collect();
                                    judge(
                                        &slot_env, p.threads, &exes, None, groups, &kept.exes, &tag,
                                    )
                                }
                            }),
                    };
                    match v {
                        Ok(v) => {
                            println!("{}", line(&m.name, &v));
                            verdicts
                                .lock()
                                .unwrap_or_else(|p| p.into_inner())
                                .push((i, v));
                        }
                        Err(e) => {
                            failure
                                .lock()
                                .unwrap_or_else(|p| p.into_inner())
                                .get_or_insert(e);
                            break;
                        }
                    }
                }
            });
        }
    });
    if let Some(e) = failure.into_inner().unwrap_or_else(|p| p.into_inner()) {
        return Err(e);
    }
    let verdicts = verdicts.into_inner().unwrap_or_else(|p| p.into_inner());
    let count = |f: fn(&Verdict) -> bool| verdicts.iter().filter(|(_, v)| f(v)).count();
    let missed = count(|v| matches!(v, Verdict::Missed | Verdict::Unreached));
    let timeout = count(|v| *v == Verdict::Timeout);
    let caught = count(|v| matches!(v, Verdict::Caught { .. }));
    println!(
        "weir-mutants: --only-test: {} mutants: {caught} caught, {missed} missed, {timeout} timeouts, {} unviable",
        verdicts.len(),
        verdicts.len() - caught - missed - timeout
    );
    Ok(if missed > 0 {
        2
    } else if timeout > 0 {
        3
    } else {
        0
    })
}

/// The report line of a mutant.
fn line(name: &str, v: &Verdict) -> String {
    match v {
        Verdict::Caught { by, how: None } => format!("caught {name} by {by}"),
        Verdict::Caught { by, how: Some(h) } => format!("caught {name} by {by} ({h})"),
        Verdict::Missed => format!("MISSED {name}"),
        Verdict::Unreached => {
            format!("MISSED {name}: no test named reaches it (the kept recording), none ran")
        }
        Verdict::Timeout => format!("TIMEOUT {name}"),
        Verdict::Unviable(why) => format!("unviable {name}: {why}"),
    }
}

/// Every test `exe` lists.
fn listed(env: &Env, exe: &Path) -> Result<BTreeSet<String>, String> {
    let out = (env.command(exe, 1))
        .args(["--list", "--format", "terse"])
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    Ok((String::from_utf8_lossy(&out.stdout).lines())
        .filter_map(|l| l.strip_suffix(": test"))
        .map(str::to_string)
        .collect())
}

/// Runs each target's named tests in one process, under mutant `id`, until one fails.
fn judge(
    env: &Env,
    threads: usize,
    exes: &[&Path],
    id: Option<u32>,
    groups: &BTreeMap<usize, Vec<&str>>,
    targets: &[(String, PathBuf)],
    tag: &Path,
) -> Result<Verdict, String> {
    let mut timed_out = false;
    for (&t, names) in groups {
        let mut log = tag.as_os_str().to_owned();
        log.push(format!(".{t}.log"));
        let log = PathBuf::from(log);
        let ran = run::run_tests(
            env,
            threads,
            exes[t],
            id,
            names,
            &log,
            TIMEOUT,
            env.cap.as_deref(),
        )?;
        match ran.exit {
            Exit::Passed => {}
            Exit::TimedOut => timed_out = true,
            Exit::Failed(death) => {
                let by = run::failed(&log).map_or_else(
                    || {
                        format!(
                            "{} (no failing test named; see {})",
                            targets[t].0,
                            log.display()
                        )
                    },
                    |n| format!("{}::{n}", targets[t].0),
                );
                return Ok(Verdict::Caught {
                    by,
                    how: death.how(),
                });
            }
        }
    }
    Ok(if timed_out {
        Verdict::Timeout
    } else {
        Verdict::Missed
    })
}

/// Builds a standalone mutant in worker `w`'s slot: its environment and executables, or why it
/// does not compile.
#[allow(clippy::type_complexity)]
fn standalone(
    p: &Proof,
    w: usize,
    slot: &mut Option<(Slot, Env)>,
    env: &Env,
    (file, at, replacement): (&str, (usize, usize), &str),
    targets: &[(String, PathBuf)],
) -> Result<Result<(Env, Vec<PathBuf>), String>, String> {
    let (slot, slot_env) = match slot {
        Some(s) => s,
        s => {
            let made = Slot::new(p.root, p.scratch, w)?;
            let e = made.env(env);
            s.insert((made, e))
        }
    };
    let names = (targets.iter())
        .map(|(t, _)| compile::named(t).ok_or_else(|| format!("{t}: not a target of TARGETS")))
        .collect::<Result<Vec<_>, _>>()?;
    let text = std::fs::read_to_string(p.root.join(file)).map_err(|e| format!("{file}: {e}"))?;
    let log = p.scratch.join(format!("prove-standalone-{w}.log"));
    match slot.build((file, &text), at, replacement, &names, &log)?.0 {
        compile::Outcome::Errors(e) => {
            Ok(Err(e.first().map_or(String::new(), |e| e.message.clone())))
        }
        compile::Outcome::Built(b) => Ok(Ok((
            Env {
                vars: slot_env.vars.clone(),
                cwd: slot_env.cwd.clone(),
                cache: slot_env.cache.clone(),
                cap: slot_env.cap.clone(),
            },
            b.exes,
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inputs;

    #[test]
    fn labels_parse_once() {
        assert_eq!(
            Label::parse("corpus::accept/A-x.w").unwrap(),
            Label {
                target: "corpus".into(),
                test: "accept/A-x.w".into()
            }
        );
        assert_eq!(Label::parse("lib::a::b").unwrap().test, "a::b");
        assert!(Label::parse("x").is_err());
        assert!(Label::parse("::x").is_err());
    }

    /// The tree of `files` under `root` and in the kept tree, and their keys as copied.
    fn copied(root: &Path, files: &[(&str, &str)]) -> BTreeMap<String, u128> {
        let tree = root.join(BUILD_DIR).join("tree");
        for (rel, text) in files {
            for at in [root, &tree] {
                std::fs::create_dir_all(at.join(rel).parent().unwrap()).unwrap();
                std::fs::write(at.join(rel), text).unwrap();
            }
        }
        (files.iter())
            .map(|(rel, _)| (rel.to_string(), inputs::content(&tree.join(rel)).unwrap()))
            .collect()
    }

    /// A kept build is stale exactly when a source changed (`sources.rs`), or its executable is
    /// gone, or it holds none of the mutants asked for; it reads back as saved.
    #[test]
    fn a_kept_build_is_stale_when_what_it_compiled_changed() {
        let root = std::env::temp_dir().join(format!("weir-mutants-kept-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let tree = root.join(BUILD_DIR).join("tree");
        let copied = copied(
            &root,
            &[
                ("Cargo.toml", "[package]"),
                ("src/lib.rs", "fn f() {}"),
                ("case.w", "a"),
            ],
        );
        let exe = root.join("exe");
        std::fs::write(&exe, "").unwrap();
        let m = Mutant {
            name: "src/lib.rs:1:1: replace f with ()".into(),
            reach: Some("fn src/lib.rs 7".into()),
            route: Route::Standalone {
                file: "src/lib.rs".into(),
                at: (8, 10),
                replacement: "{ () }".into(),
            },
        };
        let kept = Kept {
            tree: tree.clone(),
            sources: Sources::new(&tree, &copied, std::slice::from_ref(&exe)),
            exes: vec![("lib".into(), exe.clone())],
            rewritten: ["src/lib.rs".to_string()].into(),
            set_aside: SetAside {
                key: 7,
                fns: vec![(1, Mode::Bare, "const fn".into())],
                sites: vec![(2, "its probe does not compile".into())],
                arms: vec![(0, "E0308".into())],
            },
            mutants: vec![
                m.clone(),
                Mutant {
                    name: "b".into(),
                    reach: None,
                    route: Route::Arm(2),
                },
            ],
        };
        kept.save(&root).unwrap();
        let saved = kept.set_aside;
        let kept = Kept::load(&root).unwrap();
        assert_eq!(kept.set_aside, saved);
        assert_eq!(kept.mutants[0], m);
        assert_eq!(kept.mutants[1].route, Route::Arm(2));
        assert_eq!(kept.stale(&root, 1), None);
        std::fs::write(root.join("case.w"), "b").unwrap();
        assert_eq!(kept.stale(&root, 1), None);
        assert!(kept.stale(&root, 0).is_some());
        std::fs::write(root.join("src/lib.rs"), "fn f() { }").unwrap();
        assert_eq!(
            kept.stale(&root, 1).as_deref(),
            Some("src/lib.rs changed since the last pass's build")
        );
        std::fs::write(root.join("src/lib.rs"), "fn f() {}").unwrap();
        std::fs::remove_file(&exe).unwrap();
        assert!(kept.stale(&root, 1).unwrap().ends_with("exe is gone"));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A named test runs under a mutant unless its kept recording, still standing, does not
    /// reach what the mutant changes; a mutant no test reaches runs none.
    #[test]
    fn only_test_runs_a_named_test_only_where_it_reaches() {
        let targets = [
            ("t".to_string(), PathBuf::from("t")),
            ("u".into(), "u".into()),
        ];
        let groups = BTreeMap::from([(0, vec!["a", "b"]), (1, vec!["c"])]);
        let label = |t: &str, n: &str| (t.to_string(), n.to_string());
        let reached = HashMap::from([
            (label("t", "a"), BTreeSet::from(["site x".to_string()])),
            (label("t", "b"), BTreeSet::new()),
        ]);
        let r = |reach| reaching(&groups, &targets, reach, &reached);
        // `c` has no standing recording: it runs.
        assert_eq!(
            r(Some("site x")),
            BTreeMap::from([(0, vec!["a"]), (1, vec!["c"])])
        );
        assert_eq!(r(Some("site y")), BTreeMap::from([(1, vec!["c"])]));
        assert_eq!(r(None), groups);
        let groups = BTreeMap::from([(0, vec!["b"])]);
        assert!(reaching(&groups, &targets, Some("site x"), &reached).is_empty());
    }

    /// A test binary of two tests, `kills` failing under mutant 1 and `passes`, printing a custom
    /// harness's lines.
    const STUB: &str = r#"#!/bin/sh
if [ "$1" = --list ]; then printf 'kills: test\npasses: test\n'; exit 0; fi
for n in "$@"; do
    case "$n" in -*) continue ;; esac
    if [ "$n" = kills ] && [ "${WEIR_SCHEMA_MUTANT:-}" = 1 ]; then echo "FAIL kills"; exit 1; fi
    echo "ok   $n"
done
"#;

    /// `--only-test` runs on the kept build while its sources are as built, its mutants caught
    /// (exit 0) or one missed (exit 2), and rebuilds once a compiled source changed.
    #[test]
    fn only_test_runs_on_the_kept_build_until_a_source_changes() {
        use std::os::unix::fs::PermissionsExt;
        let root = std::env::temp_dir().join(format!("weir-mutants-only-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join(".cargo")).unwrap();
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join(".cargo/config.toml"), "[env]\n").unwrap();
        std::fs::write(root.join("src/lib.rs"), "fn f() {}").unwrap();
        let git = |args: &[&str]| {
            let ok = std::process::Command::new("git")
                .current_dir(&root)
                .args(args)
                .output()
                .unwrap()
                .status
                .success();
            assert!(ok, "git {args:?}");
        };
        git(&["init", "-q"]);
        git(&["add", "-A"]);
        let tree = root.join(BUILD_DIR).join("tree");
        let copied = copied(
            &root,
            &[
                ("src/lib.rs", "fn f() {}"),
                (".cargo/config.toml", "[env]\n"),
            ],
        );
        let exe = root.join(BUILD_DIR).join("stub");
        std::fs::write(&exe, STUB).unwrap();
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
        let arm = |name: &str, id| Mutant {
            name: name.into(),
            reach: None,
            route: Route::Arm(id),
        };
        let kept = Kept {
            tree: tree.clone(),
            sources: Sources::new(&tree, &copied, std::slice::from_ref(&exe)),
            exes: vec![("t".into(), exe)],
            rewritten: BTreeSet::new(),
            mutants: vec![arm("killed", 1), arm("survives", 2)],
            set_aside: SetAside::default(),
        };
        kept.save(&root).unwrap();
        let scratch = root.join("scratch");
        let tests = [
            Label::parse("t::kills").unwrap(),
            Label::parse("t::passes").unwrap(),
        ];
        let run = |re: &str| {
            let filters = [re.to_string()];
            let p = Proof {
                root: &root,
                scratch: &scratch,
                filters: &filters,
                tests: &tests,
                jobs: 2,
                threads: 1,
            };
            prove(&p, || Err("rebuilt".into()))
        };
        assert_eq!(run("^killed$"), Ok(0));
        assert_eq!(run("."), Ok(2));
        assert_eq!(run("^nothing$"), Err("rebuilt".into()));
        std::fs::write(root.join("src/lib.rs"), "fn f() { }").unwrap();
        assert_eq!(run("^killed$"), Err("rebuilt".into()));
        assert_eq!(
            line(
                "m",
                &Verdict::Caught {
                    by: "t::kills".into(),
                    how: None
                }
            ),
            "caught m by t::kills"
        );
        std::fs::remove_dir_all(&root).unwrap();
    }
}
