//! What a pass writes, in the shape of cargo-mutants' `mutants.out/`: one name per line in
//! `caught.txt`, `missed.txt`, `timeout.txt`, `unviable.txt` and `deferred.txt`, each appended as
//! its mutant is judged (so a stopped pass keeps what it judged), then rewritten from the final
//! judgments once the pass ends (a timeout's rerun replaces its first judgment), with `rerun.txt`
//! naming the mutants rerun after a timeout, `sampled.txt` the missed ones whose verdict rests on
//! a target's sample, `outcomes.json`, and `killers.json`, the tests that killed each function's
//! mutants, which the next pass runs first. `caught.keys` and `unviable.keys` hold the same
//! mutants as their `.txt` by key (`list::Key`), which is what `--iterate` skips by: a name's
//! line and column move with any edit above it.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use serde_json::{Value, json};

pub const DIR: &str = "mutants.out";

/// The lists a pass appends to as it judges.
const LISTS: [&str; 7] = [
    "caught.txt",
    "missed.txt",
    "timeout.txt",
    "unviable.txt",
    "deferred.txt",
    "caught.keys",
    "unviable.keys",
];

#[derive(Clone, Debug)]
pub enum Outcome {
    /// A test failed; `killer` is the first failing test the output named, `how` how its process
    /// died when not by its exit status (`exec::Death::how`: at the memory cap, by a signal).
    Caught {
        killer: Option<String>,
        how: Option<String>,
    },
    /// Every selected test that ran passed.
    Missed(Reach),
    Timeout,
    Unviable {
        why: String,
    },
    /// Not run: `survivor`, a mutant of the same function, was missed after its tests ran, so a
    /// new test is owed first; `--iterate` runs it.
    Deferred {
        survivor: String,
    },
}

/// What a missed mutant's tests covered.
#[derive(Clone, Debug, PartialEq)]
pub enum Reach {
    /// No test reaches its function.
    None,
    /// Every selected test ran.
    Every,
    /// A target with a sample (`compile::Cases`) was among those selected.
    Sample(Vec<Sampled>),
}

/// Of a sampled target's (`compile::Cases`) selected tests, how many ran; of its tests, how many
/// are its candidates.
#[derive(Clone, Debug, PartialEq)]
pub struct Sampled {
    pub target: &'static str,
    pub run: usize,
    pub of: usize,
    pub candidates: usize,
    pub listed: usize,
}

impl Outcome {
    /// Whether its tests ran and passed: a survivor its function's later mutants defer to.
    pub fn survived(&self) -> bool {
        matches!(self, Outcome::Missed(Reach::Every | Reach::Sample(_)))
    }

    fn file(&self) -> &'static str {
        match self {
            Outcome::Caught { .. } => "caught.txt",
            Outcome::Missed(_) => "missed.txt",
            Outcome::Timeout => "timeout.txt",
            Outcome::Unviable { .. } => "unviable.txt",
            Outcome::Deferred { .. } => "deferred.txt",
        }
    }

    /// The list of keys beside `file`, for the outcomes `--iterate` skips.
    fn keys(&self) -> Option<&'static str> {
        match self {
            Outcome::Caught { .. } => Some("caught.keys"),
            Outcome::Unviable { .. } => Some("unviable.keys"),
            Outcome::Missed(_) | Outcome::Timeout | Outcome::Deferred { .. } => None,
        }
    }

    fn word(&self) -> &'static str {
        match self {
            Outcome::Caught { .. } => "caught",
            Outcome::Missed(_) => "MISSED",
            Outcome::Timeout => "TIMEOUT",
            Outcome::Unviable { .. } => "unviable",
            Outcome::Deferred { .. } => "DEFERRED",
        }
    }

    /// What the report line adds after the mutant.
    fn detail(&self) -> String {
        match self {
            Outcome::Caught { killer, how } => {
                let mut s = killer
                    .as_ref()
                    .map_or(String::new(), |k| format!(" by {k}"));
                if let Some(h) = how {
                    let _ = write!(s, " ({h})");
                }
                s
            }
            Outcome::Missed(Reach::None) => " (no test reaches it)".into(),
            Outcome::Missed(Reach::Sample(s)) => format!(" on a sample: {}", samples(s)),
            Outcome::Unviable { why } => format!(": {why}"),
            Outcome::Deferred { survivor } => {
                format!(": {survivor} of its function survived (--iterate runs it)")
            }
            Outcome::Missed(Reach::Every) | Outcome::Timeout => String::new(),
        }
    }
}

/// `std_base 20 of 37 (candidates 100 of 3160), …`.
fn samples(s: &[Sampled]) -> String {
    let each: Vec<String> = (s.iter())
        .map(|s| {
            format!(
                "{} {} of {} (candidates {} of {})",
                s.target, s.run, s.of, s.candidates, s.listed
            )
        })
        .collect();
    each.join(", ")
}

pub struct Judged {
    pub name: String,
    /// `list::Key`, printed.
    pub key: String,
    pub outcome: Outcome,
    /// `schema` or `standalone`.
    pub route: &'static str,
    pub tests: usize,
    pub secs: f64,
    /// CPU seconds of its build (a standalone mutant's) and test processes.
    pub cpu: f64,
    /// A rerun of a mutant that timed out: replaces its first judgment.
    pub rerun: bool,
}

/// A pass's judgments by outcome; `sampled` of the `missed` rest on a sample.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Counts {
    pub caught: usize,
    pub missed: usize,
    pub sampled: usize,
    pub timeout: usize,
    pub unviable: usize,
    pub deferred: usize,
}

/// What the previous pass left: the keys `--iterate` skips, its killers, and each test's CPU
/// seconds in its recording (`record.tsv`, by target and name).
pub struct Previous {
    pub caught: BTreeSet<String>,
    pub unviable: BTreeSet<String>,
    pub killers: BTreeMap<String, Vec<String>>,
    pub costs: HashMap<(String, String), f64>,
}

/// Reads `root/mutants.out` before it is moved aside.
pub fn previous(root: &Path) -> Previous {
    let dir = root.join(DIR);
    let names = |f: &str| -> BTreeSet<String> {
        (std::fs::read_to_string(dir.join(f))
            .unwrap_or_default()
            .lines())
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect()
    };
    let killers = std::fs::read_to_string(dir.join("killers.json"))
        .ok()
        .and_then(|t| serde_json::from_str::<BTreeMap<String, Vec<String>>>(&t).ok())
        .unwrap_or_default();
    let tsv = std::fs::read_to_string(dir.join("record.tsv")).unwrap_or_default();
    let costs = (tsv.lines().skip(1))
        .filter_map(|l| {
            let mut f = l.split('\t');
            let (target, test, cpu) = (f.next()?, f.next()?, f.next()?.parse().ok()?);
            Some(((target.to_string(), test.to_string()), cpu))
        })
        .collect();
    Previous {
        caught: names("caught.keys"),
        unviable: names("unviable.keys"),
        killers,
        costs,
    }
}

pub struct Writer {
    dir: PathBuf,
    files: Mutex<BTreeMap<&'static str, File>>,
    judged: Mutex<Vec<Judged>>,
    /// What `--iterate` carried over, name and key, and whether it was caught (else unviable).
    carried: Mutex<Vec<(String, String, bool)>>,
    total: usize,
}

impl Writer {
    /// Moves `root/mutants.out` to `mutants.out.old` (replacing it) and starts a new one.
    pub fn start(root: &Path, total: usize) -> Result<Writer, String> {
        let dir = root.join(DIR);
        let old = root.join(format!("{DIR}.old"));
        if dir.exists() {
            if old.exists() {
                std::fs::remove_dir_all(&old).map_err(|e| format!("{}: {e}", old.display()))?;
            }
            std::fs::rename(&dir, &old).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        std::fs::create_dir_all(dir.join("log")).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut files = BTreeMap::new();
        for f in LISTS {
            let file = OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join(f))
                .map_err(|e| format!("{f}: {e}"))?;
            files.insert(f, file);
        }
        Ok(Writer {
            dir,
            files: Mutex::new(files),
            judged: Mutex::new(Vec::new()),
            carried: Mutex::new(Vec::new()),
            total,
        })
    }

    pub fn log_dir(&self) -> PathBuf {
        self.dir.join("log")
    }

    /// A mutant the previous pass judged, kept in this pass's files under `--iterate`.
    pub fn carry(&self, name: &str, key: &str, caught: bool) {
        let (f, keys) = if caught {
            ("caught.txt", "caught.keys")
        } else {
            ("unviable.txt", "unviable.keys")
        };
        self.append(f, name);
        self.append(keys, key);
        let mut carried = self.carried.lock().unwrap_or_else(|p| p.into_inner());
        carried.push((name.to_string(), key.to_string(), caught));
    }

    fn append(&self, file: &'static str, line: &str) {
        let mut files = self.files.lock().unwrap_or_else(|p| p.into_inner());
        let f = files.get_mut(file).expect("opened");
        writeln!(f, "{line}").expect("mutants.out is writable");
    }

    /// Records a judgment; a rerun replaces the judgment of the same name.
    pub fn judge(&self, j: Judged) {
        self.append(j.outcome.file(), &j.name);
        if let Some(keys) = j.outcome.keys() {
            self.append(keys, &j.key);
        }
        let mut judged = self.judged.lock().unwrap_or_else(|p| p.into_inner());
        let at = if j.rerun {
            "rerun".to_string()
        } else {
            format!("{}/{}", judged.len() + 1, self.total)
        };
        println!(
            "[{at}] {} {} ({}, {} tests, {:.1}s){}",
            j.outcome.word(),
            j.name,
            j.route,
            j.tests,
            j.secs,
            j.outcome.detail()
        );
        match judged.iter_mut().find(|x| j.rerun && x.name == j.name) {
            Some(first) => *first = j,
            None => judged.push(j),
        }
    }

    /// The names judged so far as timeouts.
    pub fn timed_out(&self) -> BTreeSet<String> {
        let judged = self.judged.lock().unwrap_or_else(|p| p.into_inner());
        (judged.iter())
            .filter(|j| matches!(j.outcome, Outcome::Timeout))
            .map(|j| j.name.clone())
            .collect()
    }

    /// How many of `names` are now judged caught.
    pub fn caught_of(&self, names: &BTreeSet<String>) -> usize {
        let judged = self.judged.lock().unwrap_or_else(|p| p.into_inner());
        (judged.iter())
            .filter(|j| matches!(j.outcome, Outcome::Caught { .. }) && names.contains(&j.name))
            .count()
    }

    /// Rewrites the name lists from the final judgments (with `rerun.txt` and `sampled.txt`),
    /// and writes `outcomes.json` and `killers.json`.
    pub fn finish(
        &self,
        killers: &BTreeMap<String, Vec<String>>,
        phases: Value,
    ) -> Result<Counts, String> {
        let judged = self.judged.lock().unwrap_or_else(|p| p.into_inner());
        let mut counts = Counts::default();
        let mut list = Vec::new();
        let mut names: BTreeMap<&str, String> = (LISTS.into_iter())
            .chain(["rerun.txt", "sampled.txt"])
            .map(|f| (f, String::new()))
            .collect();
        let mut list_in = |f: &str, line: &str| {
            let text = names.get_mut(f).expect("listed");
            text.push_str(line);
            text.push('\n');
        };
        for (name, key, caught) in self
            .carried
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .iter()
        {
            let (f, keys) = if *caught {
                ("caught.txt", "caught.keys")
            } else {
                ("unviable.txt", "unviable.keys")
            };
            list_in(f, name);
            list_in(keys, key);
        }
        for j in judged.iter() {
            list_in(j.outcome.file(), &j.name);
            if let Some(keys) = j.outcome.keys() {
                list_in(keys, &j.key);
            }
            if j.rerun {
                list_in("rerun.txt", &j.name);
            }
            let extra = match &j.outcome {
                Outcome::Caught { killer, how } => {
                    counts.caught += 1;
                    json!({ "killer": killer, "killed": how })
                }
                Outcome::Missed(reach) => {
                    counts.missed += 1;
                    let sample: Vec<Value> = match reach {
                        Reach::Sample(s) => {
                            counts.sampled += 1;
                            list_in("sampled.txt", &j.name);
                            (s.iter())
                                .map(|s| {
                                    json!({
                                        "target": s.target,
                                        "run": s.run,
                                        "of": s.of,
                                        "candidates": s.candidates,
                                        "listed": s.listed,
                                    })
                                })
                                .collect()
                        }
                        Reach::None | Reach::Every => Vec::new(),
                    };
                    json!({ "reached": *reach != Reach::None, "sample": sample })
                }
                Outcome::Timeout => {
                    counts.timeout += 1;
                    json!({})
                }
                Outcome::Unviable { why } => {
                    counts.unviable += 1;
                    json!({ "why": why })
                }
                Outcome::Deferred { survivor } => {
                    counts.deferred += 1;
                    json!({ "survivor": survivor })
                }
            };
            let mut v = json!({
                "name": j.name,
                "key": j.key,
                "outcome": j.outcome.word().to_lowercase(),
                "route": j.route,
                "tests": j.tests,
                "secs": (j.secs * 10.0).round() / 10.0,
                "cpu_secs": (j.cpu * 10.0).round() / 10.0,
                "rerun": j.rerun,
            });
            v.as_object_mut()
                .expect("object")
                .extend(extra.as_object().expect("object").clone());
            list.push(v);
        }
        let out = json!({
            "tool": "weir-mutants",
            "caught": counts.caught,
            "missed": counts.missed,
            "missed_on_a_sample": counts.sampled,
            "timeout": counts.timeout,
            "unviable": counts.unviable,
            "deferred": counts.deferred,
            "phases": phases,
            "outcomes": list,
        });
        let write = |f: &str, v: &Value| {
            std::fs::write(
                self.dir.join(f),
                serde_json::to_string_pretty(v).expect("json"),
            )
            .map_err(|e| format!("{f}: {e}"))
        };
        for (f, text) in &names {
            std::fs::write(self.dir.join(f), text).map_err(|e| format!("{f}: {e}"))?;
        }
        write("killers.json", &json!(killers))?;
        write("outcomes.json", &out)?;
        Ok(counts)
    }
}
