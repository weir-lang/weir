//! The recording a pass keeps for the next (`suite.rs`): per test what its unmutated run cost and
//! reached, and the key of what that run depended on (`inputs.rs`), in a text file under the
//! checkout's `target/weir-mutants/`. Reach is kept by identity (`Plan::identity`), never by the
//! plan's numbering, so a pass over a subset of the mutants (`--iterate`) reads it too; a test's
//! inputs are codes into the store's path table (`inputs::Interner`), each set written once.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;

const HEADER: &str = "weir-mutants recording 2";

/// One test's kept recording.
#[derive(Clone, Debug, PartialEq)]
pub struct Kept {
    pub key: u128,
    pub cpu: f64,
    pub rss_kib: u64,
    /// Into `Store::ids`, sorted.
    pub reach: Vec<u32>,
    /// What it read, as input codes into `Store::paths`, or `None` when its reads were not
    /// traced (the tree is its input).
    pub inputs: Option<Arc<[u32]>>,
}

/// (target, test).
pub type Name = (String, String);

#[derive(Default, Debug, PartialEq)]
pub struct Store {
    pub global: u128,
    /// What each reach index named.
    pub ids: Vec<String>,
    /// The paths input codes number.
    pub paths: Vec<String>,
    pub tests: BTreeMap<Name, Kept>,
    /// Tests that failed unmutated when it was written: the next pass runs them first.
    pub failed: BTreeSet<Name>,
}

impl Store {
    /// The store at `path`; `None` if absent or not in this format.
    pub fn load(path: &Path) -> Option<Store> {
        Store::parse(&std::fs::read_to_string(path).ok()?)
    }

    pub fn parse(text: &str) -> Option<Store> {
        let mut lines = text.lines();
        if lines.next()? != HEADER {
            return None;
        }
        let mut s = Store::default();
        let mut sets: Vec<Arc<[u32]>> = Vec::new();
        for line in lines {
            let (tag, rest) = line.split_once(' ').unwrap_or((line, ""));
            match tag {
                "global" => s.global = u128::from_str_radix(rest, 16).ok()?,
                "id" => s.ids.push(rest.to_string()),
                "path" => s.paths.push(rest.to_string()),
                "set" => {
                    let codes = (rest.split(' ').filter(|t| !t.is_empty()))
                        .map(|t| {
                            t.parse()
                                .ok()
                                .filter(|&c: &u32| ((c >> 1) as usize) < s.paths.len())
                        })
                        .collect::<Option<Vec<u32>>>()?;
                    sets.push(codes.into());
                }
                "test" => {
                    let f: Vec<&str> = rest.split('\t').collect();
                    let [target, name, key, cpu, rss, set, reach] = f[..] else {
                        return None;
                    };
                    let inputs = match set {
                        "-" => None,
                        i => Some(Arc::clone(sets.get(i.parse::<usize>().ok()?)?)),
                    };
                    let reach = (reach.split(' ').filter(|t| !t.is_empty()))
                        .map(|t| t.parse().ok())
                        .collect::<Option<Vec<u32>>>()?;
                    let kept = Kept {
                        key: u128::from_str_radix(key, 16).ok()?,
                        cpu: cpu.parse().ok()?,
                        rss_kib: rss.parse().ok()?,
                        reach,
                        inputs,
                    };
                    s.tests.insert((target.into(), name.into()), kept);
                }
                "failed" => {
                    let (target, name) = rest.split_once('\t')?;
                    s.failed.insert((target.into(), name.into()));
                }
                _ => return None,
            }
        }
        Some(s)
    }

    /// The store as text, its path table cut to the paths its tests read.
    pub fn render(&self) -> String {
        let mut out = format!("{HEADER}\nglobal {:032x}\n", self.global);
        for id in &self.ids {
            let _ = writeln!(out, "id {id}");
        }
        let mut path_ix: HashMap<u32, u32> = HashMap::new();
        let mut set_ix: HashMap<&[u32], usize> = HashMap::new();
        let mut sets = String::new();
        for kept in self.tests.values() {
            let Some(inputs) = &kept.inputs else { continue };
            if set_ix.contains_key(&inputs[..]) {
                continue;
            }
            sets.push_str("set");
            for &code in inputs.iter() {
                let n = u32::try_from(path_ix.len()).expect("fewer than 2^31 paths");
                let p = *path_ix.entry(code >> 1).or_insert_with(|| {
                    let _ = writeln!(out, "path {}", self.paths[(code >> 1) as usize]);
                    n
                });
                let _ = write!(sets, " {}", p << 1 | (code & 1));
            }
            sets.push('\n');
            let n = set_ix.len();
            set_ix.insert(inputs, n);
        }
        out += &sets;
        for ((target, name), k) in &self.tests {
            let set = (k.inputs.as_deref()).map_or("-".to_string(), |i| set_ix[i].to_string());
            let reach: Vec<String> = k.reach.iter().map(u32::to_string).collect();
            let _ = writeln!(
                out,
                "test {target}\t{name}\t{:032x}\t{}\t{}\t{set}\t{}",
                k.key,
                k.cpu,
                k.rss_kib,
                reach.join(" ")
            );
        }
        for (target, name) in &self.failed {
            let _ = writeln!(out, "failed {target}\t{name}");
        }
        out
    }

    /// Writes the store to `path`, replacing it whole.
    pub fn save(&self, path: &Path) -> Result<(), String> {
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        let tmp = path.with_extension("tmp");
        std::fs::write(&tmp, self.render()).map_err(|e| format!("{}: {e}", tmp.display()))?;
        std::fs::rename(&tmp, path).map_err(|e| format!("{}: {e}", path.display()))
    }
}

/// Whether a name can be kept: the format separates fields by tabs and records by lines.
pub fn keepable(s: &str) -> bool {
    !s.contains(['\t', '\n', '\r'])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_store_reads_back_as_written_its_paths_cut_to_those_read() {
        // Paths 0 and 2 read (2 listed); path 1 read by no kept test.
        let set: Arc<[u32]> = vec![0 << 1, 2 << 1 | 1].into();
        let mut s = Store {
            global: 0xabc,
            ids: vec!["fn src/a.rs 10".into(), "site src/a.rs 12 20 Binary".into()],
            paths: vec![
                "tests/corpus/accept/A b.w".into(),
                "gone".into(),
                "tests/corpus/accept".into(),
            ],
            ..Store::default()
        };
        for (i, name) in ["accept/A b.w", "accept/C.w"].into_iter().enumerate() {
            s.tests.insert(
                ("corpus".into(), name.into()),
                Kept {
                    key: u128::MAX - i as u128,
                    cpu: 0.25,
                    rss_kib: 1024,
                    reach: vec![0, 1],
                    inputs: Some(Arc::clone(&set)),
                },
            );
        }
        s.tests.insert(
            ("lib".into(), "a::b".into()),
            Kept {
                key: 7,
                cpu: 1.5,
                rss_kib: 9,
                reach: vec![],
                inputs: None,
            },
        );
        s.failed.insert(("cli".into(), "x".into()));
        let text = s.render();
        assert_eq!(text.matches("\nset ").count(), 1, "one input set, shared");
        let back = Store::parse(&text).unwrap();
        assert_eq!(
            back.paths,
            ["tests/corpus/accept/A b.w", "tests/corpus/accept"]
        );
        assert_eq!(
            back.tests[&("corpus".to_string(), "accept/C.w".to_string())]
                .inputs
                .as_deref(),
            Some(&[0, 3][..])
        );
        assert_eq!(back.render(), text);
        assert_eq!(back.tests.len(), 3);
        assert_eq!(Store::parse("weir-mutants recording 1\n"), None);
    }
}
