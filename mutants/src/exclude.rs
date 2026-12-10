//! `mutants/exclude.toml`: the mutants no pass tests, each entry with the probe that showed it
//! equivalent, unreachable or output only (in the comment above it). An entry names a mutant by
//! its [`Key`], so it follows its code through any move; when the code itself changes, the entry
//! matches nothing, which fails the pass until someone has looked at it again.
//!
//! ```toml
//! [[exclude]]
//! what = "replace && with \\|\\| in M<'a, 'p, 't>::disk_lose\\b"  # a regex, searched in `Key::what`
//! at = "if settled && self.notes.is_some() {"                     # optional: `Key::at`, exactly
//! nth = 2                                                         # optional, with `at`: `Key::nth`
//! ```

use std::fmt::Write;
use std::path::Path;

use regex::Regex;

use crate::list::{Key, Mutant};

/// From the tree's root.
pub const FILE: &str = "mutants/exclude.toml";

pub struct Exclusion {
    what: Regex,
    at: Option<Place>,
    /// Its place in the file, from 1, for a message.
    entry: usize,
}

/// The line an entry pins, and which mutant of it when it holds several.
struct Place {
    line: String,
    nth: Option<u32>,
}

impl Exclusion {
    fn matches(&self, key: &Key) -> bool {
        let here = |p: &Place| p.line == key.at && p.nth.is_none_or(|n| n == key.nth);
        self.at.as_ref().is_none_or(here) && self.what.is_match(&key.what)
    }
}

impl std::fmt::Display for Exclusion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "entry {}: what = {:?}", self.entry, self.what.as_str())?;
        if let Some(Place { line, nth }) = &self.at {
            write!(f, ", at = {line:?}")?;
            if let Some(n) = nth {
                write!(f, ", nth = {n}")?;
            }
        }
        Ok(())
    }
}

/// The entries of the file at `path`.
pub fn read(path: &Path) -> Result<Vec<Exclusion>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    parse(&text).map_err(|e| format!("{}: {e}", path.display()))
}

fn parse(text: &str) -> Result<Vec<Exclusion>, String> {
    let table: toml::Table = toml::from_str(text).map_err(|e| e.to_string())?;
    if let Some(other) = table.keys().find(|k| *k != "exclude") {
        return Err(format!("unknown key `{other}`"));
    }
    let entries = match table.get("exclude") {
        Some(toml::Value::Array(entries)) => entries.as_slice(),
        Some(_) => return Err("`exclude` is not an array of tables".into()),
        None => &[],
    };
    (entries.iter().zip(1..))
        .map(|(v, entry)| exclusion(v, entry).map_err(|e| format!("entry {entry}: {e}")))
        .collect()
}

fn exclusion(v: &toml::Value, entry: usize) -> Result<Exclusion, String> {
    let table = v.as_table().ok_or("not a table")?;
    if let Some(other) = (table.keys()).find(|k| !["what", "at", "nth"].contains(&k.as_str())) {
        return Err(format!("unknown key `{other}`"));
    }
    let text = |k: &str| match table.get(k) {
        Some(toml::Value::String(s)) => Ok(Some(s.as_str())),
        Some(_) => Err(format!("`{k}` is not a string")),
        None => Ok(None),
    };
    let what = text("what")?.ok_or("no `what`")?;
    let what = Regex::new(what).map_err(|e| format!("`what`: {e}"))?;
    let nth = match table.get("nth") {
        Some(toml::Value::Integer(n)) => match u32::try_from(*n) {
            Ok(n) if n > 0 => Some(n),
            _ => return Err("`nth` counts from 1".into()),
        },
        Some(_) => return Err("`nth` is not an integer".into()),
        None => None,
    };
    let at = match (text("at")?, nth) {
        (Some(line), nth) => Some(Place {
            line: line.to_string(),
            nth,
        }),
        (None, Some(_)) => return Err("`nth` without `at`".into()),
        (None, None) => None,
    };
    Ok(Exclusion { what, at, entry })
}

/// An entry that excludes no mutant of its tree, and the mutants its `what` alone matches: where
/// the mutation it was written for may be now.
pub struct Dead<'e> {
    entry: &'e Exclusion,
    near: Vec<(String, Key)>,
}

/// `mutants` less those an entry excludes, and the entries that exclude none.
pub fn apply(exclusions: &[Exclusion], mutants: Vec<Mutant>) -> (Vec<Mutant>, Vec<Dead<'_>>) {
    let mut used = vec![false; exclusions.len()];
    let mut near: Vec<Vec<(String, Key)>> = vec![Vec::new(); exclusions.len()];
    let mut kept = Vec::with_capacity(mutants.len());
    for m in mutants {
        let mut excluded = false;
        for (e, x) in exclusions.iter().enumerate() {
            if x.matches(&m.key) {
                used[e] = true;
                excluded = true;
            } else if !used[e] && x.at.is_some() && x.what.is_match(&m.key.what) {
                near[e].push((m.name.clone(), m.key.clone()));
            }
        }
        if !excluded {
            kept.push(m);
        }
    }
    let dead = (exclusions.iter().zip(near).zip(used))
        .filter(|(_, used)| !used)
        .map(|((entry, near), _)| Dead { entry, near })
        .collect();
    (kept, dead)
}

/// What a pass refused over `dead` says.
pub fn dead_report(dead: &[Dead]) -> String {
    let mut text = format!(
        "{FILE}: {} that match{} no mutant of this tree. The code an entry was written for has changed: read its reason against the code as it is now, then correct or remove it (docs/commands.md `just weir-mutants`).",
        match dead.len() {
            1 => "an entry".to_string(),
            n => format!("{n} entries"),
        },
        if dead.len() == 1 { "es" } else { "" },
    );
    for d in dead {
        write!(text, "\n  {}", d.entry).expect("a string");
        for (name, key) in d.near.iter().take(5) {
            write!(
                text,
                "\n    its `what` is now {name}\n      at = {:?}, nth = {}",
                key.at, key.nth
            )
            .expect("a string");
        }
        if d.near.len() > 5 {
            write!(text, "\n    and {} more", d.near.len() - 5).expect("a string");
        }
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::list::tests::mutant;

    const AND: &str = "replace && with || in f";

    fn excluded(file: &str, mutants: Vec<Mutant>) -> (Vec<String>, String) {
        let exclusions = parse(file).unwrap();
        let (kept, dead) = apply(&exclusions, mutants);
        let kept = (kept.iter())
            .map(|m| format!("{} @ {} #{}", m.key.what, m.key.at, m.key.nth))
            .collect();
        let report = if dead.is_empty() {
            String::new()
        } else {
            dead_report(&dead)
        };
        (kept, report)
    }

    #[test]
    fn an_entry_excludes_by_what_then_line_then_which_of_the_line() {
        let all = || {
            vec![
                mutant(AND, "a && b && c", 1),
                mutant(AND, "a && b && c", 2),
                mutant(AND, "d && e", 1),
                mutant("replace < with <= in f", "a < b", 1),
            ]
        };
        let by_what = "[[exclude]]\nwhat = 'replace && with \\|\\| in f$'\n";
        assert_eq!(
            excluded(by_what, all()).0,
            ["replace < with <= in f @ a < b #1"]
        );
        let by_line = "[[exclude]]\nwhat = 'in f$'\nat = 'a && b && c'\n";
        assert_eq!(excluded(by_line, all()).0.len(), 2);
        let by_nth = "[[exclude]]\nwhat = 'in f$'\nat = 'a && b && c'\nnth = 2\n";
        let (kept, report) = excluded(by_nth, all());
        assert_eq!(kept.len(), 3);
        assert_eq!(kept[0], "replace && with || in f @ a && b && c #1");
        assert_eq!(report, "");
    }

    #[test]
    fn an_entry_whose_line_changed_is_reported_with_where_its_mutation_is_now() {
        let file = "[[exclude]]\nwhat = 'in g$'\n\n[[exclude]]\nwhat = '&& with'\nat = 'a && b'\n";
        let mutants = vec![mutant(AND, "a && c", 1), mutant("delete ! in g", "!x", 1)];
        let (kept, report) = excluded(file, mutants);
        assert_eq!(kept, ["replace && with || in f @ a && c #1"]);
        assert_eq!(
            report,
            "mutants/exclude.toml: an entry that matches no mutant of this tree. The code an entry was written for has changed: read its reason against the code as it is now, then correct or remove it (docs/commands.md `just weir-mutants`).\n  entry 2: what = \"&& with\", at = \"a && b\"\n    its `what` is now src/a.rs:1:1: replace && with || in f\n      at = \"a && c\", nth = 1"
        );
    }

    #[test]
    fn a_malformed_entry_is_refused_by_its_place() {
        let error = |file: &str| parse(file).err().unwrap();
        assert_eq!(error("[[exclude]]\nat = 'x'\n"), "entry 1: no `what`");
        assert_eq!(
            error("[[exclude]]\nwhat = 'x'\n[[exclude]]\nwhat = 'x'\nnth = 1\n"),
            "entry 2: `nth` without `at`"
        );
        assert_eq!(
            error("[[exclude]]\nwhat = 'x'\nat = 'y'\nnth = 0\n"),
            "entry 1: `nth` counts from 1"
        );
        assert_eq!(
            error("[[exclude]]\nwhat = 'x'\nfile = 'y'\n"),
            "entry 1: unknown key `file`"
        );
        assert_eq!(error("exclude_re = []\n"), "unknown key `exclude_re`");
    }
}
