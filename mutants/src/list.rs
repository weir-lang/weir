//! The mutants to test: cargo-mutants' own listing of a tree, so its operators and
//! `.cargo/mutants.toml`'s `examine_globs` and `exclude_globs` decide what is mutated, each given
//! a [`Key`] that says what it is wherever its code sits. Exclusions (`exclude.rs`), `--since` and
//! `--iterate` go by the key, never by cargo-mutants' name, which holds a file, a line and a
//! column: a moved function keeps its exclusions and owes no pass (docs/commands.md
//! `just weir-mutants`).

use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::path::Path;
use std::process::Command;

use regex::Regex;
use serde_json::Value;

use crate::exclude;

/// A place in a source file: `line` from 1, `col` from 0 in chars (proc-macro2's convention).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Pos {
    pub line: usize,
    pub col: usize,
}

/// `start..end`, `end` exclusive.
#[derive(Clone, Copy, Debug)]
pub struct Span {
    pub start: Pos,
    pub end: Pos,
}

/// What a mutant is, whatever file, line and column hold it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Key {
    /// cargo-mutants' name less its `file:line:col: `: `replace && with || in Checker<'p>::hold`.
    pub what: String,
    /// The line the mutated text starts on, its runs of white space one space each.
    pub at: String,
    /// Which mutant of this `what` and `at` in its function, from 1 in source order: two `&&` of
    /// one line, or of two equal lines.
    pub nth: u32,
    /// FNV-1a of the mutated text's tokens: a function's body for a mutant that replaces it, an
    /// arm for one that deletes it, so an edit inside either makes a new mutant and a comment
    /// rewritten there (naming a file its code moved to) makes none.
    text: u64,
}

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Key {
            what,
            at,
            nth,
            text,
        } = self;
        write!(f, "{what} @ {at} #{nth} ~{text:016x}")
    }
}

pub struct Mutant {
    /// cargo-mutants' name (`src/check/mod.rs:110:9: replace … with 0`): what every output file
    /// lists and `--re` matches.
    pub name: String,
    pub key: Key,
    /// From the tree's root.
    pub file: String,
    /// The enclosing function as cargo-mutants names it (`Checker<'p>::needed`).
    pub function: Option<String>,
    pub span: Span,
    pub replacement: String,
    pub genre: String,
    /// `key` as `--since` compares it: its function named without the type it is a method of
    /// and its text with the function's first parameter spelled `self`. A function handed to
    /// another owner (`Checker::reach(ctx: &Ctx)` to `Ctx::reach(&self)`) is reached by the
    /// tests that reached it, so it owes the lines rewritten for more than that and no other.
    since: Key,
}

impl Mutant {
    /// Which function's tests kill this mutant: the key `killers.json` remembers them under. No
    /// file in it, so a moved function's killers still run first.
    pub fn fn_key(&self) -> &str {
        self.function.as_deref().unwrap_or(&self.file)
    }

    /// The key `killers.json` remembers the killers of this mutant's line under, tried before its
    /// function's (`src/a.rs:12`; a line that moved only orders tests less well).
    pub fn site_key(&self) -> String {
        format!("{}:{}", self.file, self.span.start.line)
    }
}

/// One item of `cargo mutants --list --json`.
struct Listed {
    name: String,
    file: String,
    function: Option<String>,
    /// The enclosing function's item, attributes included.
    within: Option<Span>,
    span: Span,
    replacement: String,
    genre: String,
}

/// Which mutants a pass takes of the tree's.
pub struct Only<'a> {
    /// Only mutants the tree at this revision did not have or excluded (`--since`).
    pub since: Option<&'a str>,
    /// Only mutants whose name some regex matches (`--re`); all, when empty.
    pub filters: &'a [String],
}

/// The mutants of the tree at `root` that `mutants/exclude.toml` does not exclude, narrowed by
/// `select`, and what the exclusions that match no mutant of the tree say, when some do
/// (`exclude::dead_report`): the code they were written for has changed.
pub fn list_with_dead(
    root: &Path,
    scratch: &Path,
    select: &Only,
) -> Result<(Vec<Mutant>, Option<String>), String> {
    let keep: Vec<Regex> = (select.filters.iter())
        .map(|r| Regex::new(r).map_err(|e| format!("regex {r:?}: {e}")))
        .collect::<Result<_, _>>()?;
    let exclusions = exclude::read(&root.join(exclude::FILE))?;
    let (mut mutants, dead) = exclude::apply(&exclusions, tree(root)?);
    let dead = (!dead.is_empty()).then(|| exclude::dead_report(&dead));
    if let Some(rev) = select.since {
        let base = base(root, scratch, rev)?;
        mutants = owed(mutants, &base);
    }
    mutants.retain(|m| keep.is_empty() || keep.iter().any(|r| r.is_match(&m.name)));
    Ok((mutants, dead))
}

/// `list_with_dead` for a pass, which an exclusion that matches no mutant refuses.
pub fn list(root: &Path, scratch: &Path, select: &Only) -> Result<Vec<Mutant>, String> {
    match list_with_dead(root, scratch, select)? {
        (_, Some(dead)) => Err(dead),
        (mutants, None) => Ok(mutants),
    }
}

/// What the tree's build reads of a revision: enough for `cargo mutants --list` there, which
/// lists the same mutants as in a whole checkout (compared at f1898794c, byte for byte).
const BASE_PATHS: &[&str] = &[
    "Cargo.toml",
    "Cargo.lock",
    "build.rs",
    "rust-toolchain.toml",
    ".cargo",
    "src",
];

/// The mutants of revision `rev` that it tested: its tree's less its own exclusions, those of its
/// `mutants/exclude.toml`, or, of a revision older than that file, the `exclude_re` cargo-mutants
/// applies while listing. Such a revision's `nth` counts only what that left, so a tested mutant
/// after an excluded one of its line reads as owed (six at f1898794c): more tested, never fewer.
fn base(root: &Path, scratch: &Path, rev: &str) -> Result<Vec<Mutant>, String> {
    let dir = scratch.join("base");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let has = |path: &str| {
        Command::new("git")
            .current_dir(root)
            .args(["cat-file", "-e", &format!("{rev}:{path}")])
            .stderr(std::process::Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
    };
    if !has("Cargo.toml") {
        return Err(format!("--since {rev}: no such revision of the tree"));
    }
    let mut paths: Vec<&str> = BASE_PATHS.to_vec();
    if has(exclude::FILE) {
        paths.push(exclude::FILE);
    }
    let tar = dir.join("base.tar");
    let archive = Command::new("git")
        .current_dir(root)
        .args(["archive", "--format=tar", "-o"])
        .arg(&tar)
        .arg(rev)
        .args(&paths)
        .output()
        .map_err(|e| format!("git archive: {e}"))?;
    let unpack = |tar: &Path| {
        Command::new("tar")
            .arg("-xf")
            .arg(tar)
            .arg("-C")
            .arg(&dir)
            .output()
            .map_err(|e| format!("tar: {e}"))
    };
    for out in [archive, unpack(&tar)?] {
        if !out.status.success() {
            return Err(format!(
                "--since {rev}: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ));
        }
    }
    let exclusions = match dir.join(exclude::FILE) {
        file if file.is_file() => exclude::read(&file)?,
        _ => Vec::new(),
    };
    Ok(exclude::apply(&exclusions, tree(&dir)?).0)
}

/// The mutants of `head` that `base` lacks, key by key less the function's owner: of three equal
/// keys in `head` and two in `base`, the last one.
pub fn owed(head: Vec<Mutant>, base: &[Mutant]) -> Vec<Mutant> {
    let mut had: HashMap<&Key, usize> = HashMap::new();
    for m in base {
        *had.entry(&m.since).or_default() += 1;
    }
    (head.into_iter())
        .filter(|m| match had.get_mut(&m.since) {
            Some(n) if *n > 0 => {
                *n -= 1;
                false
            }
            _ => true,
        })
        .collect()
}

/// Every mutant `cargo mutants --list --json` lists in the tree at `dir`, keyed.
fn tree(dir: &Path) -> Result<Vec<Mutant>, String> {
    let out = Command::new("cargo")
        .current_dir(dir)
        .args(["mutants", "--list", "--json"])
        .output()
        .map_err(|e| format!("running cargo mutants --list: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "cargo mutants --list failed in {} ({}):\n{}",
            dir.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let v: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("cargo mutants --list --json: {e}"))?;
    let items = v
        .as_array()
        .ok_or("cargo mutants --list --json: not an array")?;
    let listed = items.iter().map(listed).collect::<Result<Vec<_>, _>>()?;
    let mut sources: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for l in &listed {
        if !sources.contains_key(&l.file) {
            let path = dir.join(&l.file);
            let text =
                std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            sources.insert(l.file.clone(), text.lines().map(str::to_string).collect());
        }
    }
    keyed(listed, &sources)
}

/// `listed` with their keys, read from the lines of each file in `sources`.
fn keyed(
    listed: Vec<Listed>,
    sources: &BTreeMap<String, Vec<String>>,
) -> Result<Vec<Mutant>, String> {
    let mut mutants = Vec::with_capacity(listed.len());
    let mut firsts: BTreeMap<(&str, Pos), Option<String>> = BTreeMap::new();
    for l in listed {
        let outside = || format!("{}: its span is outside the file", l.name);
        let lines = sources.get(&l.file).ok_or_else(outside)?;
        let what = (l.name.strip_prefix(l.file.as_str()))
            .and_then(|rest| rest.split_once(": "))
            .ok_or_else(|| format!("{}: not `file:line:col: what`", l.name))?
            .1
            .to_string();
        let at = spaced(
            lines
                .get(l.span.start.line.wrapping_sub(1))
                .ok_or_else(outside)?,
        );
        let text = spanned(lines, l.span).ok_or_else(outside)?;
        let first = l.within.and_then(|f| {
            let file = sources.get_key_value(&l.file)?.0.as_str();
            (firsts.entry((file, f.start)))
                .or_insert_with(|| first_param(&spanned(lines, f)?))
                .clone()
        });
        let unowned = match l.function.as_deref().and_then(|f| f.rsplit_once("::")) {
            Some((owner, name)) => what.replace(&format!("{owner}::{name}"), name),
            None => what.clone(),
        };
        let since = Key {
            // A guard's mutant quotes the guard.
            what: as_self(&unowned, first.as_deref()),
            at: as_self(&at, first.as_deref()),
            nth: 0,
            text: fnv1a(&tokens(&as_self(&text, first.as_deref()))),
        };
        let key = Key {
            what,
            at,
            nth: 0,
            text: fnv1a(&tokens(&text)),
        };
        mutants.push(Mutant {
            name: l.name,
            key,
            file: l.file,
            function: l.function,
            span: l.span,
            replacement: l.replacement,
            genre: l.genre,
            since,
        });
    }
    let mut order: Vec<usize> = (0..mutants.len()).collect();
    order.sort_by_key(|&m| (mutants[m].span.start, m));
    let mut seen: HashMap<(String, Option<String>, String, String), u32> = HashMap::new();
    for m in order {
        let mu = &mut mutants[m];
        let group = (
            mu.file.clone(),
            mu.function.clone(),
            mu.key.what.clone(),
            mu.key.at.clone(),
        );
        let nth = seen.entry(group).or_default();
        *nth += 1;
        mu.key.nth = *nth;
        mu.since.nth = *nth;
    }
    Ok(mutants)
}

/// The name of the first parameter of the function item `function`, unless it is `self`.
fn first_param(function: &str) -> Option<String> {
    let f: syn::ImplItemFn = syn::parse_str(function).ok()?;
    match f.sig.inputs.first()? {
        syn::FnArg::Typed(p) => match &*p.pat {
            syn::Pat::Ident(p) => Some(p.ident.to_string()),
            _ => None,
        },
        syn::FnArg::Receiver(_) => None,
    }
}

/// `text` with each word `param` spelled `self`. A function with a first parameter has no
/// `self` of its own, so two texts that differ come out different.
fn as_self(text: &str, param: Option<&str>) -> String {
    let Some(param) = param else {
        return text.to_string();
    };
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let len = match rest.find(|c| !word(c)) {
            Some(0) => c.len_utf8(),
            Some(end) => end,
            None => rest.len(),
        };
        let (head, tail) = rest.split_at(len);
        out.push_str(if head == param { "self" } else { head });
        rest = tail;
    }
    out
}

/// `text` with each run of white space one space, and none at its ends.
fn spaced(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `text` as its tokens print, comments and layout gone; as `spaced` when it does not lex (a
/// span cut inside a delimiter pair).
fn tokens(text: &str) -> String {
    match text.parse::<proc_macro2::TokenStream>() {
        Ok(tokens) => tokens.to_string(),
        Err(_) => spaced(text),
    }
}

/// The text of `span` in `lines`.
fn spanned(lines: &[String], span: Span) -> Option<String> {
    let cut = |line: &str, from: usize, to: Option<usize>| -> String {
        let chars = line.chars().skip(from);
        match to {
            Some(to) => chars.take(to.saturating_sub(from)).collect(),
            None => chars.collect(),
        }
    };
    let (first, last) = (
        span.start.line.checked_sub(1)?,
        span.end.line.checked_sub(1)?,
    );
    if first == last {
        return Some(cut(lines.get(first)?, span.start.col, Some(span.end.col)));
    }
    let mut text = cut(lines.get(first)?, span.start.col, None);
    for line in lines.get(first + 1..last)? {
        text.push('\n');
        text.push_str(line);
    }
    text.push('\n');
    text.push_str(&cut(lines.get(last)?, 0, Some(span.end.col)));
    Some(text)
}

/// Not `DefaultHasher`: `judged.keys` outlives the build that wrote it.
fn fnv1a(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

fn listed(v: &Value) -> Result<Listed, String> {
    let s = |k: &str| {
        v[k].as_str()
            .map(str::to_string)
            .ok_or_else(|| format!("cargo mutants --list --json: a mutant without `{k}`: {v}"))
    };
    Ok(Listed {
        name: s("name")?,
        file: s("file")?,
        function: v["function"]["function_name"].as_str().map(str::to_string),
        within: span(&v["function"]["span"]),
        span: span(&v["span"]).ok_or_else(|| format!("a mutant without a span: {v}"))?,
        replacement: s("replacement")?,
        genre: s("genre")?,
    })
}

/// cargo-mutants prints proc-macro2's columns plus one.
fn span(v: &Value) -> Option<Span> {
    let pos = |p: &Value| {
        Some(Pos {
            line: usize::try_from(p["line"].as_u64()?).ok()?,
            col: usize::try_from(p["column"].as_u64()?.checked_sub(1)?).ok()?,
        })
    };
    Some(Span {
        start: pos(&v["start"])?,
        end: pos(&v["end"])?,
    })
}

#[cfg(test)]
pub mod tests {
    use super::*;

    /// A mutant named `what` whose text is `cols` of line `line` of `file`.
    fn at(file: &str, function: &str, what: &str, line: usize, cols: (usize, usize)) -> Listed {
        Listed {
            name: format!("{file}:{line}:{}: {what}", cols.0 + 1),
            file: file.into(),
            function: Some(function.into()),
            within: None,
            span: Span {
                start: Pos { line, col: cols.0 },
                end: Pos { line, col: cols.1 },
            },
            replacement: String::new(),
            genre: "BinaryOperator".into(),
        }
    }

    fn keys(file: &str, text: &str, listed: Vec<Listed>) -> Vec<Key> {
        let lines = text.lines().map(str::to_string).collect();
        let sources = BTreeMap::from([(file.to_string(), lines)]);
        let mutants = keyed(listed, &sources).unwrap();
        mutants.into_iter().map(|m| m.key).collect()
    }

    /// A mutant of `tests`' own, for the modules that judge by key.
    pub fn mutant(what: &str, at: &str, nth: u32) -> Mutant {
        let key = Key {
            what: what.into(),
            at: at.into(),
            nth,
            text: 0,
        };
        Mutant {
            name: format!("src/a.rs:1:1: {what}"),
            since: key.clone(),
            key,
            file: "src/a.rs".into(),
            function: None,
            span: Span {
                start: Pos { line: 1, col: 0 },
                end: Pos { line: 1, col: 1 },
            },
            replacement: String::new(),
            genre: "BinaryOperator".into(),
        }
    }

    const AND: &str = "replace && with || in f";

    #[test]
    fn a_moved_and_reindented_function_keeps_its_keys() {
        let here = keys(
            "src/a.rs",
            "fn f() {\n    if a && b {\n    }\n}\n",
            vec![at("src/a.rs", "f", AND, 2, (9, 11))],
        );
        let there = keys(
            "src/b/c.rs",
            "// moved\n\nimpl T {\n    fn f() {\n        if a  &&  b {\n        }\n    }\n}\n",
            vec![at("src/b/c.rs", "f", AND, 5, (14, 16))],
        );
        assert_eq!(here, there);
        assert_eq!(here[0].at, "if a && b {");
    }

    #[test]
    fn an_edited_line_is_another_mutant() {
        let before = keys("a.rs", "if a && b {", vec![at("a.rs", "f", AND, 1, (5, 7))]);
        let after = keys("a.rs", "if a && c {", vec![at("a.rs", "f", AND, 1, (5, 7))]);
        assert_ne!(before, after);
    }

    #[test]
    fn two_of_one_line_and_of_two_equal_lines_are_told_apart_in_source_order() {
        let got = keys(
            "a.rs",
            "a && b && c\nx\na && b && c\n",
            vec![
                at("a.rs", "f", AND, 3, (2, 4)),
                at("a.rs", "f", AND, 1, (7, 9)),
                at("a.rs", "f", AND, 1, (2, 4)),
                at("a.rs", "g", AND, 3, (7, 9)),
            ],
        );
        let nths: Vec<u32> = got.iter().map(|k| k.nth).collect();
        assert_eq!(nths, [3, 2, 1, 1]);
    }

    #[test]
    fn an_edit_inside_a_span_of_several_lines_is_another_mutant() {
        let body = |text: &str| {
            let mut whole = at("a.rs", "f", "replace f -> u8 with 0", 1, (7, 0));
            let last = text.lines().count();
            whole.span.end = Pos { line: last, col: 1 };
            keys("a.rs", text, vec![whole]).remove(0)
        };
        let (one, same, said, other) = (
            body("fn f() {\n    1\n}"),
            body("fn f() {\n        1\n}"),
            body("fn f() {\n    // now in g.rs\n    1 /* one */\n}"),
            body("fn f() {\n    2\n}"),
        );
        assert_eq!(one, same);
        assert_eq!((&one.what, &one.at), (&other.what, &other.at));
        assert_ne!(one, other);
        assert_eq!(one, said);
    }

    #[test]
    fn what_a_revision_had_is_not_owed_and_a_second_copy_is() {
        let base = [mutant(AND, "a && b", 1), mutant(AND, "c && d", 1)];
        let head = vec![
            mutant(AND, "a && b", 1),
            mutant(AND, "a && b", 1),
            mutant(AND, "e && f", 1),
        ];
        let owed = owed(head, &base);
        let ats: Vec<&str> = owed.iter().map(|m| m.key.at.as_str()).collect();
        assert_eq!(ats, ["a && b", "e && f"]);
    }

    #[test]
    fn a_function_handed_to_another_type_owes_only_its_rewritten_lines() {
        // `reach` only changes owner and receiver; `far` reads another field too.
        let tree = |file: &str, owner: &str, text: &str| {
            let lines: Vec<String> = text.lines().map(str::to_string).collect();
            let listed = [("reach", 4, 3), ("far", 7, 6)].map(|(name, line, from)| {
                let col = lines[line - 1].find("&&").unwrap();
                let function = format!("{owner}::{name}");
                let what = format!("replace && with || in {function}");
                let mut l = at(file, &function, &what, line, (col, col + 2));
                l.within = Some(Span {
                    start: Pos { line: from, col: 4 },
                    end: Pos {
                        line: line + 1,
                        col: 5,
                    },
                });
                l
            });
            keyed(listed.into(), &BTreeMap::from([(file.to_string(), lines)])).unwrap()
        };
        let base = tree(
            "src/a.rs",
            "Checker<'p>",
            "impl<'p> Checker<'p> {\n    /// Doc.\n    fn reach(ctx: &Ctx, n: usize) -> bool {\n        ctx.x && n > 0\n    }\n    fn far(ctx: &Ctx, n: usize) -> bool {\n        ctx.x && n > 1\n    }\n}\n",
        );
        let head = tree(
            "src/b.rs",
            "Ctx",
            "impl Ctx {\n    /// Doc.\n    fn reach(&self, n: usize) -> bool {\n        self.x && n > 0\n    }\n    fn far(&self, n: usize) -> bool {\n        self.y && n > 1\n    }\n}\n",
        );
        // Exclusions still name the owner: the entry for a re-owned function is reported dead.
        assert_ne!(base[0].key, head[0].key);
        let owed = owed(head, &base);
        let ats: Vec<&str> = owed.iter().map(|m| m.key.at.as_str()).collect();
        assert_eq!(ats, ["self.y && n > 1"]);
    }

    #[test]
    fn only_whole_words_of_the_first_parameter_are_respelled() {
        let first = |f: &str| first_param(f);
        assert_eq!(
            first("fn f(mut ctx: &Ctx, n: u8) {}").as_deref(),
            Some("ctx")
        );
        assert_eq!(
            first("/// Doc.\n#[inline]\nfn f(&self, ctx: &Ctx) {}"),
            None
        );
        let respelled = as_self("ctx.x(subctx, ctx_1, é ctx)", Some("ctx"));
        assert_eq!(respelled, "self.x(subctx, ctx_1, é self)");
        assert_eq!(as_self("ctx.x", None), "ctx.x");
    }
}
