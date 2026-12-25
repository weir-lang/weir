//! `weir doc <name>` and `weir doc --search <word>..`: one item of the std the binary embeds, or
//! one section of the guides it embeds beside it, short enough to read whole. It parses std's
//! modules and elaborates nothing, so an entry shows its declaration and doc comment and no
//! committed `.iface` line; `weir doc --std` has those.

use std::cmp::Reverse;
use std::fmt::Write as _;

use super::search::{head, plain};
use super::{Builder, Entry, Facts, Kind, Module, summary};
use crate::syntax::FileId;

/// The guides, by the name a section's address starts with (`reference:3.8`).
const GUIDES: &[(&str, &str)] = &[
    ("reference", include_str!("../../docs/reference.md")),
    ("idioms", include_str!("../../docs/idioms.md")),
];

/// What `weir doc` looks up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Query {
    /// A path of std or its last segments (`std::map`, `HashMap::insert`), a guide
    /// (`reference`) or its section (`reference:3.8`).
    Name(String),
    /// Words an item or a section is about.
    Words(Vec<String>),
}

impl Query {
    /// Whether an operand of `weir doc` is written as a name, which a path to a package is not.
    pub fn is_name(operand: &str) -> bool {
        let (guide, section) = operand.split_once(':').unwrap_or((operand, ""));
        super::is_path(operand)
            || (GUIDES.iter().any(|(g, _)| *g == guide) && !section.starts_with(':'))
    }
}

/// What to print for `q`, or why there is nothing.
pub fn answer(q: &Query) -> Result<String, String> {
    match q {
        Query::Name(name) => {
            let (guide, id) = match name.split_once(':') {
                Some((g, id)) if !id.starts_with(':') => (g, Some(id)),
                _ => (name.as_str(), None),
            };
            match GUIDES.iter().find(|(g, _)| *g == guide) {
                Some((g, text)) => section(g, text, id),
                None => named(&modules(), name),
            }
        }
        Query::Words(words) => search(&modules(), words),
    }
}

/// Every module of std, parsed.
fn modules() -> Vec<Module> {
    (crate::stdlib::FILES.iter())
        .filter_map(|(file, text)| Some((file.strip_suffix(".weir")?, *text)))
        .map(|(name, text)| {
            let (root, _) = crate::surface::read::parse::parse(FileId::ENTRY, text);
            let builder = Builder {
                src: text,
                facts: &|_| Facts::None,
            };
            Module {
                path: format!("std::{name}"),
                source: format!("std/{name}.weir"),
                iface: None,
                doc: root.module_doc(text),
                imports: Vec::new(),
                entries: builder.entries(&root),
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------------------------
// std's items.

/// One entry that has a path of its own.
struct Row<'a> {
    path: String,
    module: &'a Module,
    entry: &'a Entry,
    /// The `impl` block a method or constant stands in.
    block: Option<&'a Entry>,
    /// Whether it is an item of its module, not a member of one.
    item: bool,
}

/// Every entry of `modules` with a path: the items, their ops, variants, `pub` fields and
/// methods. A handler's clauses are its effect's ops.
fn rows(modules: &[Module]) -> Vec<Row<'_>> {
    let mut out = Vec::new();
    for m in modules {
        for e in &m.entries {
            if e.kind != Kind::Block {
                let path = format!("{}::{}", m.path, e.name);
                members(&mut out, m, e, &path);
                out.push(Row {
                    path,
                    module: m,
                    entry: e,
                    block: None,
                    item: true,
                });
            } else {
                methods(&mut out, m, e);
            }
        }
    }
    out.sort_by(|a, b| a.path.cmp(&b.path));
    out
}

fn members<'a>(out: &mut Vec<Row<'a>>, m: &'a Module, of: &'a Entry, path: &str) {
    for e in &of.members {
        match e.kind {
            Kind::Block => methods(out, m, e),
            Kind::Clause => {}
            _ => out.push(Row {
                path: format!("{path}::{}", e.name),
                module: m,
                entry: e,
                block: None,
                item: false,
            }),
        }
    }
}

fn methods<'a>(out: &mut Vec<Row<'a>>, m: &'a Module, block: &'a Entry) {
    out.extend(block.members.iter().map(|e| Row {
        path: format!("{}::{}::{}", m.path, owner(e), e.name),
        module: m,
        entry: e,
        block: Some(block),
        item: false,
    }));
}

/// The type the anchor of a method, or of an `impl`'s constant, names.
fn owner(member: &Entry) -> &str {
    member.anchor.split('.').nth(1).unwrap_or_default()
}

/// Whether `name` is `path` or its last segments.
fn ends(path: &str, name: &str) -> bool {
    (path.strip_suffix(name)).is_some_and(|rest| rest.is_empty() || rest.ends_with("::"))
}

/// How many paths an ambiguous name prints.
const LISTED: usize = 40;

/// What std has under `name`: the one module or entry it can mean, else a line for each.
fn named(modules: &[Module], name: &str) -> Result<String, String> {
    if name == crate::stdlib::NAME {
        let line = |m: &Module| format!("{}  {}\n", m.path, short(&sentence(m.doc.as_deref())));
        return Ok(modules.iter().map(line).collect());
    }
    if let Some(m) = modules.iter().find(|m| m.path == name) {
        return Ok(module(m));
    }
    let rows = rows(modules);
    let mut found: Vec<&Row<'_>> = rows.iter().filter(|r| r.path == name).collect();
    if found.is_empty() {
        found = rows.iter().filter(|r| ends(&r.path, name)).collect();
    }
    // A type's name is also some enum's variant (`String`): the item is what is asked for.
    let mut also = Vec::new();
    if found.iter().filter(|r| r.item).count() == 1 && found.len() > 1 {
        (found, also) = found.into_iter().partition(|r| r.item);
    }
    let module_named = modules.iter().find(|m| ends(&m.path, name));
    match (found.as_slice(), module_named) {
        ([], Some(m)) => Ok(module(m)),
        ([], None) => Err(unknown(&rows, modules, name)),
        ([one], None) => {
            let mut s = entry(&rows, one);
            if !also.is_empty() {
                let paths: Vec<&str> = also.iter().map(|r| r.path.as_str()).collect();
                let _ = writeln!(s, "\nAlso: {}", listed(&paths, ", "));
            }
            Ok(s)
        }
        (_, m) => {
            let lines: Vec<String> = (m.iter())
                .map(|m| format!("{}  (module)", m.path))
                .chain(found.iter().chain(&also).map(|r| line(r)))
                .collect();
            let lines: Vec<&str> = lines.iter().map(String::as_str).collect();
            Ok(format!("{}\n", listed(&lines, "\n")))
        }
    }
}

/// `all` joined with `sep`, cut at `LISTED` and saying so.
fn listed(all: &[&str], sep: &str) -> String {
    let mut s = all[..all.len().min(LISTED)].join(sep);
    if LISTED < all.len() {
        let _ = write!(s, "{sep}… {} more", all.len() - LISTED);
    }
    s
}

/// An entry on one line: its path, and a callable's signature.
fn line(r: &Row<'_>) -> String {
    match r.entry.sig {
        Some(_) => format!("{}  {}", r.path, signature(r.entry)),
        None => format!("{}  ({})", r.path, r.entry.kind.word()),
    }
}

/// A declaration on one line, without its `pub`.
fn signature(e: &Entry) -> String {
    let s = head(&e.decl);
    let s = s.strip_prefix("pub ").unwrap_or(&s);
    s.trim_end_matches([',', ';']).to_string()
}

/// The first sentence of a doc comment, on one line and without link brackets.
fn sentence(doc: Option<&str>) -> String {
    let s = plain(&summary(doc));
    match s.find(". ") {
        Some(end) => s[..=end].to_string(),
        None => s,
    }
}

/// A module: its doc comment, then a line an item, a callable by its signature and a type or an
/// effect with the names of its methods or ops.
fn module(m: &Module) -> String {
    let mut s = format!("{}\n", m.path);
    prose(&mut s, m.doc.as_deref());
    s.push('\n');
    for e in m.entries.iter().filter(|e| e.kind != Kind::Block) {
        let shown = match e.sig {
            Some(_) => signature(e),
            None => format!("{} {}", e.kind.word(), e.name),
        };
        let _ = write!(s, "- `{shown}`: {}", sentence(e.doc.as_deref()));
        let blocks = e.members.iter().filter(|x| x.kind == Kind::Block);
        let own: Vec<&str> = (blocks.flat_map(|b| &b.members))
            .chain(e.members.iter().filter(|x| x.kind == Kind::Op))
            .map(|x| x.name.as_str())
            .collect();
        if !own.is_empty() {
            let _ = write!(s, " Has {}.", own.join(", "));
        }
        s.push('\n');
    }
    let mut elsewhere: Vec<&str> = Vec::new();
    for e in m.entries.iter().filter(|e| e.kind == Kind::Block) {
        elsewhere.extend(e.members.iter().map(|x| x.name.as_str()));
    }
    if !elsewhere.is_empty() {
        let _ = writeln!(s, "- methods and constants: {}", elsewhere.join(", "));
    }
    s
}

/// An entry: its path, declaration and doc comment, what documents its members, and for a type
/// each method's signature and each impl's header.
fn entry(rows: &[Row<'_>], r: &Row<'_>) -> String {
    let e = r.entry;
    let mut s = format!("{}\n\n```weir\n", r.path);
    if let Some(b) = r.block {
        let _ = writeln!(s, "{}", b.name);
    }
    let _ = writeln!(s, "{}\n```", e.decl);
    if e.facts == Facts::Builtin {
        s.push_str("\nBuilt into the compiler.\n");
    }
    prose(&mut s, e.doc.as_deref());
    let documented: Vec<&Entry> = (e.members.iter())
        .filter(|x| !matches!(x.kind, Kind::Block | Kind::Clause) && x.doc.is_some())
        .collect();
    if !documented.is_empty() {
        s.push('\n');
        for x in documented {
            let _ = writeln!(s, "- `{}`: {}", x.name, sentence(x.doc.as_deref()));
        }
    }
    if !matches!(e.kind, Kind::Struct | Kind::Enum | Kind::Type) {
        return s;
    }
    // A built-in type's methods stand in modules of their own (`std::option` for `Option`), a
    // module that declares a type of the name has that type's.
    let declares = |m: &Module| {
        (rows.iter()).any(|o| o.item && o.module.path == m.path && o.entry.name == e.name)
    };
    let own: Vec<&Row<'_>> = (rows.iter())
        .filter(|x| x.block.is_some() && owner(x.entry) == e.name)
        .filter(|x| x.module.path == r.module.path || !declares(x.module))
        .collect();
    let (consts, methods): (Vec<&Row<'_>>, Vec<&Row<'_>>) =
        own.into_iter().partition(|x| x.entry.kind == Kind::Const);
    for (heading, of) in [("Constants", consts), ("Methods", methods)] {
        if of.is_empty() {
            continue;
        }
        let _ = writeln!(s, "\n{heading}:\n");
        for x in of {
            let _ = writeln!(s, "- `{}`", signature(x.entry));
        }
    }
    let impls: Vec<&Entry> = (e.members.iter())
        .filter(|x| x.kind == Kind::Block && x.members.is_empty())
        .collect();
    if !impls.is_empty() {
        s.push_str("\nImplements:\n\n");
        for x in impls {
            let _ = writeln!(s, "- `{}`", x.name);
        }
    }
    s
}

/// `doc` after an empty line, its links as text and its code blocks as they are.
fn prose(s: &mut String, doc: Option<&str>) {
    let Some(doc) = doc else {
        return;
    };
    s.push('\n');
    for (i, part) in doc.split("```").enumerate() {
        if i % 2 == 0 {
            s.push_str(&plain(part));
        } else {
            let _ = write!(s, "```{part}```");
        }
    }
    s.truncate(s.trim_end().len());
    s.push('\n');
}

/// Why `name` shows nothing: the names nearest to it, else the search.
fn unknown(rows: &[Row<'_>], modules: &[Module], name: &str) -> String {
    if let Some((of @ ("Buf" | "String"), method)) = name.split_once("::") {
        let of_a_view = ["slice", "bytes"].map(|m| format!("std::{m}::{method}"));
        if let Some(r) = (rows.iter()).find(|r| r.item && of_a_view.contains(&r.path)) {
            return format!(
                "std has no `{name}` of its own: a method of a view, which a `{of}` is taken as, it is `{}`",
                r.path
            );
        }
    }
    let segments = name.split("::").count();
    let want = name.to_lowercase();
    let mut near: Vec<(usize, &str)> = (rows.iter().map(|r| r.path.as_str()))
        .chain(modules.iter().map(|m| m.path.as_str()))
        .filter_map(|path| {
            let from = (path.rmatch_indices("::").nth(segments - 1)).map_or(0, |(i, _)| i + 2);
            let d = distance(&path[from..].to_lowercase(), &want);
            (d <= want.len() / 3).then_some((d, path))
        })
        .collect();
    near.sort_unstable();
    near.dedup();
    let nearest = near.first().map_or(0, |(d, _)| *d);
    near.retain(|(d, _)| *d == nearest);
    near.truncate(5);
    match near.as_slice() {
        [] => {
            let last = name.rsplit("::").next().unwrap_or(name);
            format!("std has no `{name}`: `weir doc --search {last}` looks for what is about it")
        }
        near => {
            let paths: Vec<String> = near.iter().map(|(_, p)| format!("`{p}`")).collect();
            format!("std has no `{name}`; the nearest: {}", paths.join(", "))
        }
    }
}

/// The edits (a byte put in, taken out or changed) between `a` and `b`.
fn distance(a: &str, b: &str) -> usize {
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.bytes().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, y) in b.bytes().enumerate() {
            let changed = diagonal + usize::from(x != y);
            diagonal = row[j + 1];
            row[j + 1] = changed.min(diagonal + 1).min(row[j] + 1);
        }
    }
    row[b.len()]
}

// ---------------------------------------------------------------------------------------------
// The guides.

/// A heading of a guide and the text under it, up to the next heading of any level.
struct Section<'a> {
    /// Its number (`3.8`), `0` for what stands before the first.
    id: &'a str,
    title: &'a str,
    text: &'a str,
}

/// The `##` and `###` sections of `guide`, in order.
fn sections(guide: &str) -> Vec<Section<'_>> {
    let mut out = vec![Section {
        id: "0",
        title: "",
        text: "",
    }];
    let (mut start, mut at, mut fenced) = (0, 0, false);
    for line in guide.split_inclusive('\n') {
        if line.starts_with("```") {
            fenced = !fenced;
        }
        let heading = (line.strip_prefix("## "))
            .or_else(|| line.strip_prefix("### "))
            .filter(|_| !fenced);
        if let Some(heading) = heading {
            out.last_mut().expect("the first section").text = &guide[start..at];
            start = at;
            let (id, title) = heading.trim_end().split_once(' ').unwrap_or((heading, ""));
            out.push(Section {
                id: id.trim_end_matches('.'),
                title,
                text: "",
            });
        } else if let Some(title) = line.strip_prefix("# ").filter(|_| !fenced) {
            out.last_mut().expect("the first section").title = title.trim_end();
        }
        at += line.len();
    }
    out.last_mut().expect("the first section").text = &guide[start..];
    out
}

/// Section `id` of a guide and a line for each section below it, or, without one, a line for
/// each section of the guide.
fn section(guide: &str, text: &str, id: Option<&str>) -> Result<String, String> {
    let all = sections(text);
    let line = |s: &Section<'_>| format!("{guide}:{}  {}\n", s.id, s.title);
    let Some(id) = id else {
        return Ok(all.iter().map(line).collect());
    };
    let Some(s) = all.iter().find(|s| s.id == id) else {
        return Err(format!(
            "`{guide}` has no section `{id}`: `weir doc {guide}` lists them"
        ));
    };
    let below: String = (all.iter())
        .filter(|b| (b.id.strip_prefix(id)).is_some_and(|r| r.starts_with('.')))
        .map(line)
        .collect();
    let gap = if below.is_empty() { "" } else { "\n\n" };
    Ok(format!("{}{gap}{below}\n", s.text.trim_end()))
}

// ---------------------------------------------------------------------------------------------
// The search.

/// How many of std's entries and of the guides' sections a search prints.
const HITS: usize = 20;
const SECTIONS: usize = 8;

/// What a word in an entry's first paragraph is worth.
const FIRST: usize = 3;

/// The entries of std and the sections of the guides that `words` are about, the best first.
fn search(modules: &[Module], words: &[String]) -> Result<String, String> {
    let words: Vec<String> = words.iter().map(|w| w.to_lowercase()).collect();
    // How many of the words a text answers, then how well: the name before the path, the path
    // before the first paragraph, that before the rest; then how early the first paragraph says
    // those it is what answers, since what a thing does comes first.
    let rank = |fields: &[(&str, usize)]| -> Rank {
        let best = |w: &String| {
            (fields.iter())
                .filter(|(text, _)| text.contains(w.as_str()))
                .map(|(text, weight)| weight * if *text == w { 2 } else { 1 })
                .max()
                .unwrap_or(0)
        };
        let scores: Vec<usize> = words.iter().map(best).collect();
        let early = |(w, score): (&String, &usize)| {
            (fields.iter())
                .filter(|(_, weight)| *weight == FIRST && weight == score)
                .find_map(|(text, _)| text.find(w.as_str()))
                .unwrap_or(0)
        };
        (
            scores.iter().filter(|s| **s > 0).count(),
            scores.iter().sum(),
            Reverse(words.iter().zip(&scores).map(early).sum()),
        )
    };
    let entry = |path: &str, name: &str, doc: Option<&str>, decl: &str| {
        let first = summary(doc).to_lowercase();
        let rest = format!("{}\n{decl}", doc.unwrap_or_default()).to_lowercase();
        rank(&[
            (&name.to_lowercase(), 8),
            (&path.to_lowercase(), 5),
            (&first, FIRST),
            (&rest, 1),
        ])
    };
    let rows = rows(modules);
    let items = (rows.iter())
        .map(|r| {
            let e = r.entry;
            let line = format!("{}  {}", r.path, short(&sentence(e.doc.as_deref())));
            (entry(&r.path, &e.name, e.doc.as_deref(), &e.decl), line)
        })
        .chain(modules.iter().map(|m| {
            let name = m.path.trim_start_matches("std::");
            let line = format!("{}  {}", m.path, short(&sentence(m.doc.as_deref())));
            (entry(&m.path, name, m.doc.as_deref(), ""), line)
        }));
    let guides = GUIDES.iter().flat_map(|(guide, text)| {
        sections(text).into_iter().map(move |s| {
            let score = rank(&[(&s.title.to_lowercase(), 5), (&s.text.to_lowercase(), 1)]);
            (score, format!("{guide}:{}  {}", s.id, s.title))
        })
    });
    let hits = best(items.collect(), HITS);
    let sections = best(guides.collect(), SECTIONS);
    if hits.is_empty() && sections.is_empty() {
        return Err(format!(
            "nothing in std or the guides is about `{}`",
            words.join(" ")
        ));
    }
    let mut s = String::new();
    for line in hits.iter().chain(&sections) {
        s.push_str(line);
        s.push('\n');
    }
    s.push_str("\n`weir doc <name>` shows one.\n");
    Ok(s)
}

/// How well an entry answers a search, the greatest best (`search`).
type Rank = (usize, usize, Reverse<usize>);

/// The first `most` lines by their rank, of those that answer as many words as the best does.
fn best(mut hits: Vec<(Rank, String)>, most: usize) -> Vec<String> {
    let answered = hits.iter().map(|((n, ..), _)| *n).max().unwrap_or(0);
    hits.retain(|((n, ..), _)| 0 < answered && *n == answered);
    hits.sort_by(|(a, x), (b, y)| b.cmp(a).then_with(|| x.cmp(y)));
    hits.truncate(most);
    hits.into_iter().map(|(_, line)| line).collect()
}

/// `s` cut to a line a list can hold.
fn short(s: &str) -> String {
    const LINE: usize = 110;
    match s.char_indices().nth(LINE) {
        Some((end, _)) => format!("{}…", s[..end].trim_end()),
        None => s.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::super::each_member;
    use super::*;

    #[test]
    fn distances_are_the_fewest_edits() {
        assert_eq!(distance("insert", "insert"), 0);
        assert_eq!(distance("insert", "insrt"), 1);
        assert_eq!(distance("kitten", "sitting"), 3);
        assert_eq!(distance("", "abc"), 3);
    }

    /// A search finds what does the thing asked for by the word one has for it, which need not
    /// be in its name.
    #[test]
    fn a_search_answers_the_word_one_has() {
        for (word, path) in [
            ("last", "std::iter::DoubleEndedIterator::rfind"),
            ("larger", "std::cmp::max"),
            ("smaller", "std::cmp::min"),
            ("map", "std::iter::Iterator::map"),
            ("fill", "std::buf::Buf::resize"),
            ("keep", "std::buf::Buf::retain"),
            ("unique", "std::buf::Buf::dedup"),
            ("unique", "std::set::HashSet"),
        ] {
            let found = search(&modules(), &[word.to_string()]).expect("hits");
            let listed = found.lines().any(|l| l.split("  ").next() == Some(path));
            assert!(listed, "`{word}` does not list `{path}`:\n{found}");
        }
    }

    /// Each guide is numbered throughout, so every section has an address, and a heading inside a
    /// code block is none.
    #[test]
    fn every_section_has_an_address_of_its_own() {
        for (guide, text) in GUIDES {
            let all = sections(text);
            let mut ids: Vec<&str> = all.iter().map(|s| s.id).collect();
            for id in &ids {
                assert!(
                    id.split('.').all(|n| n.parse::<u32>().is_ok()),
                    "{guide}: `{id}` is no number"
                );
            }
            let n = ids.len();
            ids.sort_unstable();
            ids.dedup();
            assert_eq!(ids.len(), n, "{guide}: a number is used twice");
            assert_eq!(all.iter().map(|s| s.text.len()).sum::<usize>(), text.len());
        }
        let doc = "# T\nx\n## 1. A\n```\n## 2. no\n```\n### 1.1 B\ny\n";
        let ids: Vec<&str> = sections(doc).iter().map(|s| s.id).collect();
        assert_eq!(ids, ["0", "1", "1.1"]);
    }

    /// Std parses as `weir doc` reads it: every module has a doc comment and an entry a member.
    #[test]
    fn every_entry_is_found_by_its_path() {
        let modules = modules();
        let rows = rows(&modules);
        for m in &modules {
            for e in &m.entries {
                each_member(e, &mut |x| {
                    let shown = !matches!(x.kind, Kind::Block | Kind::Clause);
                    // A named variant's documented fields are shown with the variant.
                    let nested = x.kind == Kind::Field && x.anchor.split('.').count() > 3;
                    assert!(
                        !shown || nested || rows.iter().any(|r| std::ptr::eq(r.entry, x)),
                        "{}: {}",
                        m.path,
                        x.anchor
                    );
                });
            }
        }
        for r in &rows {
            assert!(named(&modules, &r.path).is_ok(), "{}", r.path);
        }
    }
}
