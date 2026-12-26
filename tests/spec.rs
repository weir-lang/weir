//! docs/corpus.md ↔ tests/corpus: the case files are the catalogue's single source (decision 158).
//!
//! Line 1 of a case file is `// corpus.md §5.<X>[.<n>] <ID> <✅|❌> <summary>`: the ID is the file
//! stem, the mark matches the directory, and a ❌ summary's rule set equals the file's `//~ ERROR`
//! rules (`{PARSE}` for `//~ PARSE`). That set is the summary's leading `R-X, W-Y, …` list, unless the
//! summary says `Core W reports <rules>` (a documented divergence), which then names it; a parse
//! rejection writes `PARSE (<W-rule>)`. corpus.md lists each header as `**<ID>** <✅|❌> <summary>`
//! under its heading (`### <X>. …` or `#### <X>.<n> …`), sorted by ID without its `A-`/`R-`
//! prefix; everything else in corpus.md (headings, intros, the §5.I future cases tagged
//! `[<milestone>]`) is hand-written. `WEIR_BLESS=1` rewrites corpus.md to what the headers generate.
//!
//! docs/rule-examples.md ↔ tests/surface/reject: what `weir explain` shows after a rule's
//! statement is generated too. Each rule's example is the smallest case whose `//~ ERROR`s name
//! that rule alone (fewest code lines, then fewest bytes, then name), without its harness lines
//! (the header, `//~`, `//|`), and what `weir check` prints for that program saved as
//! `example.weir`. `WEIR_BLESS=1` rewrites it as well.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use common::{Category, Expect};

/// Leading `R-X, W-Y, …` of `s`.
fn rule_list(s: &str) -> BTreeSet<String> {
    let mut rules = BTreeSet::new();
    let mut rest = s.trim_start();
    loop {
        let len = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
            .unwrap_or(rest.len());
        let tok = &rest[..len];
        if !(tok.starts_with("R-") || tok.starts_with("W-")) || tok.len() < 3 {
            break;
        }
        rules.insert(tok.to_string());
        match rest[len..].strip_prefix(", ") {
            Some(r) => rest = r,
            None => break,
        }
    }
    rules
}

/// The rule set a ❌ summary names.
fn summary_rules(summary: &str) -> BTreeSet<String> {
    if summary.starts_with("PARSE") {
        return BTreeSet::from(["PARSE".to_string()]);
    }
    match summary.split_once("Core W reports ") {
        Some((_, r)) => rule_list(r),
        None => rule_list(summary),
    }
}

/// `(key, id, mark, summary)` of a header line: `§5.K.3 R-x ❌ R-Edge` → `("K.3", "R-x", '❌', "R-Edge")`.
fn header(line: &str) -> Option<(&str, &str, char, &str)> {
    let (key, rest) = line.strip_prefix("// corpus.md §5.")?.split_once(' ')?;
    let (id, rest) = rest.split_once(' ')?;
    let mut cs = rest.chars();
    let mark = cs.next().filter(|c| matches!(c, '✅' | '❌'))?;
    Some((key, id, mark, cs.as_str().trim()))
}

/// The key of a §5 heading: `### K. …` → `K`, `#### K.3 …` → `K.3`.
fn heading_key(line: &str) -> Option<&str> {
    let key = if let Some(r) = line.strip_prefix("### ") {
        r.split_once(". ")?.0
    } else {
        line.strip_prefix("#### ")?.split_once(' ')?.0
    };
    let mut parts = key.split('.');
    let letter = parts.next()?;
    let ok = letter.len() == 1
        && letter.chars().all(|c| c.is_ascii_uppercase())
        && parts.all(|n| n.parse::<u32>().is_ok());
    ok.then_some(key)
}

/// A generated line `**<ID>** <✅|❌> …`; a milestone-tagged line is hand-written.
fn is_case_line(line: &str) -> bool {
    line.strip_prefix("**")
        .and_then(|l| l.split_once("**"))
        .is_some_and(|(_, r)| r.trim_start().starts_with(['✅', '❌']))
}

/// corpus.md with its case lines replaced by `cases` (key → lines, sorted), or the errors: a
/// heading key that repeats (its cases would be listed under each), a case key no heading has.
fn render(doc: &str, cases: &BTreeMap<String, Vec<String>>) -> Result<String, Vec<String>> {
    let mut chunks: Vec<(Option<&str>, Vec<&str>)> = vec![(None, Vec::new())];
    let mut placed: BTreeSet<&str> = BTreeSet::new();
    let mut errs = Vec::new();
    for line in doc.lines().filter(|l| !is_case_line(l)) {
        if let Some(key) = heading_key(line) {
            if !placed.insert(key) {
                errs.push(format!(
                    "docs/corpus.md: heading key §5.{key} repeats: {line}"
                ));
            }
            chunks.push((Some(key), Vec::new()));
        }
        chunks.last_mut().expect("chunk").1.push(line);
    }
    errs.extend(
        cases
            .keys()
            .filter(|k| !placed.contains(k.as_str()))
            .map(|k| format!("no corpus.md heading for §5.{k}")),
    );
    if !errs.is_empty() {
        return Err(errs);
    }
    let mut out = String::with_capacity(doc.len());
    for (i, (key, mut lines)) in chunks.into_iter().enumerate() {
        while lines.last().is_some_and(|l| l.trim().is_empty()) {
            lines.pop();
        }
        if i > 0 {
            out.push('\n');
        }
        for l in lines {
            out.push_str(l);
            out.push('\n');
        }
        for c in key.and_then(|k| cases.get(k)).into_iter().flatten() {
            out.push('\n');
            out.push_str(c);
            out.push('\n');
        }
    }
    Ok(out)
}

#[test]
fn corpus_md_is_generated_from_case_headers() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let doc_path = base.join("docs/corpus.md");
    let doc = std::fs::read_to_string(&doc_path).expect("docs/corpus.md");
    let mut errs = Vec::new();
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    // key → (ID without `A-`/`R-`, line); the line starts with the ID, so ties sort by it.
    let mut cases: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for (dir, want) in [("accept", '✅'), ("reject", '❌')] {
        for p in common::case_files(&base.join("tests/corpus"), dir) {
            let stem = p.file_stem().unwrap().to_string_lossy().into_owned();
            let loc = format!("tests/corpus/{dir}/{stem}.w");
            if let Some(prev) = seen.insert(stem.clone(), loc.clone()) {
                errs.push(format!("{loc}: `{stem}` also has {prev}"));
            }
            let src = std::fs::read_to_string(&p).expect("corpus file");
            let Some((key, id, mark, summary)) = src.lines().next().and_then(header) else {
                errs.push(format!(
                    "{loc}:1: not `// corpus.md §5.<X>[.<n>] {stem} <✅|❌> <summary>`"
                ));
                continue;
            };
            if id != stem {
                errs.push(format!("{loc}:1: header names `{id}`"));
            }
            if mark != want {
                errs.push(format!(
                    "{loc}:1: header says {mark}, but the file is in {dir}/"
                ));
            }
            if mark == '❌' {
                let named = summary_rules(summary);
                let annotated: BTreeSet<String> = match common::annotations(&src, false) {
                    Ok(Expect::Parse(_)) => BTreeSet::from(["PARSE".to_string()]),
                    Ok(Expect::Reject { errors, .. }) => {
                        errors.into_iter().map(|a| a.rule).collect()
                    }
                    Ok(Expect::Accept(_)) => BTreeSet::new(),
                    Err(e) => {
                        errs.push(format!("{loc}: {e}"));
                        continue;
                    }
                };
                if named.is_empty() {
                    errs.push(format!("{loc}:1: reject header names no rule after ❌"));
                } else if named != annotated {
                    errs.push(format!(
                        "{loc}:1: header names rules {named:?}, but the file annotates {annotated:?}"
                    ));
                }
            }
            let sort = id
                .strip_prefix("A-")
                .or_else(|| id.strip_prefix("R-"))
                .unwrap_or(id);
            let line = format!("**{id}** {mark} {summary}");
            cases
                .entry(key.to_string())
                .or_default()
                .push((sort.to_string(), line.trim_end().to_string()));
        }
    }
    let cases: BTreeMap<String, Vec<String>> = cases
        .into_iter()
        .map(|(k, mut v)| {
            v.sort();
            (k, v.into_iter().map(|(_, l)| l).collect())
        })
        .collect();
    match render(&doc, &cases) {
        Err(e) => errs.extend(e),
        Ok(want) if want != doc => {
            if std::env::var("WEIR_BLESS").is_ok_and(|v| v == "1") {
                std::fs::write(&doc_path, want).expect("write docs/corpus.md");
            } else {
                let n = doc
                    .lines()
                    .zip(want.lines())
                    .position(|(a, b)| a != b)
                    .unwrap_or_else(|| doc.lines().count().min(want.lines().count()));
                errs.push(format!(
                    "docs/corpus.md:{}: differs from what the case headers generate \
                     (`WEIR_BLESS=1 cargo test --test spec` rewrites it)",
                    n + 1
                ));
            }
        }
        Ok(_) => {}
    }
    assert!(
        errs.is_empty(),
        "{} corpus header problems:\n{}",
        errs.len(),
        errs.join("\n")
    );
}

/// Every diagnostic rule has a reject case reporting it (a `Rule` in tests/corpus, an `SRule` in
/// tests/surface, a `PackageRule` in tests/cases, whose packages are directories) or, a
/// warning's rule, an accepted surface case warning of it, and every
/// monitor has an `UNCHECKED violation` witness: a rule or monitor no case reaches can be deleted
/// unnoticed. The `ALL` lists are generated with the enums (`named_enum!`), so none is missed.
#[test]
fn every_rule_and_monitor_has_a_case() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let (mut rules, mut monitors) = (BTreeSet::new(), Vec::new());
    let cases = (common::case_files(&dir, "corpus/reject").into_iter()).chain(
        common::case_files_ext(&dir.join("surface"), "reject", "weir"),
    );
    for p in cases {
        let src = std::fs::read_to_string(&p).expect("case file");
        // A surface case's `//~ WARNING`s set no verdict; a Core W case carries none.
        if let Ok((
            Expect::Reject {
                errors, unchecked, ..
            },
            _,
        )) = common::surface_annotations(&src, false)
        {
            rules.extend(errors.into_iter().map(|a| a.rule));
            if let Some(Category::Violation(m)) = unchecked {
                monitors.push(m);
            }
        }
    }
    for p in common::case_files_ext(&dir.join("surface"), "accept", "weir") {
        let src = std::fs::read_to_string(&p).expect("case file");
        if let Ok((_, warnings)) = common::surface_annotations(&src, true) {
            rules.extend(warnings.into_iter().map(|a| a.rule));
        }
    }
    let cli: String = (common::case_files_ext(&dir, "cases/cli", "case").iter())
        .map(|p| std::fs::read_to_string(p).expect("a case"))
        .collect();
    let missing: Vec<String> = (weir::check::Rule::ALL.iter().map(|r| r.name()))
        .chain(weir::surface::SRule::ALL.iter().map(|r| r.name()))
        .filter(|r| !rules.contains(*r))
        .map(String::from)
        .chain(
            (weir::diagnostics::PackageRule::ALL.iter())
                .filter(|r| !cli.contains(&format!("error[{}]", r.name())))
                .map(|r| format!("{} (tests/cases)", r.name())),
        )
        .chain(
            (weir::interp::Monitor::ALL.iter())
                .filter(|m| !monitors.contains(m))
                .map(|m| format!("violation {m}")),
        )
        .collect();
    assert!(
        missing.is_empty(),
        "no reject case reaches: {}",
        missing.join(", ")
    );
}

/// core.md §1–§4 in its stated format ("How this spec is written"): every rule the checker reports
/// is stated there, every stated rule ends with a `Sources:` line, a stated rule no diagnostic
/// carries says which rules report it (`*Reported as*`), and no sentence is a paragraph.
#[test]
fn core_md_states_every_rule_in_format() {
    const MAX_SENTENCE: usize = 400;
    let doc = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/core.md"))
        .expect("docs/core.md");
    let mut section = 0;
    let mut stated = BTreeSet::new();
    // Stated rules with a `*Reported as*` note: in their §3 block, or on their clause's line.
    let mut noted = BTreeSet::new();
    let mut open: Option<(String, usize)> = None;
    let mut block: Option<String> = None;
    let mut problems = Vec::new();
    let close = |open: &mut Option<(String, usize)>, problems: &mut Vec<String>| {
        if let Some((rule, line)) = open.take() {
            problems.push(format!("core.md:{line}: {rule} has no `Sources:` line"));
        }
    };
    for (i, line) in doc.lines().enumerate() {
        let n = i + 1;
        if let Some(rest) = line.strip_prefix("## ") {
            section = rest
                .split('.')
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
        }
        if !(1..=4).contains(&section) {
            continue;
        }
        // A rule is stated by a bold name: a rule heading, or a named clause inside another rule.
        for bold in line.split("**").skip(1).step_by(2) {
            if bold.starts_with("R-") || bold.starts_with("W-") {
                let rule = bold.split(['.', ' ', ':']).next().unwrap_or(bold);
                stated.insert(rule.to_string());
                if line.contains("*Reported as*") && !line.starts_with("*Reported as*") {
                    noted.insert(rule.to_string());
                }
            }
        }
        let heading = line
            .strip_prefix("**")
            .filter(|r| r.starts_with("R-") || r.starts_with("W-"))
            .and_then(|r| r.split(['.', ' ', '*']).next());
        if let Some(rule) = heading {
            if section == 3 {
                close(&mut open, &mut problems);
                open = Some((rule.to_string(), n));
                block = Some(rule.to_string());
            }
        } else if line.starts_with('#') {
            close(&mut open, &mut problems);
            block = None;
        } else if line.starts_with("Sources:") {
            open = None;
        } else if line.starts_with("*Reported as*") {
            match &block {
                Some(rule) => {
                    noted.insert(rule.clone());
                }
                None => problems.push(format!("core.md:{n}: `*Reported as*` outside a rule")),
            }
        }
        if line.starts_with(['|', ' ']) || line.starts_with("```") {
            continue;
        }
        let mut code = false;
        let prose: String = line
            .chars()
            .filter(|&c| {
                code ^= c == '`';
                !code && c != '`'
            })
            .collect();
        for s in prose.split(". ") {
            if s.chars().count() > MAX_SENTENCE {
                problems.push(format!(
                    "core.md:{n}: a sentence of {} characters (max {MAX_SENTENCE})",
                    s.chars().count()
                ));
            }
        }
    }
    close(&mut open, &mut problems);
    let emitted: BTreeSet<&str> = (weir::check::Rule::ALL.iter().map(|r| r.name()))
        .chain(weir::diagnostics::PackageRule::ALL.iter().map(|r| r.name()))
        .collect();
    for r in &emitted {
        if !stated.contains(*r) {
            problems.push(format!(
                "{r} is reported by the checker but not stated in core.md §1–§4"
            ));
        }
    }
    for r in &stated {
        match (emitted.contains(r.as_str()), noted.contains(r)) {
            (false, false) => problems.push(format!(
                "core.md states {r}, which no diagnostic carries, without a `*Reported as*` note"
            )),
            (true, true) => problems.push(format!(
                "core.md notes {r} as reported by other rules, but diagnostics carry it"
            )),
            _ => {}
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// One condition per numbered clause, where it is measurable: a clause of core.md §1–§4 (its
/// numbered line and the lines indented under it, a code span one word, as `scripts/metrics.py`
/// counts) has at most `MAX_WORDS` words and at most `MAX_JOINED` `;`-joined conditions. At
/// decision 625 the median clause is 36 words; 15 of 526 clauses pass 150 words and 2 join more
/// than 4 conditions. The clauses past either ceiling are owed, listed in `OWED` as `R-X N`, each
/// to be split or shrunk by the work that covers its rule, never by rewording alone; the list
/// holds exactly them, so a new offender fails here and a fixed one must leave the list.
#[test]
fn core_md_clauses_stay_under_the_ceiling() {
    const MAX_WORDS: usize = 150;
    const MAX_JOINED: usize = 4;
    const OWED: &[&str] = &[];
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let core = std::fs::read_to_string(base.join("docs/core.md")).expect("docs/core.md");
    // Code spans become one word `x`, so their `;` and words do not count.
    let uncode = |s: &str| -> String {
        (s.split('`').enumerate())
            .map(|(i, part)| if i % 2 == 0 { part } else { "x" })
            .collect()
    };
    let mut clauses: Vec<(String, String)> = Vec::new();
    let (mut section, mut rule, mut inclause) = (0, None::<String>, false);
    for line in core.lines() {
        if let Some(rest) = line.strip_prefix("## ") {
            section = rest
                .split('.')
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
        }
        if !(1..=4).contains(&section) {
            continue;
        }
        let head = (line.strip_prefix("**"))
            .filter(|r| r.starts_with("R-") || r.starts_with("W-"))
            .and_then(|r| r.split(|c: char| !(c.is_alphanumeric() || c == '-')).next());
        let number = (line.split_once(". "))
            .map(|(n, _)| n)
            .filter(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
        if let Some(r) = head {
            (rule, inclause) = (Some(r.to_string()), false);
        } else if line.starts_with("## ") || line.starts_with("### ") {
            rule = None;
        } else if let (Some(r), Some(n)) = (&rule, number) {
            clauses.push((format!("{r} {n}"), uncode(line)));
            inclause = true;
        } else if rule.is_some()
            && inclause
            && line.starts_with([' ', '\t'])
            && !line.trim().is_empty()
        {
            let last = &mut clauses.last_mut().expect("an open clause").1;
            last.push(' ');
            last.push_str(&uncode(line));
        } else {
            inclause = false;
        }
    }
    let over: BTreeSet<String> = (clauses.iter())
        .filter(|(_, t)| {
            t.split_whitespace().count() > MAX_WORDS || t.matches(';').count() + 1 > MAX_JOINED
        })
        .map(|(k, _)| k.clone())
        .collect();
    let owed: BTreeSet<String> = OWED.iter().map(|s| s.to_string()).collect();
    let new: Vec<_> = over.difference(&owed).collect();
    let fixed: Vec<_> = owed.difference(&over).collect();
    assert!(
        new.is_empty() && fixed.is_empty(),
        "clauses past {MAX_WORDS} words or {MAX_JOINED} `;`-joined conditions and not in \
         `OWED`: {new:?}; in `OWED` but now under both ceilings: {fixed:?}"
    );
}

/// The design documents cite only rules core.md states: design.md exactly those, while
/// systems.md and roadmap.md may also cite a rule systems.md drafts (`**R-X (draft`, `(R-X,
/// draft)`) or records as implemented under another name (`**R-X (implemented as`).
#[test]
fn docs_cite_stated_rules() {
    let docs = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs");
    let read = |f: &str| std::fs::read_to_string(docs.join(f)).expect(f);
    let core = read("core.md");
    let systems = read("systems.md");
    // Every `R-X`/`W-X` token of a text, `R-X` the rule names' shape (`R-FFI-Unwind` included).
    let cited = |text: &str| -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        for (i, _) in text.match_indices(['R', 'W']) {
            if text[..i]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric())
            {
                continue;
            }
            let rest = &text[i..];
            let len = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
                .unwrap_or(rest.len());
            let name = rest[..len].trim_end_matches('-');
            let mut parts = name.split('-');
            let head = parts.next();
            let parts: Vec<&str> = parts.collect();
            if matches!(head, Some("R" | "W"))
                && !parts.is_empty()
                && parts
                    .iter()
                    .all(|p| p.starts_with(|c: char| c.is_ascii_uppercase()))
                && parts[0].len() > 1
            {
                names.insert(name.to_string());
            }
        }
        names
    };
    let stated = cited(&core);
    let drafted = |r: &str| {
        [
            format!("**{r} (draft"),
            format!("({r}, draft)"),
            format!("**{r} (implemented as"),
        ]
        .iter()
        .any(|p| systems.contains(p.as_str()))
    };
    let mut problems = Vec::new();
    for (doc, drafts_ok) in [
        ("design.md", false),
        ("systems.md", true),
        ("roadmap.md", true),
    ] {
        for r in cited(&read(doc)) {
            if !stated.contains(&r) && !(drafts_ok && drafted(&r)) {
                problems.push(format!(
                    "docs/{doc} cites {r}, which core.md does not state"
                ));
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// Every built-in's name reads back as it (`Builtin::from_name`), and no two share a name.
#[test]
fn builtin_names_round_trip() {
    use weir::syntax::Builtin;
    let mut seen = BTreeSet::new();
    for b in Builtin::all() {
        assert_eq!(Builtin::from_name(b.name()), Some(b), "`{b}`");
        assert!(seen.insert(b.name()), "`{b}` named twice");
    }
}

/// Every built-in a surface program calls by name has a `#[builtin] pub fn` in std, its home
/// (`stdlib::builtin_home`, surface.md §3 "Built-in declarations"), and every other one is
/// `FORMS`': reached only through an operator, a method, a path or an index, and documented
/// there. A built-in in neither would be unreachable and undocumented in surface code.
#[test]
fn every_builtin_has_a_home_or_a_form() {
    const FORMS: &[&str] = &[
        "add",
        "add_proved",
        "array_empty",
        "array_get",
        "array_mut",
        "array_ref",
        "array_repeat",
        "array_replace",
        "array_view",
        "array_view_mut",
        "atomic_into_inner",
        "atomic_load",
        "atomic_store",
        "atomic_swap",
        "bit_and",
        "bit_not",
        "bit_or",
        "bit_xor",
        "byte_at",
        "byte_get",
        "byte_put",
        "byte_set",
        "bytes_align_offset",
        "bytes_len",
        "carryless_mul",
        "char_from_u32_unchecked",
        "checked_add",
        "checked_div",
        "checked_mul",
        "checked_rem",
        "checked_sub",
        "compare_exchange",
        "compare_exchange_weak",
        "copy_bytes",
        "count_ones",
        "div",
        "div_proved",
        "fabs",
        "fadd",
        "fceil",
        "fdiv",
        "fetch_add",
        "fetch_and",
        "fetch_max",
        "fetch_min",
        "fetch_or",
        "fetch_sub",
        "fetch_xor",
        "ffloor",
        "ffrom_bits",
        "fis_nan",
        "fmax",
        "fmin",
        "fmul",
        "fmul_add",
        "fneg",
        "frem",
        "from",
        "fround",
        "fsqrt",
        "fsub",
        "fto_bits",
        "ftrunc",
        "leading_zeros",
        "mask_all",
        "mask_any",
        "mask_bits",
        "mask_count",
        "mask_first",
        "mul",
        "mul_high",
        "nearest",
        "put_bytes",
        "put_str",
        "rem",
        "rem_proved",
        "rotate_left",
        "rotate_right",
        "sat",
        "saturating_add",
        "saturating_mul",
        "saturating_sub",
        "shl",
        "shl_proved",
        "shr",
        "shr_proved",
        "simd_bitcast",
        "simd_eq",
        "simd_from_array",
        "simd_ge",
        "simd_gt",
        "simd_lane",
        "simd_le",
        "simd_load",
        "simd_lookup16",
        "simd_lt",
        "simd_madd",
        "simd_reduce_add",
        "simd_reduce_and",
        "simd_reduce_max",
        "simd_reduce_min",
        "simd_reduce_or",
        "simd_reduce_xor",
        "simd_reverse",
        "simd_saturating_madd",
        "simd_select",
        "simd_splat",
        "simd_store",
        "simd_to_array",
        "simd_with_lane",
        "slice",
        "slice_mut",
        "str_byte",
        "str_bytes",
        "str_len",
        "sub",
        "sub_proved",
        "swap_bytes",
        "trailing_zeros",
        "try_from",
        "unbox",
        "wrap",
    ];
    let mut problems = Vec::new();
    for b in weir::syntax::Builtin::all() {
        let n = b.name();
        match (weir::stdlib::builtin_home(n), FORMS.contains(&n)) {
            (None, false) => problems.push(format!(
                "`{n}` has no `#[builtin] pub fn` in std and is not in `FORMS`"
            )),
            (Some(m), true) => problems.push(format!(
                "`{n}` is declared in `std::{m}`: drop it from `FORMS`"
            )),
            _ => {}
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// Every built-in is in docs/syntax.md and called by a corpus or surface case's code, so none
/// loses its spec or its test unnoticed. `UNCASED` lists those no case calls yet; a built-in a
/// case comes to call must leave it.
#[test]
fn every_builtin_is_documented_and_cased() {
    const UNCASED: &[&str] = &[
        "fabs", "fceil", "ffloor", "fmax", "fround", "ftrunc", "simd_ge",
    ];
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let idents = |s: &str| -> BTreeSet<String> {
        (s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
            .filter(|w| !w.is_empty())
            .map(String::from)
            .collect()
    };
    let syntax = idents(&std::fs::read_to_string(base.join("docs/syntax.md")).expect("syntax.md"));
    let tests = base.join("tests");
    let mut called = BTreeSet::new();
    for (dir, ext) in [
        ("corpus/accept", "w"),
        ("corpus/reject", "w"),
        ("surface/accept", "weir"),
        ("surface/reject", "weir"),
    ] {
        for p in common::case_files_ext(&tests, dir, ext) {
            let src = std::fs::read_to_string(&p).expect("case file");
            for l in src.lines() {
                called.extend(idents(l.split("//").next().unwrap_or("")));
            }
        }
    }
    let mut problems = Vec::new();
    for b in weir::syntax::Builtin::all() {
        let n = b.name();
        if !syntax.contains(n) {
            problems.push(format!("`{n}` is not in docs/syntax.md"));
        }
        match (called.contains(n), UNCASED.contains(&n)) {
            (false, false) => problems.push(format!("no case calls `{n}`")),
            (true, true) => problems.push(format!("a case calls `{n}`: drop it from `UNCASED`")),
            _ => {}
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// The two highlighters (editors/nvim/syntax/weir.vim, playground/web/highlight.js) know the same
/// words, those cover every keyword of the Core W and surface grammars (syntax.md, surface.md)
/// and the parser's built-in type names, Vim's built-in calls are `Builtin`'s names (highlight.js
/// knows built-in calls by shape), and syntax.md lists exactly those type names.
#[test]
fn highlighters_agree() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let read = |f: &str| std::fs::read_to_string(base.join(f)).expect(f);
    let words = |s: &str| -> BTreeSet<String> { s.split_whitespace().map(String::from).collect() };
    // Vim: every `syn keyword` group but the comment markers; its built-in calls apart.
    let vim = read("editors/nvim/syntax/weir.vim");
    let mut vim_words = BTreeSet::new();
    for l in vim.lines() {
        if let Some(rest) = l.strip_prefix("syn keyword ")
            && let Some((group, ws)) = rest.split_once(char::is_whitespace)
            && group != "weirTodo"
        {
            vim_words.extend(words(ws));
        }
    }
    let calls = (vim.split("let s:builtins = [").nth(1))
        .and_then(|r| r.split("unlet s:builtins").next())
        .unwrap_or("");
    let builtins: BTreeSet<String> = (calls.split('\'').skip(1).step_by(2))
        .filter(|w| w.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        .map(String::from)
        .collect();
    // JS: the string literals of each `words(…)` call.
    let js = read("playground/web/highlight.js");
    let mut js_words = BTreeSet::new();
    for call in js.split("words(").skip(1) {
        let args = call.split(')').next().unwrap_or("");
        for lit in args.split('"').skip(1).step_by(2) {
            js_words.extend(words(lit));
        }
    }
    // JS highlights built-in calls by shape, so Vim's `weirBuiltin` keywords are its own.
    let vim_only: BTreeSet<String> = (vim.lines())
        .filter_map(|l| l.strip_prefix("syn keyword weirBuiltin "))
        .flat_map(words)
        .collect();
    let mut problems = Vec::new();
    // Vim's built-in calls are `Builtin`'s names and the forms that call like one.
    let mut names: BTreeSet<String> = weir::syntax::Builtin::all()
        .map(|b| b.name().to_string())
        .collect();
    names.extend(["event", "abort", "variants", "fields", "type_name"].map(String::from));
    let vim_calls: BTreeSet<String> = builtins.union(&vim_only).cloned().collect();
    for w in vim_calls.symmetric_difference(&names) {
        problems.push(format!(
            "`{w}` is in one of Vim's built-in calls and `Builtin` only"
        ));
    }
    let vim_kw: BTreeSet<String> = vim_words.difference(&vim_only).cloned().collect();
    for w in vim_kw.symmetric_difference(&js_words) {
        problems.push(format!("`{w}` is in one highlighter's word lists only"));
    }
    // Grammar keywords: quoted words in the EBNF blocks; `_`, `A` and `S` are not keywords.
    for doc in ["docs/syntax.md", "docs/surface.md"] {
        let text = read(doc);
        for block in text.split("```ebnf").skip(1) {
            let block = block.split("```").next().unwrap_or("");
            for w in block.split('"').skip(1).step_by(2) {
                let ident = w.starts_with(|c: char| c.is_ascii_alphabetic())
                    && w.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
                if ident
                    && !matches!(w, "A" | "S")
                    && !vim_words.contains(w)
                    && !builtins.contains(w)
                {
                    problems.push(format!("{doc}: grammar keyword `{w}` is not highlighted"));
                }
            }
        }
    }
    let types: BTreeSet<String> = weir::syntax::TYPE_KEYWORDS
        .iter()
        .map(|t| t.to_string())
        .collect();
    for t in types.difference(&vim_kw) {
        problems.push(format!("built-in type `{t}` is not highlighted"));
    }
    let syntax = read("docs/syntax.md");
    let listed = (syntax.split("except the built-in type names `").nth(1))
        .and_then(|r| r.split('`').next())
        .map(words)
        .unwrap_or_default();
    if listed != types {
        problems.push(format!(
            "docs/syntax.md's built-in type names differ from TYPE_KEYWORDS: {:?} vs {:?}",
            listed.symmetric_difference(&types).collect::<Vec<_>>(),
            "symmetric difference"
        ));
    }
    // The tree-sitter grammar (editors/tree-sitter-weir) has no word the highlighters lack, and
    // its highlight query knows Vim's built-in calls; `A`, `S` are edges and `alloc`, `free` what
    // a region supplies (`r.alloc`), no keywords.
    let is_word = |w: &str| {
        w.starts_with(|c: char| c.is_ascii_alphabetic())
            && w.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let known = |w: &str| {
        matches!(w, "A" | "S" | "alloc" | "free") || vim_words.contains(w) || builtins.contains(w)
    };
    let grammar = read("editors/tree-sitter-weir/src/grammar.json");
    let strings: BTreeSet<&str> = (grammar.split("\"type\": \"STRING\"").skip(1))
        .filter_map(|r| r.split("\"value\": \"").nth(1)?.split('"').next())
        .collect();
    for w in strings.into_iter().filter(|w| is_word(w) && !known(w)) {
        problems.push(format!(
            "tree-sitter keyword `{w}` is in no highlighter's word lists"
        ));
    }
    let query = read("editors/tree-sitter-weir/queries/highlights.scm");
    let quoted = |s: &str| -> BTreeSet<String> {
        (s.split('"').skip(1).step_by(2))
            .filter(|w| is_word(w))
            .map(String::from)
            .collect()
    };
    let mut query_calls = BTreeSet::new();
    let mut rest = String::new();
    for (i, part) in query.split("(#any-of? @function.builtin").enumerate() {
        let (calls, after) = if i == 0 {
            ("", part)
        } else {
            part.split_once(')').unwrap_or((part, ""))
        };
        query_calls.extend(quoted(calls));
        rest.push_str(after);
    }
    for w in query_calls.symmetric_difference(&vim_calls) {
        problems.push(format!(
            "`{w}` is in one of highlights.scm's and Vim's built-in calls only"
        ));
    }
    for w in quoted(&rest).iter().filter(|w| !known(w)) {
        problems.push(format!(
            "highlights.scm's `{w}` is in no highlighter's word lists"
        ));
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// A reject case's program as a user would save it: no header, `//~` or `//|` line, and no
/// blank line at either end.
fn example_program(src: &str) -> String {
    let harness = |l: &str| l.starts_with("//~") || l.starts_with("//|");
    let kept: Vec<&str> = (src.lines().skip(1))
        .filter(|l| !harness(l.trim_start()))
        .collect();
    kept.join("\n").trim_matches('\n').to_string()
}

/// A rule's example case: how small it is (code lines, bytes, file name), then its program.
type Smallest = ((usize, usize, String), String);

const EXAMPLES_INTRO: &str = "# Rule examples

One program per rule that `weir check` rejects with that rule alone, and what it prints for the program saved as `example.weir`: what `weir explain <rule>` shows after the rule's statement (`src/rules.rs` embeds this file). Generated from the smallest case of each rule in tests/surface/reject (`tests/spec.rs`); `WEIR_BLESS=1 cargo test --test spec` rewrites it. A rule with no section has no surface case that reports it alone.
";

/// docs/rule-examples.md is what the surface reject cases generate, each example's diagnostics
/// its rule's alone, and `weir::rules::examples` reads back exactly the generated examples.
/// Tier: `quick` (one check per rule, case-parallel).
#[test]
fn rule_examples_md_is_generated_from_surface_cases() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut smallest: BTreeMap<String, Smallest> = BTreeMap::new();
    for p in common::case_files_ext(&base.join("tests/surface"), "reject", "weir") {
        let src = std::fs::read_to_string(&p).expect("case file");
        // A case whose annotations do not parse is tests/surface.rs's finding.
        let Ok(Expect::Reject { errors, .. }) = common::annotations(&src, false) else {
            continue;
        };
        let rules: BTreeSet<String> = errors.into_iter().map(|a| a.rule).collect();
        if rules.len() != 1 {
            continue;
        }
        let rule = rules.into_iter().next().expect("one rule");
        let program = example_program(&src);
        let code = |l: &&str| !l.trim().is_empty() && !l.trim_start().starts_with("//");
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        let size = (program.lines().filter(code).count(), program.len(), name);
        if smallest.get(&rule).is_none_or(|(s, _)| size < *s) {
            smallest.insert(rule, (size, program));
        }
    }
    let chosen: Vec<(String, Smallest)> = smallest.into_iter().collect();
    let diagnostics = common::par_map(&chosen, |(rule, ((.., name), program))| {
        let printed = common::check_printed(weir::rules::EXAMPLE_FILE, &format!("{program}\n"));
        let text = printed.text.trim_end().to_string();
        let own = format!("error[{rule}]: ");
        let errors = || text.lines().filter(|l| l.starts_with("error["));
        let alone = errors().count() > 0 && errors().all(|l| l.starts_with(&own));
        // A fence or a heading in either block would end it for `weir::rules::examples`.
        let fenced = |t: &str| {
            t.lines()
                .all(|l| !l.starts_with("```") && !l.starts_with("## "))
        };
        match alone && fenced(program) && fenced(&text) {
            true => Ok(text),
            false => Err(format!(
                "tests/surface/reject/{name}: no example of {rule}, its program without harness lines prints\n{text}"
            )),
        }
    });
    let mut errs = Vec::new();
    let mut want = EXAMPLES_INTRO.to_string();
    let mut generated = Vec::new();
    for ((rule, ((.., name), program)), text) in chosen.iter().zip(diagnostics) {
        match text {
            Ok(text) => {
                want.push_str(&format!(
                    "\n## {rule}\n\nFrom tests/surface/reject/{name}.\n\n```weir\n{program}\n```\n\n```text\n{text}\n```\n"
                ));
                generated.push((rule.clone(), program.clone(), text));
            }
            Err(e) => errs.push(e),
        }
    }
    let doc_path = base.join("docs/rule-examples.md");
    let doc = std::fs::read_to_string(&doc_path).expect("docs/rule-examples.md");
    match (errs.is_empty(), want == doc) {
        (false, _) => {}
        (true, false) if common::blessing() => {
            std::fs::write(&doc_path, want).expect("write docs/rule-examples.md");
        }
        (true, false) => {
            let n = (doc.lines().zip(want.lines())).position(|(a, b)| a != b);
            let n = n.unwrap_or_else(|| doc.lines().count().min(want.lines().count()));
            errs.push(format!(
                "docs/rule-examples.md:{}: differs from what tests/surface/reject generates \
                 (`WEIR_BLESS=1 cargo test --test spec` rewrites it)",
                n + 1
            ));
        }
        (true, true) => {
            let embedded: Vec<(String, String, String)> = weir::rules::examples()
                .map(|e| (e.rule.into(), e.program.into(), e.diagnostics.into()))
                .collect();
            if embedded != generated {
                errs.push(
                    "weir::rules::examples() does not read docs/rule-examples.md back".into(),
                );
            }
        }
    }
    assert!(errs.is_empty(), "{}", errs.join("\n"));
}
