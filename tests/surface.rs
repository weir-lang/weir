//! Surface corpus runner (docs/surface.md §13): validates `tests/surface/MANIFEST` against
//! `tests/corpus` and `tests/surface/{accept,reject}/*.weir`, and checks every surface case.
//! A reject case is compared by its set of (rule, line) pairs, so a duplicate report, a moved
//! column or a reworded message on a line that keeps its rules is invisible here: tests/cli.rs
//! pins those. With `--exact` names and not `MANIFEST`, it reads only the named cases and the
//! Core W cases they transcribe, and prints no manifest counts.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::mem::take;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use common::{Expect, Move, Reported, bless_file, reported, shown};
use weir::diagnostics::Code;
use weir::package::FsLoader;
use weir::surface::Verdict;
use weir::syntax::{FileId, Program, SourceMap, Span};
use weir::{Analysis, Failure};

/// The case name of the suite-wide checks (MANIFEST, headers, coverage of the `//|` snippets).
const MANIFEST: &str = "MANIFEST";

#[derive(Clone, Copy, Debug)]
enum Status {
    Ported,
    Deferred,
    CoreOnly,
}

#[derive(Debug)]
enum CaseKind {
    /// A transcription of the Core W case whose annotations are `core`.
    Transcription {
        id: String,
        core: Expect,
    },
    SurfaceOnly {
        id: String,
    },
}

#[derive(Debug)]
struct SurfaceCase {
    name: String,
    path: PathBuf,
    accept: bool,
    kind: CaseKind,
}

fn parse_manifest(text: &str) -> Result<BTreeMap<String, Status>, Vec<String>> {
    let mut map = BTreeMap::new();
    let mut errs = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw.split('#').next().unwrap_or(raw).trim();
        if line.is_empty() {
            continue;
        }
        let mut words = line.split_whitespace();
        let Some(id) = words.next() else {
            continue;
        };
        let Some(kind) = words.next() else {
            errs.push(format!("MANIFEST:{line_no}: missing status for `{id}`"));
            continue;
        };
        let status = match kind {
            "ported" => {
                if words.next().is_some() {
                    errs.push(format!(
                        "MANIFEST:{line_no}: trailing text after `{id} ported`"
                    ));
                    continue;
                }
                Status::Ported
            }
            "deferred" => {
                let Some(ms) = words.next() else {
                    errs.push(format!(
                        "MANIFEST:{line_no}: `deferred` needs `<milestone> <reason>`"
                    ));
                    continue;
                };
                if words.next().is_none() {
                    errs.push(format!(
                        "MANIFEST:{line_no}: `deferred {ms}` needs a `<reason>`"
                    ));
                    continue;
                }
                Status::Deferred
            }
            "core-only" => {
                let Some(rule) = words.next() else {
                    errs.push(format!(
                        "MANIFEST:{line_no}: `core-only` needs `<rule> <reason>`"
                    ));
                    continue;
                };
                if !(rule.starts_with("R-") || rule.starts_with("W-") || rule == "PARSE") {
                    errs.push(format!(
                        "MANIFEST:{line_no}: bad rule `{rule}` in `core-only`"
                    ));
                    continue;
                }
                if words.next().is_none() {
                    errs.push(format!(
                        "MANIFEST:{line_no}: `core-only {rule}` needs a `<reason>`"
                    ));
                    continue;
                }
                Status::CoreOnly
            }
            other => {
                errs.push(format!(
                    "MANIFEST:{line_no}: unknown status `{other}` for `{id}`"
                ));
                continue;
            }
        };
        if map.insert(id.to_string(), status).is_some() {
            errs.push(format!("MANIFEST:{line_no}: duplicate entry for `{id}`"));
        }
    }
    if errs.is_empty() { Ok(map) } else { Err(errs) }
}

/// A Core W corpus case, as the surface cases and MANIFEST refer to it.
struct CoreCase {
    accept: bool,
    has_snippet: bool,
    src: String,
}

fn parse_surface_header(
    line: &str,
    stem: &str,
    accept: bool,
    corpus_map: &BTreeMap<String, CoreCase>,
) -> Result<CaseKind, String> {
    if let Some(rest) = line.strip_prefix("// surface-only ") {
        let (id, rest) = rest
            .split_once(' ')
            .ok_or("header must be `// surface-only <ID> ✅|❌ <summary>`")?;
        if id != stem {
            return Err(format!("header names `{id}`, file stem is `{stem}`"));
        }
        let mut cs = rest.chars();
        let mark = cs
            .next()
            .filter(|c| matches!(c, '✅' | '❌'))
            .ok_or("header missing `✅` or `❌`")?;
        let want = if accept { '✅' } else { '❌' };
        if mark != want {
            return Err(format!("header says {mark}, but file is in the other dir"));
        }
        if cs.as_str().trim().is_empty() {
            return Err("header missing summary after mark".into());
        }
        return Ok(CaseKind::SurfaceOnly { id: id.to_string() });
    }
    if let Some(rest) = line.strip_prefix("// surface ") {
        let id = rest.trim();
        if id != stem {
            return Err(format!("header names `{id}`, file stem is `{stem}`"));
        }
        let Some(core) = corpus_map.get(id) else {
            return Err(format!("no Core W corpus case `{id}`"));
        };
        if core.accept != accept {
            return Err(format!(
                "`{id}` verdict directory disagrees with Core W corpus case"
            ));
        }
        let core = common::annotations(&core.src, accept).map_err(|e| format!("`{id}`: {e}"))?;
        return Ok(CaseKind::Transcription {
            id: id.to_string(),
            core,
        });
    }
    Err("line 1 must be `// surface <ID>` or `// surface-only <ID> ✅|❌ <summary>`".into())
}

/// The analysis's elaborated program, if it elaborated, and its reported diagnostics: its `S-`
/// errors and the check's of what of it is still checked (surface.md §1 "Errors of every
/// phase"), or its check's.
fn check_once(an: &Analysis) -> Result<(Option<&Program>, Vec<Reported>), String> {
    let sm = an.sources();
    match an.program() {
        Err(Failure::Surface(errs)) => {
            let mut diags: Vec<Reported> = (errs.iter())
                .map(|e| Reported {
                    code: Code::Surface(e.rule),
                    span: e.span,
                    shown: sm.show(e).to_string(),
                })
                .collect();
            if let Some((_, report, _)) = an.rest() {
                diags.extend(reported(sm, &report.diags));
            }
            Ok((None, diags))
        }
        Err(Failure::Parse(e)) => Err(format!("unexpected Core W parse error: {}", sm.show(e))),
        Ok(prog) => Ok((
            Some(prog),
            reported(sm, &an.report().expect("elaborated").diags),
        )),
    }
}

/// Diagnostics an `@<line>` cannot name: those in the prelude.
fn in_prelude(span: Span) -> bool {
    span.file == FileId::Prelude
}

/// The rule set of `diags`, `None` for an accepted program.
fn rule_set(diags: impl ExactSizeIterator<Item = Code>) -> Option<BTreeSet<&'static str>> {
    (diags.len() > 0).then(|| diags.map(Code::name).collect())
}

/// Every diagnostic's primary position is in code: on a token, never in a comment or the
/// whitespace between tokens (surface.md §12), so an agent reading `line:col` reads the code
/// at fault.
fn check_positions_in_code(sm: &SourceMap, diags: &[Reported]) -> Result<(), String> {
    for r in diags {
        if in_prelude(r.span) || r.span == Span::default() {
            continue;
        }
        let Some(text) = sm.text(r.span.file) else {
            continue;
        };
        let at = sm.offset(r.span);
        let (tokens, _) = weir::surface::read::lex::lex(r.span.file, text);
        let tok = tokens.iter().find(|t| t.lo <= at && at < t.hi);
        if let Some(tok) = tok.filter(|t| t.is_trivia()) {
            let what = if tok.text(text).starts_with("//") {
                "a comment"
            } else {
                "whitespace"
            };
            return Err(format!("primary position in {what}: {}", r.shown));
        }
    }
    Ok(())
}

/// The elaboration's warnings (design decision 91) that `weir check` prints beside `diags`, its
/// errors, rendered as it prints them: `SRule::warns` of the program's verdict.
fn warnings_of(an: &Analysis, diags: &[Reported]) -> Vec<Reported> {
    let sm = an.sources();
    let verdict = match (an.program().is_ok(), diags.is_empty()) {
        (false, _) => Verdict::LoweringFailed,
        (true, false) => Verdict::CheckRejected,
        (true, true) => Verdict::Accepted,
    };
    let warned = an.elaboration().map_or(&[][..], |e| &e.warnings);
    (warned.iter())
        .filter(|w| w.rule.warns(verdict))
        .map(|w| Reported {
            code: Code::Surface(w.rule),
            span: w.span,
            shown: format!("{}: warning[{}]: {}", sm.at(w.span), w.rule, w.message(sm)),
        })
        .collect()
}

/// The (rule, line) set of the warnings `got` equals the `//~ WARNING` set `exp`.
fn match_warnings(
    sm: &SourceMap,
    exp: &[common::ErrorAnn],
    got: &[Reported],
) -> Result<(), String> {
    let lines: BTreeSet<(&str, u32)> = (got.iter())
        .map(|r| (r.code.name(), sm.loc(r.span).line))
        .collect();
    let mut want = BTreeSet::new();
    for a in exp {
        if !want.insert((a.rule.as_str(), a.line)) {
            return Err(format!("duplicate `//~ WARNING {} @{}`", a.rule, a.line));
        }
    }
    if lines != want {
        let pairs = |s: Vec<&(&str, u32)>| {
            (s.iter().map(|(r, l)| format!("{r} @{l}")))
                .collect::<Vec<_>>()
                .join(", ")
        };
        return Err(format!(
            "warnings missing: [{}], unexpected: [{}]; got:\n{}",
            pairs(want.difference(&lines).collect()),
            pairs(lines.difference(&want).collect()),
            shown(got)
        ));
    }
    Ok(())
}

/// Printing `prog` and parsing it back keeps the verdict and rules (`diags`, its check's). What
/// R-Comptime clause 8 reports of another package's function reads the package each file is in,
/// which Core W text does not carry (the reprint is one file), so those diagnostics are set
/// aside.
fn check_roundtrip(prog: &Program, diags: &[Reported]) -> Result<(), String> {
    let crossing = |r: &&Reported| r.shown.contains("runs at compile time here, but");
    let kept: Vec<Code> = (diags.iter().filter(|r| !crossing(r)))
        .map(|r| r.code)
        .collect();
    let r1 = rule_set(kept.into_iter());
    let printed = weir::print::program(prog);
    let a2 = Analysis::new("reprinted.w", &printed);
    let report = a2.report().map_err(|e| {
        format!(
            "reprinted elaborated program does not parse: {}\n{printed}",
            a2.sources().show(e)
        )
    })?;
    let r2 = rule_set(report.diags.iter().map(|d| Code::Check(d.rule)));
    if r1 != r2 {
        return Err(format!(
            "print -> parse -> check changed verdict/rules: {r1:?} -> {r2:?}\n{printed}"
        ));
    }
    Ok(())
}

/// Core W notation a surface programmer never writes, which a message they read must not show
/// (decision 4531): `free⟨_⟩`, `Δ_inst`, `⊆`, `Cont[…]` (the surface writes `Cont<…>`), region
/// variables (`'r`, `_r`), generated names (`__v`, `Less__K`), a bracketed region or argument
/// after a type, an effect or `fn` (`Box[r]`, `Buf<u8>[_]`, `Alloc[heap]`, `fn[c: Alloc]`: the
/// surface writes `in r`, angle brackets and a row) and the byte type's name `Bytes`.
fn core_notation(line: &str) -> Vec<String> {
    let mut found: Vec<String> = ["⟨", "⟩", "Δ", "⊆"]
        .into_iter()
        .filter(|s| line.contains(s))
        .map(str::to_string)
        .collect();
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let cs: Vec<char> = line.chars().collect();
    for (i, &c) in cs.iter().enumerate() {
        let after = cs[i + 1..]
            .iter()
            .take_while(|c| word(**c))
            .collect::<String>();
        // Where a region is written: in a type (`&'r T`, `<'r>`) or quoted alone; `` `f`'s ``
        // is English.
        let opens = i
            .checked_sub(1)
            .is_none_or(|j| matches!(cs[j], ' ' | '&' | '<' | '(' | '['));
        // A region variable `'r`; a char literal `'a'` closes its quote.
        if c == '\'' && opens && !after.is_empty() && cs.get(i + 1 + after.len()) != Some(&'\'') {
            found.push(format!("'{after}"));
        }
    }
    for (i, &c) in cs.iter().enumerate() {
        if c != '[' {
            continue;
        }
        let before: String = cs[..i].iter().rev().take_while(|c| word(**c)).collect();
        let before: String = before.chars().rev().collect();
        // A type or effect is capitalised; an index into a local (`v[i]`) is not.
        if before.starts_with(char::is_uppercase) || before == "fn" {
            found.push(format!("{before}["));
        } else if before.is_empty() && i > 0 && cs[i - 1] == '>' {
            found.push(">[".to_string());
        }
    }
    for (w, sep) in line
        .split(|c| !word(c))
        .zip(std::iter::once(' ').chain(line.chars().filter(|c| !word(*c))))
    {
        // `_r`, `_r1`: an inferred region's name.
        let region = w
            .strip_prefix("_r")
            .is_some_and(|d| d.chars().all(|c| c.is_ascii_digit()));
        // `__v`, `x__1`: a name elaboration made; `Bytes`, but not the rule `R-Bytes`.
        if region || w.contains("__") || w == "Bytes" && sep != '-' {
            found.push(w.to_string());
        }
    }
    found
}

/// Core W notation that may stay in what a surface programmer reads, each with why: `(where,
/// notation, reason)`, `where` a case or expected-output file name, or `*` for every one.
const NOTATION_ALLOWED: &[(&str, &str, &str)] = &[
    (
        "*",
        "'static",
        "R-Loan's fix compares `T: owned` with Rust's `T: 'static`, which a newcomer from Rust knows",
    ),
    (
        "reject/R-iter-buf-push-while-pulling.weir",
        "__it",
        "a `for` loop's iterator, a local the desugaring binds; naming it by the iterated expression needs that expression's text, which `pull_loop` does not have",
    ),
];

/// `text`'s Core W notation not allowed for `at`, one line each. Notation the program `src`
/// itself writes (`Cont<Unit, once>` as a field's type) is its own.
fn notation_errors(at: &str, text: &str, src: &str) -> Vec<String> {
    let mut errs = Vec::new();
    for line in text.lines() {
        for n in core_notation(line) {
            let allowed =
                (NOTATION_ALLOWED.iter()).any(|(w, a, _)| (*w == at || *w == "*") && *a == n);
            if !src.contains(&n) && !allowed {
                errs.push(format!("{at}: Core W notation `{n}` in `{line}`"));
            }
        }
    }
    errs
}

/// The CLI's diagnostics for `an` as `weir check --format short` prints them.
fn cli_text(an: &Analysis) -> String {
    let ds = weir::diagnostics::collect(an, weir::diagnostics::Scope::Check);
    weir::diagnostics::render(&ds, weir::diagnostics::Layout::Short, an.sources())
}

fn bless_case(case: &SurfaceCase) -> Result<Option<Move>, String> {
    let src = std::fs::read_to_string(&case.path).map_err(|e| e.to_string())?;
    let an = Analysis::new_surface(&case.path.display().to_string(), &src, &FsLoader);
    let (_, diags) = check_once(&an)?;
    if diags.is_empty()
        || matches!(case.kind, CaseKind::Transcription { .. })
            && diags.iter().any(|r| matches!(r.code, Code::Surface(_)))
    {
        return Ok(None);
    }
    bless_file(&case.path, &src, an.sources(), &diags)
}

/// A surface reject case carries `//~ ERROR`s and, where its unchecked run is a monitor's witness
/// that no Core W case is (a std collection's cursor), `//~ UNCHECKED` (decision 6500); its run is
/// explored either way. Most carry none: some transcriptions' runs end elsewhere than their Core
/// W case's. A case in either directory states its warnings exactly, `//~ WARNING` (design
/// decision 91): an accept case with warnings is still accepted and run.
fn run_case(case: &SurfaceCase) -> Result<(), String> {
    let src = std::fs::read_to_string(&case.path).map_err(|e| e.to_string())?;
    let (mut exp, warned) = common::surface_annotations(&src, case.accept)?;
    if let Expect::Parse(_)
    | Expect::Reject {
        io_faults: Some(_), ..
    } = exp
    {
        return Err("a surface reject case carries no `//~ PARSE` or `//~ IO-FAULTS`".into());
    }
    let an = Analysis::new_surface(&case.path.display().to_string(), &src, &FsLoader);
    let (prog, diags) = check_once(&an)?;
    let warnings = warnings_of(&an, &diags);
    check_positions_in_code(an.sources(), &diags)?;
    check_positions_in_code(an.sources(), &warnings)?;
    match_warnings(an.sources(), &warned, &warnings)?;
    let errs = notation_errors(&case.name, &cli_text(&an), &src);
    if !errs.is_empty() {
        return Err(errs.join("\n"));
    }
    if let Some(prog) = prog {
        check_roundtrip(prog, &diags)?;
    }
    if let CaseKind::Transcription { core, .. } = &case.kind {
        if prog.is_none() {
            let diags = shown(&diags);
            return Err(format!("transcription failed to elaborate:\n{diags}"));
        }
        match (core, &mut exp) {
            // A transcription adds its Core W case's run expectations.
            (Expect::Accept(base), Expect::Accept(run)) => *run = take(run).or(base.clone()),
            (Expect::Reject { errors, .. }, Expect::Reject { .. }) if !diags.is_empty() => {
                let got: BTreeSet<&str> = diags.iter().map(|r| r.code.name()).collect();
                let want: BTreeSet<&str> = errors.iter().map(|a| a.rule.as_str()).collect();
                if got != want {
                    return Err(format!(
                        "reported rule set {got:?} != Core W case's {want:?}"
                    ));
                }
            }
            (Expect::Parse(_), _) => return Err("the Core W case is a parse rejection".into()),
            _ => {}
        }
    }
    common::judge(&an, exp, &diags, in_prelude)
}

fn main() -> ExitCode {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let corpus_root = manifest_dir.join("tests/corpus");
    let surface_root = manifest_dir.join("tests/surface");
    let sel = common::Selection::from_args();
    // An exact selection without the suite-wide checks reads its own case files and the Core W
    // cases they transcribe, never walking a directory: a driver running one case a process
    // pays for that case alone.
    if sel.exactly().is_some() && !sel.selects(MANIFEST) {
        let cases = exact_cases(&sel, &corpus_root, &surface_root);
        return finish(&sel, cases, Vec::new(), None, &surface_root);
    }

    // 1. Scan Core W corpus cases and identify which have `//|` snippets.
    let mut corpus_map: BTreeMap<String, CoreCase> = BTreeMap::new();
    for (dir, accept) in [("accept", true), ("reject", false)] {
        for f in common::case_files(&corpus_root, dir) {
            let id = f.file_stem().unwrap().to_string_lossy().into_owned();
            let src = std::fs::read_to_string(&f).expect("read corpus case");
            let has_snippet = src.lines().any(|l| l.starts_with("//|"));
            corpus_map.insert(
                id,
                CoreCase {
                    accept,
                    has_snippet,
                    src,
                },
            );
        }
    }

    // 2. Read and validate MANIFEST.
    let manifest_path = surface_root.join("MANIFEST");
    let manifest_text = match std::fs::read_to_string(&manifest_path) {
        Ok(s) => s,
        Err(e) => {
            println!("FAIL MANIFEST: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut manifest_errs = Vec::new();
    let manifest = match parse_manifest(&manifest_text) {
        Ok(m) => m,
        Err(es) => {
            manifest_errs.extend(es);
            BTreeMap::new()
        }
    };

    for (id, core) in &corpus_map {
        if core.has_snippet && !manifest.contains_key(id) {
            manifest_errs.push(format!(
                "MANIFEST: corpus case `{id}` has a `//|` snippet but is missing from MANIFEST"
            ));
        }
    }
    for id in manifest.keys() {
        match corpus_map.get(id) {
            None => manifest_errs.push(format!("MANIFEST: unknown corpus case `{id}`")),
            Some(core) if !core.has_snippet => {
                manifest_errs.push(format!("MANIFEST: corpus case `{id}` has no `//|` snippet"))
            }
            Some(_) => {}
        }
    }

    // 3. Scan surface case files.
    let mut all_surface: Vec<SurfaceCase> = Vec::new();
    let mut seen_transcriptions: BTreeSet<String> = BTreeSet::new();
    let mut surface_only_count = 0usize;

    for (dir, accept) in [("accept", true), ("reject", false)] {
        for f in common::case_files_ext(&surface_root, dir, "weir") {
            let stem = f.file_stem().unwrap().to_string_lossy().into_owned();
            let name = format!("{dir}/{}.weir", stem);
            let src = match std::fs::read_to_string(&f) {
                Ok(s) => s,
                Err(e) => {
                    manifest_errs.push(format!("{name}: {e}"));
                    continue;
                }
            };
            let first = src.lines().next().unwrap_or("");
            match parse_surface_header(first, &stem, accept, &corpus_map) {
                Ok(kind) => {
                    match &kind {
                        CaseKind::Transcription { id, .. } => {
                            seen_transcriptions.insert(id.clone());
                            match manifest.get(id) {
                                Some(Status::Ported) => {}
                                Some(_) => manifest_errs.push(format!(
                                    "{name}: transcription of `{id}` exists, but MANIFEST does not mark it `ported`"
                                )),
                                None => manifest_errs.push(format!(
                                    "{name}: transcription of `{id}` is not listed as `ported` in MANIFEST"
                                )),
                            }
                        }
                        CaseKind::SurfaceOnly { id } => {
                            surface_only_count += 1;
                            if manifest.contains_key(id) {
                                manifest_errs.push(format!(
                                    "{name}: `surface-only` case `{id}` must not be in MANIFEST"
                                ));
                            }
                        }
                    }
                    all_surface.push(SurfaceCase {
                        name,
                        path: f,
                        accept,
                        kind,
                    });
                }
                Err(e) => manifest_errs.push(format!("{name}:1: {e}")),
            }
        }
    }

    for (id, status) in &manifest {
        if matches!(status, Status::Ported) && !seen_transcriptions.contains(id) {
            manifest_errs.push(format!(
                "MANIFEST: `{id}` is marked `ported`, but no `tests/surface/{{accept,reject}}/{id}.weir` file exists"
            ));
        }
    }
    // The CLI's expected outputs for surface programs show no Core W notation either.
    let cli_root = manifest_dir.join("tests/cli");
    let mut expected: Vec<PathBuf> = (std::fs::read_dir(&cli_root).expect("tests/cli"))
        .map(|e| e.expect("tests/cli entry").path())
        .filter(|p| {
            matches!(
                p.extension().and_then(|e| e.to_str()),
                Some("json" | "check")
            ) && p.with_extension("weir").exists()
        })
        .collect();
    expected.sort();
    for p in expected {
        let name = format!("cli/{}", p.file_name().unwrap().to_string_lossy());
        let text = std::fs::read_to_string(&p).expect("read expected output");
        let src = std::fs::read_to_string(p.with_extension("weir")).expect("read its program");
        manifest_errs.extend(notation_errors(&name, &text, &src));
    }

    let mut ported_count = 0usize;
    let mut deferred_count = 0usize;
    let mut core_only_count = 0usize;
    for status in manifest.values() {
        match status {
            Status::Ported => ported_count += 1,
            Status::Deferred => deferred_count += 1,
            Status::CoreOnly => core_only_count += 1,
        }
    }

    let cases: Vec<SurfaceCase> = all_surface
        .into_iter()
        .filter(|c| sel.selects(&c.name))
        .collect();
    let counts = format!(
        "manifest: {ported_count} ported, {deferred_count} deferred, {core_only_count} core-only, {surface_only_count} surface-only"
    );
    finish(&sel, cases, manifest_errs, Some(counts), &surface_root)
}

/// The cases `sel` names exactly, in the listing's order: each read alone, with the Core W case
/// its header transcribes. A name that is no case, or whose header is wrong, selects nothing, as
/// when the suite-wide checks that would report it are not selected.
fn exact_cases(
    sel: &common::Selection,
    corpus_root: &Path,
    surface_root: &Path,
) -> Vec<SurfaceCase> {
    let names = sel.exactly().unwrap_or_default();
    let mut cases: Vec<SurfaceCase> = Vec::new();
    for name in names.iter().filter(|n| sel.selects(n)) {
        let Some(path) = common::case_file(surface_root, &["accept", "reject"], name, "weir")
        else {
            continue;
        };
        let Ok(src) = std::fs::read_to_string(&path) else {
            continue;
        };
        let stem = path.file_stem().unwrap().to_string_lossy().into_owned();
        let accept = name.starts_with("accept/");
        let first = src.lines().next().unwrap_or("");
        // The one Core W case a transcription names; `reject/` first, as the full scan's map
        // keeps the later of two cases of one name.
        let mut corpus_map = BTreeMap::new();
        if let Some(id) = first.strip_prefix("// surface ").map(str::trim)
            && let Some((src, accept)) =
                [("reject", false), ("accept", true)]
                    .into_iter()
                    .find_map(|(dir, accept)| {
                        let f = corpus_root.join(dir).join(format!("{id}.w"));
                        Some((std::fs::read_to_string(f).ok()?, accept))
                    })
        {
            let has_snippet = src.lines().any(|l| l.starts_with("//|"));
            corpus_map.insert(
                id.to_string(),
                CoreCase {
                    accept,
                    has_snippet,
                    src,
                },
            );
        }
        if let Ok(kind) = parse_surface_header(first, &stem, accept, &corpus_map) {
            cases.push(SurfaceCase {
                name: name.clone(),
                path,
                accept,
                kind,
            });
        }
    }
    cases.sort_by(|a, b| a.name.cmp(&b.name));
    cases.dedup_by(|a, b| a.name == b.name);
    cases
}

/// Lists or runs `cases`, and the suite-wide checks, whose findings are `manifest_errs`, when
/// selected; prints the manifest's `counts` when it was read, and the summary.
fn finish(
    sel: &common::Selection,
    cases: Vec<SurfaceCase>,
    mut manifest_errs: Vec<String>,
    counts: Option<String>,
    surface_root: &Path,
) -> ExitCode {
    // The suite-wide checks run as one more case, so a harness running cases one by one runs them
    // once.
    let names = sel.selects(MANIFEST).then_some(MANIFEST);
    if sel.listed(
        names
            .into_iter()
            .chain(cases.iter().map(|c| c.name.as_str())),
    ) {
        return ExitCode::SUCCESS;
    }
    if names.is_none() {
        manifest_errs.clear();
    }
    if cases.is_empty() && !sel.narrowed() {
        manifest_errs.push(format!("no surface cases in {}", surface_root.display()));
    }

    for e in &manifest_errs {
        println!("FAIL {e}");
    }
    // The suite-wide checks report like a case, so a driver running it alone sees it ran.
    if names.is_some() && manifest_errs.is_empty() {
        println!("ok   {MANIFEST}");
    }
    let bless = |c: &SurfaceCase| match c.accept {
        true => Ok(None),
        false => bless_case(c),
    };
    let (pass, fail) = common::run_cases(
        &cases,
        |c| &c.name,
        common::blessing().then_some(&bless),
        run_case,
    );
    let fail = fail + manifest_errs.len();

    println!();
    if let Some(counts) = counts {
        println!("{counts}");
    }
    println!("surface: {pass} passed, {fail} failed");
    if fail == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
