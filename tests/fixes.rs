//! The fixes of `--format json` (surface.md §12): over the surface reject corpus and the
//! surface accept cases that pin a warning, applying a machine-applicable fix removes its
//! diagnostic (its rule at its line) and adds no `S-` error; over both reject corpora, every
//! suggestion leaves the file parsing. The mutation pass runs this file (mutants/src/compile.rs
//! `TARGETS`); a fix's exact text is pinned in tests/cli.rs.

mod common;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use weir::Analysis;
use weir::diagnostics::{self, Code, Diagnostic, Fix, FixClass, Location, Scope};
use weir::package::FsLoader;
use weir::surface::SRule;

fn cases(dir: &str, ext: &str) -> Vec<PathBuf> {
    let files = common::case_files_ext(Path::new(env!("CARGO_MANIFEST_DIR")), dir, ext);
    assert!(!files.is_empty(), "no cases in {dir}");
    files
}

fn analyse(path: &Path, src: &str) -> Analysis {
    Analysis::load(
        &path.display().to_string(),
        src,
        &FsLoader,
        Default::default(),
    )
}

/// The byte offset of `line:col` (1-based, columns in chars) in `src`.
fn offset(src: &str, line: u32, col: u32) -> usize {
    let start: usize = src
        .split_inclusive('\n')
        .take(line as usize - 1)
        .map(str::len)
        .sum();
    let rest = &src[start..];
    start
        + rest
            .char_indices()
            .nth(col as usize - 1)
            .map_or(rest.len(), |(i, _)| i)
}

/// `src` (the file `path`) with `fix`'s edits applied, last first.
fn apply(path: &Path, src: &str, fix: &Fix) -> String {
    let mut edits: Vec<_> = fix.edits.iter().collect();
    edits.sort_by_key(|e| std::cmp::Reverse((e.location.line, e.location.col)));
    let mut out = src.to_string();
    for e in edits {
        let Location {
            file,
            line,
            col,
            end_line,
            end_col,
            ..
        } = &e.location;
        assert_eq!(
            Path::new(file),
            path,
            "{}: an edit outside the file",
            fix.title
        );
        let (lo, hi) = (offset(&out, *line, *col), offset(&out, *end_line, *end_col));
        out.replace_range(lo..hi, &e.new_text);
    }
    out
}

/// Where `line:col` of `src` lies in `fixed`, `src` with `fix`'s edits applied: at the start of
/// an edit replacing text around it, shifted by every edit wholly before that (an insertion at
/// it included). A fix inserting lines above a diagnostic it leaves must not hide it (decision
/// 12767).
fn moved(src: &str, fixed: &str, fix: &Fix, (line, col): (u32, u32)) -> (u32, u32) {
    let span = |e: &weir::diagnostics::TextEdit| {
        let l = &e.location;
        (
            offset(src, l.line, l.col),
            offset(src, l.end_line, l.end_col),
        )
    };
    let at = offset(src, line, col);
    let at = (fix.edits.iter().map(span))
        .find(|&(lo, hi)| lo < at && at < hi)
        .map_or(at, |(lo, _)| lo);
    let shift: isize = (fix.edits.iter())
        .map(|e| (span(e), e.new_text.len() as isize))
        .filter(|&((lo, hi), _)| hi < at || (hi == at && (lo < at || lo == hi)))
        .map(|((lo, hi), n)| n - (hi - lo) as isize)
        .sum();
    let head = &fixed[..((at as isize + shift) as usize).min(fixed.len())];
    let line = head.matches('\n').count() as u32 + 1;
    let col = head[head.rfind('\n').map_or(0, |i| i + 1)..]
        .chars()
        .count() as u32
        + 1;
    (line, col)
}

/// The `S-` errors of `ds` by rule, sorted: a fix that deletes a line (an unused `use`) moves
/// the lines of those after it, so they are compared by rule alone.
fn surface_errors(ds: &[Diagnostic]) -> Vec<Code> {
    let mut out: Vec<Code> = (ds.iter())
        .filter(|d| d.is_error() && matches!(d.code, Code::Surface(_)))
        .map(|d| d.code)
        .collect();
    out.sort_by_key(|c| c.name());
    out
}

/// Fixes applied and checked in one file: every fix, and the machine-applicable ones.
#[derive(Default)]
struct Applied {
    all: usize,
    machine: usize,
}

/// The words of `text` holding `__` that `src` does not: names elaboration made, which no
/// message, note or fix of a surface file shows.
fn internal_names<'t>(text: &'t str, src: &str) -> Vec<&'t str> {
    (text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
        .filter(|w| w.contains("__") && !src.contains(w))
        .collect()
}

/// Each fix of `path`, applied alone, leaves the file parsing; in a surface file, a
/// machine-applicable one also removes its diagnostic and adds no `S-` error, and no
/// diagnostic's text names what the author did not write (`internal_names`).
fn check_fixes(path: &Path) -> Result<Applied, String> {
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let surface = path.extension().is_some_and(|x| x == "weir");
    let ds = diagnostics::collect(&analyse(path, &src), Scope::Check);
    let before = surface_errors(&ds);
    let mut applied = Applied::default();
    for d in &ds {
        let notes = d.notes.iter().map(|n| n.message.as_str());
        let fixes = (d.fixes.iter()).flat_map(|f| {
            [f.title.as_str()]
                .into_iter()
                .chain(f.edits.iter().map(|e| e.new_text.as_str()))
        });
        for text in [d.message.as_str()].into_iter().chain(notes).chain(fixes) {
            let names = internal_names(text, &src);
            if surface && !names.is_empty() {
                return Err(format!("{} names {names:?}: {text}", d.code.name()));
            }
        }
        for fix in &d.fixes {
            let machine = surface && fix.class == FixClass::MachineApplicable;
            let scope = match machine {
                true => Scope::Check,
                false => Scope::Elaboration,
            };
            let fixed = apply(path, &src, fix);
            let after = diagnostics::collect(&analyse(path, &fixed), scope);
            let parse =
                |a: &&Diagnostic| matches!(a.code, Code::Parse | Code::Surface(SRule::Parse));
            if let Some(a) = after.iter().find(parse) {
                return Err(format!("`{}` does not parse: {}", fix.title, a.message));
            }
            applied.all += 1;
            if !machine {
                continue;
            }
            // Its own position, moved through the fix's edits: another diagnostic of its rule
            // may share its line (two unused binders of one `let`), and a fix inserting a line
            // above it moves it down. An `S-Cap`'s notes are its unit's other uses of the
            // capability, which its one fix answers too (surface.md §12): none is left at any.
            let uses = (d.code == Code::Surface(SRule::Cap))
                .then_some(&d.notes)
                .into_iter()
                .flatten()
                .map(|n| (n.location.line, n.location.col));
            let at: Vec<(u32, u32)> = std::iter::once((d.primary.line, d.primary.col))
                .chain(uses)
                .map(|p| moved(&src, &fixed, fix, p))
                .collect();
            if let Some(left) = (after.iter())
                .find(|a| a.code == d.code && at.contains(&(a.primary.line, a.primary.col)))
            {
                return Err(format!(
                    "`{}` leaves {} @{}",
                    fix.title,
                    d.code.name(),
                    left.primary.line
                ));
            }
            let mut left = before.clone();
            let new: Vec<Code> = (surface_errors(&after).into_iter())
                .filter(|e| match left.iter().position(|b| b == e) {
                    Some(i) => {
                        left.remove(i);
                        false
                    }
                    None => true,
                })
                .collect();
            if !new.is_empty() {
                return Err(format!("`{}` adds {new:?}", fix.title));
            }
            applied.machine += 1;
        }
    }
    Ok(applied)
}

#[test]
fn fixes_apply_cleanly() {
    let mut paths = cases("tests/surface/reject", "weir");
    paths.extend(cases("tests/corpus/reject", "w"));
    // An accepted program's fixes are its warnings'.
    let warns = |p: &PathBuf| std::fs::read_to_string(p).is_ok_and(|s| s.contains("//~ WARNING"));
    paths.extend(
        cases("tests/surface/accept", "weir")
            .into_iter()
            .filter(warns),
    );
    let results = common::par_map(&paths, |p| check_fixes(p));
    let mut total = Applied::default();
    let mut fails = Vec::new();
    for (p, r) in paths.iter().zip(results) {
        match r {
            Ok(a) => {
                total.all += a.all;
                total.machine += a.machine;
            }
            Err(e) => fails.push(format!("{}: {e}", p.display())),
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
    assert!(total.all > 0, "no reject case has a fix");
    assert!(
        total.machine > 0,
        "no surface reject case has a machine-applicable fix"
    );
}

/// The invariant of the `owned` suggestion (decision 12610): over both reject corpora, a
/// diagnostic suggesting `owned` on a type parameter is gone once that edit is applied, with
/// `owned` added to each parameter an R-TypeBound then demands, as an author following the
/// messages would: every (rule, line) the suggestion names counts that many fewer after.
#[test]
fn owned_suggestions_remove_what_they_name() {
    let mut paths = cases("tests/surface/reject", "weir");
    paths.extend(cases("tests/corpus/reject", "w"));
    let results = common::par_map(&paths, |p| check_owned(p));
    let mut named = 0;
    let mut fails = Vec::new();
    for (p, r) in paths.iter().zip(results) {
        match r {
            Ok(n) => named += n,
            Err(e) => fails.push(format!("{}: {e}", p.display())),
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
    assert!(named > 0, "no reject case suggests `owned`");
}

/// `check_owned`'s suggestions: `declare `T: owned`: no value of `T` holds a borrow`.
fn is_owned(f: &Fix) -> bool {
    f.title.starts_with("declare `") && f.title.contains("`: no value of `")
}

/// The diagnostics of case `path` that suggest `owned`, each edit applied with what it
/// demands in turn; how many diagnostics named it, or what one left. A diagnostic is gone
/// where its rule at its line, its rule with its words (less the cause) anywhere, and its
/// loan (the note where it is taken) all count it fewer: one report stands for every use of
/// an ended loan, so a report the edit only moves to another use is not gone.
fn check_owned(path: &Path) -> Result<usize, String> {
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let ds = diagnostics::collect(&analyse(path, &src), Scope::Check);
    let keys = |d: &Diagnostic| {
        let words = d.message.split("; a value of type parameter `").next();
        let mut out = vec![
            format!("{} at line {}", d.code.name(), d.primary.line),
            format!("{} `{}`", d.code.name(), words.unwrap_or_default()),
        ];
        out.extend(
            (d.notes.iter())
                .filter(|n| n.message == "the loan is taken here")
                .map(|n| format!("the loan taken at {}:{}", n.location.line, n.location.col)),
        );
        out
    };
    let at = |ds: &[Diagnostic]| {
        let mut out = std::collections::HashMap::<String, usize>::new();
        for d in ds.iter().filter(|d| d.is_error()) {
            for k in keys(d) {
                *out.entry(k).or_default() += 1;
            }
        }
        out
    };
    let before = at(&ds);
    // Per named diagnostic, its line and what it says holds the borrow (`holder`): a report the
    // edit leaves at that line naming the same holder is the same problem under another rule.
    type Group<'d> = (&'d Fix, Vec<String>, Vec<(u32, Holder)>, usize);
    let mut groups: Vec<Group> = Vec::new();
    for d in ds.iter().filter(|d| d.is_error()) {
        let Some(f) = d.fixes.iter().find(|f| is_owned(f)) else {
            continue;
        };
        let here = (d.primary.line, holder(&d.message));
        match groups.iter_mut().find(|(g, ..)| g.edits == f.edits) {
            Some((_, ks, ls, n)) => {
                ks.extend(keys(d));
                ls.push(here);
                *n += 1;
            }
            None => groups.push((f, keys(d), vec![here], 1)),
        }
    }
    let mut named = 0;
    for (fix, keys, lines, n) in groups {
        let mut fixed = apply(path, &src, fix);
        let mut demanded: Vec<String> = Vec::new();
        let after = loop {
            let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
            // A demand on a concrete type (`Mutex<Option<&P>>`, which the message tells to hand
            // a value holding none) has no declaration to bound: the edit stops there, and the
            // (rule, line) pairs it named are still counted below.
            let more: Vec<String> = (after.iter())
                .filter(|d| d.code.name() == "R-TypeBound")
                .filter_map(|d| {
                    let (p, rest) = d.message.strip_prefix('`')?.split_once('`')?;
                    (rest.starts_with(" may hold a borrow, which `")
                        && !rest.contains(": hand it a value that holds none"))
                    .then(|| p.to_string())
                })
                .filter(|p| !demanded.contains(p))
                .collect();
            if more.is_empty() || demanded.len() > 8 {
                break after;
            }
            for p in more {
                fixed =
                    declare_owned(&fixed, &p, path).ok_or(format!("no declaration of `{p}`"))?;
                demanded.push(p);
            }
        };
        for d in after.iter().filter(|d| d.is_error()) {
            let left = holder(&d.message);
            let same = (lines.iter()).any(|(l, h)| *l == d.primary.line && h.same(&left));
            if same {
                return Err(format!(
                    "`{}` leaves {} at line {}: {}",
                    fix.title,
                    d.code.name(),
                    d.primary.line,
                    d.message
                ));
            }
        }
        let after = at(&after);
        for k in &keys {
            let m = keys.iter().filter(|j| *j == k).count();
            let gone = before[k] - after.get(k).copied().unwrap_or(0).min(before[k]);
            if gone < m {
                return Err(format!("`{}` leaves {k}", fix.title));
            }
        }
        named += n;
    }
    Ok(named)
}

/// What a report says holds a borrow: the locals or parameters it names as holders (`t`
/// holds, `y` and `t` hold, `t` depends on, what parameter `p` points to, through parameter
/// `p`), and the storage borrowed (a borrow of `y`, the loan `&y`, borrows `y`).
#[derive(Debug)]
struct Holder {
    holders: BTreeSet<String>,
    origin: Option<String>,
}

impl Holder {
    /// The same holder; where `self` names none (a store into a `Mutex` a trait op hands out),
    /// the same storage borrowed.
    fn same(&self, o: &Holder) -> bool {
        match self.holders.is_empty() {
            false => !self.holders.is_disjoint(&o.holders),
            true => self.origin.is_some() && self.origin == o.origin,
        }
    }
}

fn holder(msg: &str) -> Holder {
    let msg = msg
        .split("; a value of type parameter `")
        .next()
        .unwrap_or(msg);
    let ticked = |s: &str| -> BTreeSet<String> {
        (s.split('`').skip(1).step_by(2))
            .map(str::to_string)
            .collect()
    };
    let after = |key: &str| {
        let (_, rest) = msg.split_once(key)?;
        Some(rest.split('`').next()?.trim_start_matches('&').to_string())
    };
    let mut holders = BTreeSet::new();
    if msg.starts_with('`') {
        let end = [" hold", " depends on"]
            .iter()
            .filter_map(|k| msg.find(k))
            .min();
        if let Some(end) = end.filter(|&e| !msg[..e].contains(" may ")) {
            holders = ticked(&msg[..end]);
        }
    }
    holders.extend(after("what parameter `"));
    holders.extend(after("through parameter `"));
    let origin = [
        "a borrow of `",
        "the shared loan `",
        "borrows `",
        "depends on `",
    ]
    .iter()
    .find_map(|k| after(k));
    Holder { holders, origin }
}

/// `src` with `owned` added to the first declaration of type parameter `p` (`<p`, `, p` before
/// `,`, `>` or `:`): after its bounds where it has some, `+ owned` in a surface program.
fn declare_owned(src: &str, p: &str, path: &Path) -> Option<String> {
    let surface = path.extension().is_some_and(|e| e == "weir");
    let at = [format!("<{p}"), format!(", {p}")]
        .iter()
        .find_map(|head| {
            src.match_indices(head.as_str())
                .map(|(i, _)| i + head.len())
                .find(|&i| src[i..].starts_with([',', '>', ':']))
        })?;
    if !src[at..].starts_with(':') {
        return Some(format!("{}: owned{}", &src[..at], &src[at..]));
    }
    let mut depth = 0usize;
    let end = at
        + (src[at..].char_indices()).find_map(|(i, c)| match c {
            '>' if src[at..][..i].ends_with('-') => None,
            '<' | '(' | '{' | '[' => {
                depth += 1;
                None
            }
            ')' | '}' | ']' => {
                depth = depth.saturating_sub(1);
                None
            }
            '>' if depth > 0 => {
                depth -= 1;
                None
            }
            ',' | '>' if depth == 0 => Some(i),
            _ => None,
        })?;
    let add = if surface { " + owned" } else { " owned" };
    Some(format!("{}{add}{}", &src[..end], &src[end..]))
}

/// A Core W old form of a limit (`bound L = …;`, a function's `with B`, a `fn` type's `env B`)
/// and a `within` left over after a result type ending in a `fn` type are each W-Parse with one
/// machine-applicable fix: applied, the file parses, holds the new form, and reports what the
/// program written in that form reports. `fixes_apply_cleanly` only requires a Core W fix to
/// leave the file parsing.
#[test]
fn core_w_old_form_fixes_remove_their_diagnostic() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/reject");
    let case = |n: &str| {
        let path = root.join(n);
        let src = std::fs::read_to_string(&path).expect("read case");
        (path, src)
    };
    // A function's `with B` over a result type ending in a `fn` type: the fix parenthesises it,
    // or the `within` it writes would be the result type's.
    let fn_result = (
        PathBuf::from("with-fn-result.w"),
        "limit nodiv = ground { halt };\nfn mk() -> fn() -> Int with nodiv { || -> Int { 1 } }\nfn main() -> Int { 0 }\n"
            .to_string(),
    );
    for ((path, src), written, rules) in [
        (case("R-old-bound-item.w"), "limit nodiv = ground", &[][..]),
        (
            case("R-old-fn-type-env.w"),
            "fn() -> Int within nodiv)",
            &[],
        ),
        (
            case("R-old-item-with-limit.w"),
            "-> Int within nodiv {",
            &[],
        ),
        (
            case("R-limit-item-leftover-within.w"),
            "-> (fn() -> Int within nodiv) within realtime {",
            &["R-Escape"],
        ),
        (fn_result, "-> (fn() -> Int) within nodiv {", &["R-Escape"]),
    ] {
        let ds = diagnostics::collect(&analyse(&path, &src), Scope::Check);
        let [d] = &ds[..] else {
            panic!("{}: not one diagnostic: {ds:?}", path.display())
        };
        assert_eq!(d.code, Code::Parse, "{}", path.display());
        let [fix] = &d.fixes[..] else {
            panic!("{}: not one fix: {:?}", path.display(), d.fixes)
        };
        assert_eq!(fix.class, FixClass::MachineApplicable, "{}", path.display());
        let fixed = apply(&path, &src, fix);
        assert!(fixed.contains(written), "{}: {fixed}", path.display());
        let after = diagnostics::collect(&analyse(&path, &fixed), Scope::Check);
        let got: Vec<&str> = (after.iter())
            .filter(|a| a.is_error())
            .map(|a| a.code.name())
            .collect();
        assert_eq!(got, rules, "{}: {fixed}", path.display());
    }
}

/// A borrow of an array where a view of its elements is expected (a call's `&Slice u8` or
/// `&mut Slice u8` parameter, `event`'s operand) and a call of a retired byte built-in
/// (`bytes_new`, `slice_bytes`) are each one error with one machine-applicable Core W fix,
/// `array_view`/`array_view_mut` of the borrow or the built-in's rewrite (decision 14974);
/// applied, the program checks. An `&` borrow where an `&mut` view is expected has no view to
/// suggest.
#[test]
fn array_view_and_retired_byte_fixes_make_the_program_check() {
    let path = PathBuf::from("views.w");
    let src = "fn len(s: &Slice u8) -> usize { bytes_len(s) }
fn put(s: &mut Slice u8) -> Unit { () }
fn via(r: &mut Array[4] u8) -> usize { len(r) }
fn main() -> usize {
    let b: Array[4] u8 = array_repeat(0u8, 4usize);
    let n = len(&b);
    let m = len(&mut b);
    put(&mut b);
    event(&b);
    event(&mut b);
    let c = bytes_new(4usize);
    let d = slice_bytes(array_view(&c));
    n +% m +% bytes_len(d) +% via(&mut b)
}
";
    let want = [
        (3, "W-Type", "array_view(&*r)"),
        (6, "W-Type", "array_view(&b)"),
        (7, "W-Type", "array_view(&b)"),
        (8, "W-Type", "array_view_mut(&mut b)"),
        (9, "W-Type", "array_view(&b)"),
        (10, "W-Type", "array_view(&b)"),
        (11, "W-Name", "array_repeat(0u8, 4usize)"),
        (12, "W-Name", "array_view(&c)"),
    ];
    let ds = diagnostics::collect(&analyse(&path, src), Scope::Check);
    let mut got: Vec<(u32, &str, &str)> = (ds.iter().filter(|d| d.is_error()))
        .map(|d| {
            let [fix] = &d.fixes[..] else {
                panic!("not one fix: {d:?}")
            };
            assert_eq!(fix.class, FixClass::MachineApplicable, "{d:?}");
            let [edit] = &fix.edits[..] else {
                panic!("not one edit: {d:?}")
            };
            (d.primary.line, d.code.name(), edit.new_text.as_str())
        })
        .collect();
    got.sort();
    assert_eq!(got, want);
    // Each fix edits its own line: applied last line first, none moves another.
    let mut errors: Vec<&Diagnostic> = ds.iter().filter(|d| d.is_error()).collect();
    errors.sort_by_key(|d| std::cmp::Reverse(d.primary.line));
    let mut fixed = src.to_string();
    for d in errors {
        fixed = apply(&path, &fixed, &d.fixes[0]);
    }
    let after = diagnostics::collect(&analyse(&path, &fixed), Scope::Check);
    assert!(after.iter().all(|a| !a.is_error()), "{after:?}\n{fixed}");

    let shared = "fn put(s: &mut Slice u8) -> Unit { () }
fn main() -> Unit { let b: Array[4] u8 = array_repeat(0u8, 4usize); put(&b) }
";
    let ds = diagnostics::collect(&analyse(&path, shared), Scope::Check);
    let [d] = &ds[..] else {
        panic!("not one diagnostic: {ds:?}")
    };
    assert_eq!(d.code.name(), "W-Type");
    assert!(d.fixes.is_empty(), "{d:?}");
}

/// A surface fix writing `within` keeps what the program meant where the slot it writes into is
/// not the type's own: an old `env B` on a `fn` type with no row, followed by the enclosing
/// type's `with Tick`, and a limit in the row of a closure literal's `fn` return type, whose slot
/// is closed. Each fix parenthesises the type; applied, the program checks and elaborates with
/// `Tick` on the enclosing type (as the base binary elaborated the old form) and the limit on the
/// returned type, not on the closure's body.
#[test]
fn surface_limit_fixes_keep_the_enclosing_meaning() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/surface/reject");
    for (name, written, elaborated) in [
        (
            "R-old-fn-type-env-before-a-row.weir",
            "fn() -> (fn() -> Int within nodiv) with Tick)",
            "fn take(_p: fn[Tick: Tick]() -> fn() -> Int within nodiv) -> Int",
        ),
        (
            "R-limit-in-closure-return-row.weir",
            "|_x| -> (fn() -> Int within nodiv) {",
            "|_x: Int| -> fn() -> Int within nodiv { || -> Int { 1 } }",
        ),
    ] {
        let path = root.join(name);
        let src = std::fs::read_to_string(&path).expect("read case");
        let ds = diagnostics::collect(&analyse(&path, &src), Scope::Check);
        let [d] = &ds[..] else {
            panic!("{name}: not one diagnostic: {ds:?}")
        };
        let [fix] = &d.fixes[..] else {
            panic!("{name}: not one fix: {:?}", d.fixes)
        };
        assert_eq!(fix.class, FixClass::MachineApplicable, "{name}");
        let fixed = apply(&path, &src, fix);
        assert!(fixed.contains(written), "{name}: {fixed}");
        let an = analyse(&path, &fixed);
        let after = diagnostics::collect(&an, Scope::Check);
        assert!(!after.iter().any(Diagnostic::is_error), "{name}: {after:?}");
        let text = weir::print::program(an.program().expect("checked"));
        assert!(text.contains(elaborated), "{name}: {text}");
    }
}

/// R-Bound's declare for a wildcard row narrowing (open names, some ground atoms) writes it in
/// bound words, `row {names any ground {halt}}` (decision 5780): applied, the program parses, and
/// with an allocator inside the bound supplied, it checks.
#[test]
fn wildcard_row_bound_fix_applies() {
    let path = Path::new("wildcard-row.w");
    let src = "use std::alloc::{FixedBuffer};
struct V: forget { x: Int }
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
pub fn relay[
    al: Alloc
](acc: &mut Int) -> Unit {
    render(acc, |x: Int| -> Int { let b = new[al] V { x: x }; let r = b.x; forget b; r })
}
fn main[p: Process]() -> Int { let a: Int = 1; let buf = array_repeat(0u8, 64); with fb = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { relay[fb](&mut a) }; a }
";
    let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
    let [d] = ds.as_slice() else {
        panic!("{:?}", ds.iter().map(|d| &d.message).collect::<Vec<_>>())
    };
    assert_eq!(
        (d.code.name(), d.primary.line),
        ("R-Bound", 5),
        "{}",
        d.message
    );
    let [fix] = d.fixes.as_slice() else {
        panic!("{}: no single fix", d.message)
    };
    assert_eq!(
        fix.edits
            .iter()
            .map(|e| e.new_text.as_str())
            .collect::<Vec<_>>(),
        ["al: Alloc terminates row {names any ground {halt}}"]
    );
    let fixed = apply(path, src, fix);
    let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
    assert!(
        after.is_empty(),
        "{fixed}\n{:?}",
        after.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
}

/// R-Loan where the borrow in question is a type parameter's stand-in (`Diag::owned_bound`):
/// each diagnostic says what it refused, then that `T` is not `owned`, and suggests it, a
/// suggestion since it narrows what callers may pass; applied, the program checks (the agent
/// benchmark's `stored-borrow.weir`, r8900, tests/surface/reject/R-surface-generic-stored-borrow.weir).
#[test]
fn owned_bound_fix_applies() {
    let path = Path::new("stored-borrow.weir");
    let src = "use std::buf::{Buf};
struct Tree<T> { label: T, kids: Buf<Tree<T>> }
impl<T> Tree<T> {
    fn reroot(&mut self, c: Tree<T>) with Alloc {
        let old = replace(self, c);
        self.kids.push(old);
    }
}
fn main() -> usize with Alloc {
    let t = Tree { label: 1, kids: Buf::new() };
    t.reroot(Tree { label: 2, kids: Buf::new() });
    let n = t.kids.len();
    destroy t;
    n
}
";
    let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
    assert_eq!(
        ds.len(),
        2,
        "{:?}",
        ds.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    for d in &ds {
        assert_eq!(d.code.name(), "R-Loan", "{}", d.message);
        let (refused, cause) = d
            .message
            .rsplit_once("; ")
            .expect("a cause after the refusal");
        assert!(!refused.contains("owned"), "{}", d.message);
        assert!(
            cause.starts_with("a value of type parameter `T` counts as holding a borrow"),
            "{}",
            d.message
        );
        let [fix] = d.fixes.as_slice() else {
            panic!("{}: no single fix", d.message)
        };
        assert_eq!(fix.class, FixClass::Suggestion);
        let fixed = apply(path, src, fix);
        assert!(fixed.contains("impl<T: owned> Tree<T>"), "{fixed}");
        let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
        assert!(
            after.is_empty(),
            "{fixed}\n{:?}",
            after.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
    }
}

/// R-Escape and R-ShapeStable over a shape a type parameter's values may reach: each report of
/// `rule` suggests the parameter's `owned`, and the program checks once it is applied (the agent
/// benchmark's doubly-linked-list-t1 and -t2, r10817: `payload-iter.weir`, `shape-store.weir`).
#[test]
fn shape_reports_suggest_owned() {
    let iter = "use std::buf::{Buf};
use std::iter::{Iterator};
struct Node<T> { val: T, next: Option<usize> }
struct Iter<T>: forget { nodes: &Buf<Node<T>>, cur: Option<usize> }
impl<T> Iterator for Iter<T> {
    type Item = &T;
    fn next(&mut self) -> Option<&T> {
        let nodes = self.nodes;
        let Some(i) = self.cur else { return None };
        if i < nodes.len() {
            let v = &nodes[i].val;
            self.cur = nodes[i].next;
            Some(v)
        } else {
            self.cur = None;
            None
        }
    }
}
fn main() -> Int with Alloc, Panic {
    let ns: Buf<Node<Int>> = Buf::new();
    ns.push(Node { val: 2, next: None });
    let t = 0;
    for v in (Iter { nodes: &ns, cur: Some(0) }) { t += *v };
    destroy ns;
    t
}
";
    let slab = "use std::buf::{Buf};
struct Slot<T> { val: Option<T>, next: Option<usize> }
struct Slab<T> { slots: Buf<Slot<T>>, free: Option<usize> }
impl<T: drops {Alloc}> Slab<T> {
    fn alloc(&mut self, val: T) -> usize with Alloc, Panic {
        match self.free {
            Some(i) => {
                let s = &mut self.slots[i];
                let rest = s.next;
                replace(&mut s.val, Some(val));
                self.free = rest;
                i
            },
            None => {
                self.slots.push(Slot { val: Some(val), next: None });
                self.slots.len() - 1
            },
        }
    }
}
fn main() -> usize with Alloc, Panic {
    let s: Slab<Int> = Slab { slots: Buf::new(), free: None };
    let i = s.alloc(3);
    destroy s;
    i
}
";
    let cases = [
        (iter, "R-Escape", 1, "impl<T: owned> Iterator"),
        (
            slab,
            "R-ShapeStable",
            2,
            "impl<T: drops {Alloc} + owned> Slab<T>",
        ),
    ];
    for (src, rule, n, bound) in cases {
        let path = Path::new("shape.weir");
        let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
        let reports: Vec<&Diagnostic> = ds.iter().filter(|d| d.code.name() == rule).collect();
        assert_eq!(reports.len(), n, "{rule}: {ds:?}");
        for d in reports {
            let [fix] = d.fixes.as_slice() else {
                panic!("{}: no single fix", d.message)
            };
            assert_eq!(fix.class, FixClass::Suggestion);
            let fixed = apply(path, src, fix);
            assert!(fixed.contains(bound), "{fixed}");
            let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
            assert!(after.is_empty(), "{fixed}\n{after:?}");
        }
    }
}

/// `x.len()` naming only `ExactSizeIterator::len`, which the receiver's type does not implement,
/// says so (S-Cap, at the call) and suggests what has a `len` there: `String`'s `byte_len`, the
/// byte view's built-in one dereference into a `&&[u8]` binder; applied, the program is left
/// with no `S-` error (the agent benchmark's simple-linked-list-t2 and ocr-numbers-t1, r10817:
/// `len-cap.weir`, `len-cap-ref.weir`).
#[test]
fn trait_only_method_names_what_the_receiver_has() {
    let string = "use std::string::{String};
fn main() -> usize with Alloc {
    let s = String::new();
    s.push_str(\"ab\");
    let n = s.len();
    destroy s;
    n
}
";
    let rows = "use std::buf::{Buf};
fn main() -> usize with Alloc {
    let rows: Buf<&[u8]> = Buf::new();
    rows.push(b\"abc\");
    let n: usize = 0;
    for row in &rows {
        n +%= row.len();
    }
    destroy rows;
    n
}
";
    let cases = [
        (string, "`String` does not implement", "s.byte_len()"),
        (rows, "`&[u8]` does not implement", "(*row).len()"),
    ];
    for (src, says, written) in cases {
        let path = Path::new("len.weir");
        let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
        let [d] = ds.as_slice() else { panic!("{ds:?}") };
        assert_eq!(d.code.name(), "S-Cap");
        let trait_only = "`len` here is trait `ExactSizeIterator`'s method, which ";
        assert!(
            d.message.contains(&format!("{trait_only}{says}")),
            "{}",
            d.message
        );
        let [fix] = d.fixes.as_slice() else {
            panic!("{}: no single fix", d.message)
        };
        assert_eq!(fix.class, FixClass::Suggestion);
        let fixed = apply(path, src, fix);
        assert!(fixed.contains(written), "{fixed}");
        let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
        assert!(after.is_empty(), "{fixed}\n{after:?}");
    }
    // A type parameter's receiver may yet be bound by the trait: the message stays as it was.
    let generic = "fn f<T>(x: &T) -> usize { x.len() }\nfn main() -> usize { 0 }\n";
    let ds = diagnostics::collect(&analyse(Path::new("t.weir"), generic), Scope::Check);
    let [d] = ds.as_slice() else { panic!("{ds:?}") };
    assert_eq!(
        (d.code.name(), d.message.as_str(), d.fixes.len()),
        (
            "S-Cap",
            "no `std::iter::ExactSizeIterator<T>` capability in scope",
            0
        )
    );
}

/// S-Cap at a trait's receiverless method given an unsuffixed literal (`Duration::from(1000)`)
/// keeps its message and suggests the suffix the one impl takes; applied, the program checks
/// (r10817 DocsGaps' `m_duration.weir`, backlog L36 item 18).
#[test]
fn untyped_literal_at_a_trait_method_suggests_its_suffix() {
    let path = Path::new("duration.weir");
    let src = "trait From<S> { fn from(s: S) -> Self; }
struct Duration: copy { ns: u64 }
impl From<u64> for Duration { fn from(s: u64) -> Duration { Duration { ns: s } } }
fn main() -> u64 { let d = Duration::from(1000); d.ns }
";
    let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
    let [d] = ds.as_slice() else { panic!("{ds:?}") };
    assert_eq!(
        (d.code.name(), d.message.as_str()),
        ("S-Cap", "no `From<Duration, _>` capability in scope")
    );
    let [fix] = d.fixes.as_slice() else {
        panic!("{}: no single fix", d.message)
    };
    assert_eq!(
        (fix.class, fix.title.as_str()),
        (
            FixClass::Suggestion,
            "the literal `1000` has no type here: suffix it, `1000u64`"
        )
    );
    let fixed = apply(path, src, fix);
    assert!(fixed.contains("Duration::from(1000u64)"), "{fixed}");
    let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
    assert!(after.is_empty(), "{fixed}\n{after:?}");
}

/// "unknown function `Var`" where a struct `Var` hides the bare constructor of an enum's
/// variant `Var` names both and suggests `Expr::Var`; applied, the program checks (r10817
/// DocsGaps' `p_struct_variant3.weir`, backlog L36 item 19). With a second enum holding a `Var`,
/// no one variant is meant: the plain message.
#[test]
fn struct_hiding_a_variant_names_both() {
    let path = Path::new("expr.weir");
    let src = "struct Var { val: Int }
enum Expr: copy { Var(Int), Lit(Int) }
fn ev(e: Expr) -> Int { match e { Expr::Var(l) => l, Lit(n) => n } }
fn main() -> Int { ev(Var(1)) }
";
    let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
    let [d] = ds.as_slice() else { panic!("{ds:?}") };
    assert_eq!(
        (d.code.name(), d.message.as_str()),
        (
            "S-Name",
            "unknown function `Var`: struct `Var` hides the variant of `Expr` written `Expr::Var`"
        )
    );
    let [fix] = d.fixes.as_slice() else {
        panic!("{}: no single fix", d.message)
    };
    assert_eq!(fix.class, FixClass::Suggestion);
    let fixed = apply(path, src, fix);
    assert!(fixed.contains("ev(Expr::Var(1))"), "{fixed}");
    let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
    assert!(
        !after.iter().any(Diagnostic::is_error),
        "{fixed}\n{after:?}"
    );
    let two = src.replace("fn ev", "enum Term: copy { Var(Int) }\nfn ev");
    let ds = diagnostics::collect(&analyse(path, &two), Scope::Check);
    let [d] = ds.as_slice() else { panic!("{ds:?}") };
    assert_eq!(
        (d.message.as_str(), d.fixes.len()),
        ("unknown function `Var`", 0)
    );
}

/// The review of this round's suggestions (r11349): where one is offered, it is the one that
/// makes the program check. Each program's diagnostics carry one fix among them, and applying it
/// leaves no error: a literal suffix where an impl exists, the `owned` of the parameter a
/// two-parameter slab's stored value names, an enum imported under an alias, and a view's
/// built-in through a `Box` and through a field.
#[test]
fn review_suggestions_make_the_program_check() {
    let cases = [
        "trait Scale<S> { fn scale(&self, s: S) -> Self; }
struct D: copy { v: u64 }
impl Scale<u32> for D { fn scale(&self, _s: u32) -> D { D { v: 0 } } }
fn main() -> u64 { let d = D { v: 1 }; let e = d.scale(3); e.v }
",
        "use std::buf::{Buf};
struct Slot<T> { val: Option<T>, next: Option<usize> }
struct Slab<K, T> { key: K, slots: Buf<Slot<T>>, free: Option<usize> }
impl<K, T: drops {Alloc}> Slab<K, T> {
    fn alloc(&mut self, val: T) -> usize with Alloc, Panic {
        match self.free {
            Some(i) => {
                let s = &mut self.slots[i];
                let rest = s.next;
                replace(&mut s.val, Some(val));
                self.free = rest;
                i
            },
            None => {
                self.slots.push(Slot { val: Some(val), next: None });
                self.slots.len() - 1
            },
        }
    }
}
fn main() -> usize with Alloc, Panic {
    let s: Slab<Int, Int> = Slab { key: 0, slots: Buf::new(), free: None };
    let i = s.alloc(3);
    destroy s;
    i
}
",
        "use std::btree::{Bound as B};
struct Included: copy { n: Int }
fn lo(b: B<Int>) -> Int { match b { B::Included(n) => n, _ => 0 } }
fn main() -> Int { lo(Included(1)) }
",
        "fn main() -> usize with Alloc {
    let s: &[u8] = b\"abc\";
    let b = Box::new(&s);
    b.len()
}
",
        "fn main() -> usize with Alloc {
    let s: &[u8] = b\"abc\";
    let b = Box::new(Box::new(&s));
    b.len()
}
",
        "struct S: forget { b: & &[u8] }
fn f(s: &S) -> usize { s.b.len() }
fn main() -> usize { 0 }
",
    ];
    for src in cases {
        let path = Path::new("review.weir");
        let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
        let fixes: Vec<&Fix> = ds.iter().flat_map(|d| &d.fixes).collect();
        let [fix] = fixes.as_slice() else {
            panic!("{src}\n{ds:?}")
        };
        let fixed = apply(path, src, fix);
        let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
        assert!(
            !after.iter().any(Diagnostic::is_error),
            "{fixed}\n{after:?}"
        );
    }
}

/// R-OverflowFact whose message names `Panic` in the row offers S-Cap's fix that adds it to the
/// row of the function the trap is in: a suggestion, the message naming other remedies too.
/// Applied to round r11349's review case, a plain sum loop, the program checks.
#[test]
fn overflow_fact_panic_row_fix_applies() {
    let path = Path::new("sum.weir");
    let src = "fn sum(xs: &[Int]) -> Int {
    let total = 0;
    for x in xs {
        total = total + *x;
    }
    total
}

fn main() -> Int with Panic {
    let v = [1, 2, 3];
    sum(&v) + 1
}
";
    let ds = diagnostics::collect(&analyse(path, src), Scope::Check);
    let [d] = ds.as_slice() else {
        panic!("{:?}", ds.iter().map(|d| &d.message).collect::<Vec<_>>())
    };
    assert_eq!((d.code.name(), d.primary.line), ("R-OverflowFact", 4));
    let [fix] = d.fixes.as_slice() else {
        panic!("{}: no single fix", d.message)
    };
    assert_eq!(
        (fix.class, fix.title.as_str()),
        (FixClass::Suggestion, "add `Panic` to the row of `sum`")
    );
    let fixed = apply(path, src, fix);
    assert!(
        fixed.starts_with("fn sum(xs: &[Int]) -> Int with Panic {\n"),
        "{fixed}"
    );
    let after = diagnostics::collect(&analyse(path, &fixed), Scope::Check);
    assert!(
        after.is_empty(),
        "{fixed}\n{:?}",
        after.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
}
