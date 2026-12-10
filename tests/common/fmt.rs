//! `weir fmt`'s invariants (surface.md §14), shared by `tests/fmt.rs`, `tests/fmt_widths.rs`
//! and the AFL text target: idempotent, no token changed but a list's trailing comma, every
//! comment kept in order, and the meaning (the elaborated Core W, the verdict and the rules
//! reported) preserved; and the repository's `.weir` files they hold over.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use weir::Analysis;
use weir::print;
use weir::surface::Loader;
use weir::surface::format::{diff, format, format_width};
use weir::surface::lex::{Sym, TokenKind, lex};
use weir::syntax::FileId;

/// The non-trivia tokens, without the commas a list may drop or add before its closer (or, in a
/// row, before the body's `{`), and the comments, each with trailing whitespace removed.
fn tokens_and_comments(src: &str) -> (Vec<String>, Vec<String>) {
    let (toks, _) = lex(FileId::ENTRY, src);
    let mut out: Vec<String> = Vec::new();
    let mut comments = Vec::new();
    for t in &toks {
        if t.is_trivia() {
            if t.text(src).starts_with("//") {
                comments.push(t.text(src).trim_end().to_string());
            }
            continue;
        }
        if matches!(
            t.kind,
            TokenKind::Sym(
                Sym::RParen
                    | Sym::RBracket
                    | Sym::RBrace
                    | Sym::Gt
                    | Sym::Pipe
                    | Sym::LBrace
                    | Sym::Semi
            )
        ) && out.last().is_some_and(|l| l == ",")
        {
            out.pop();
        }
        out.push(t.text(src).to_string());
    }
    (out, comments)
}

/// What `weir elaborate` prints of an analysis (positions are not printed), or its surface
/// errors' rules.
fn elaborated(an: &Analysis) -> Result<String, Vec<String>> {
    match an.program() {
        Ok(prog) => Ok(print::program(prog)),
        Err(weir::Failure::Surface(es)) => Err(es.iter().map(|e| e.rule.to_string()).collect()),
        Err(weir::Failure::Parse(e)) => Err(vec![format!("core parse: {}", e.msg)]),
    }
}

/// What formatting must preserve: the elaborated Core W, or the surface errors; and the rules
/// reported, with multiplicity.
fn meaning(
    path: &str,
    src: &str,
    loader: &dyn Loader,
) -> (Result<String, Vec<String>>, BTreeMap<String, usize>) {
    let an = Analysis::new_surface(path, src, loader);
    let core = elaborated(&an);
    let mut rules = BTreeMap::new();
    if core.is_ok() {
        for d in &an.report().expect("parsed").diags {
            *rules.entry(d.rule.to_string()).or_insert(0) += 1;
        }
    }
    (core, rules)
}

/// Why laying `src`, the surface file at `path`, out at each of `widths` columns changes more
/// than its layout, if it does; nothing to say when it does not parse. At each width `w`, where
/// a narrow one breaks nearly every list, row, chain and block: `x = fmt_w(src)` is `fmt_w`'s
/// fixed point, has `src`'s tokens (trailing commas aside), comments and `weir elaborate`
/// output, and so has `fmt(x)`, which is `fmt`'s fixed point.
pub fn relaid_breaks(
    path: &str,
    src: &str,
    loader: &dyn Loader,
    widths: &[usize],
) -> Result<(), String> {
    if format(src).is_err() {
        return Ok(());
    }
    let want = elaborated(&Analysis::new_surface(path, src, loader));
    let toks = tokens_and_comments(src);
    for &w in widths {
        let x = format_width(src, w).expect("parsed once");
        let again = format_width(&x, w)
            .map_err(|e| format!("at width {w}: the text does not parse: {e:?}\n{x}"))?;
        if let Some(d) = diff("relaid", "relaid again", &x, &again) {
            return Err(format!("at width {w}: not idempotent:\n{d}"));
        }
        if tokens_and_comments(&x) != toks {
            return Err(format!("at width {w}: tokens or comments changed:\n{x}"));
        }
        if x != src && elaborated(&Analysis::new_surface(path, &x, loader)) != want {
            return Err(format!("at width {w}: meaning changed:\n{x}"));
        }
        let y = format(&x).expect("parsed above");
        let again = format(&y).map_err(|e| {
            format!("at width {w}, reformatted: the text does not parse: {e:?}\n{y}")
        })?;
        if let Some(d) = diff("reformatted", "reformatted again", &y, &again) {
            return Err(format!("at width {w}, reformatted: not idempotent:\n{d}"));
        }
        if y != x && y != src && elaborated(&Analysis::new_surface(path, &y, loader)) != want {
            return Err(format!("at width {w}, reformatted: meaning changed:\n{y}"));
        }
    }
    Ok(())
}

/// Why formatting `src`, the surface file at `path` loading modules through `loader`, breaks an
/// invariant, if it does; `Ok(Some(true))` when it is canonical, `Ok(None)` when it does not
/// parse.
pub fn breaks(path: &str, src: &str, loader: &dyn Loader) -> Result<Option<bool>, String> {
    let Ok(out) = format(src) else {
        return Ok(None);
    };
    let again = format(&out).map_err(|e| format!("formatted text does not parse: {e:?}\n{out}"))?;
    if let Some(d) = diff("formatted", "reformatted", &out, &again) {
        return Err(format!("not idempotent:\n{d}"));
    }
    if out == src {
        return Ok(Some(true));
    }
    let (t1, c1) = tokens_and_comments(src);
    let (t2, c2) = tokens_and_comments(&out);
    if t1 != t2 {
        let i = t1.iter().zip(&t2).take_while(|(a, b)| a == b).count();
        return Err(format!(
            "token sequence changed at token {i}: {:?} vs {:?}\n{out}",
            t1.get(i),
            t2.get(i)
        ));
    }
    if c1 != c2 {
        return Err(format!("comments changed:\n{c1:#?}\nvs\n{c2:#?}\n{out}"));
    }
    if meaning(path, src, loader) != meaning(path, &out, loader) {
        return Err(format!("meaning changed:\n{out}"));
    }
    Ok(Some(false))
}

/// Every `.weir` file under `dir`, skipping hidden directories, `target/`, `node_modules/` and
/// the paths in `ignored`.
fn weir_files(dir: &Path, ignored: &[PathBuf], out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd {
        let p = e.expect("dir entry").path();
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        if ignored.contains(&p) {
            continue;
        }
        if p.is_dir() {
            if !(name.starts_with('.') || name == "target" || name == "node_modules") {
                weir_files(&p, ignored, out);
            }
        } else if p.extension().is_some_and(|x| x == "weir") {
            out.push(p);
        }
    }
}

/// The paths under `root` git ignores and does not track, a wholly ignored directory as one
/// path: build output, such as the copies of `examples/` `just playground` makes under
/// playground/web/play/. git never lists a tracked path here, even one an ignore pattern
/// matches, so skipping these hides no file the repository holds or a commit could add. Outside
/// a repository (the mutation driver's copy of the tree, made of git's files only) none.
fn git_ignored(root: &Path) -> Vec<PathBuf> {
    let out = std::process::Command::new("git")
        .current_dir(root)
        .args([
            "ls-files",
            "-z",
            "--others",
            "--ignored",
            "--exclude-standard",
            "--directory",
        ])
        .output();
    match out {
        Ok(o) if o.status.success() => (o.stdout.split(|&b| b == 0))
            .filter(|p| !p.is_empty())
            .map(|p| root.join(String::from_utf8_lossy(p).as_ref()))
            .collect(),
        _ => Vec::new(),
    }
}

/// Every `.weir` file of the repository at `root`, sorted: the ones git tracks or could track
/// (`git_ignored`), hidden directories, `target/` and `node_modules/` aside.
pub fn repository_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    weir_files(root, &git_ignored(root), &mut files);
    files.sort();
    files
}
