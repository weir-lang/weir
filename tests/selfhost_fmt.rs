//! The self-hosted surface reader and formatter (`selfhost/surface/`, docs/research/selfhost.md)
//! against the Rust ones, over every `.weir` file git tracks, case-parallel (`common::par_map`):
//! the same tokens, the same lossless tree and the same errors, a file that does not parse
//! included, and the same layout.
//!
//! No landing runs it, as none runs tests/selfhost.rs (`test = false` in Cargo.toml): syntax the
//! Rust reader gains is a finding of `just background` until the Weir one has it, whose report
//! quotes the `DRIFT <file>: <first difference>` lines.
//!
//! The oracle is `weir::surface::read`. Both readers print a file alike: `error <lo> <hi> <message>`
//! for each error, `<kind> <lo> <hi>` for each token the lexer makes, then the tree in preorder,
//! `<depth> <kind> <lo> <hi>` for each node and `<depth> . <kind> <lo> <hi>` for each token, a
//! node's line going on with what `weir fmt` asks the tree of it (`put_node`).

mod common;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use common::{Rng, Scratch, par_map};
use weir::cli::{self, FmtMode};
use weir::diagnostics::Layout;
use weir::surface::read::cst::{Child, Node, SyntaxKind};
use weir::surface::read::format::format_width;
use weir::surface::read::lex::{Piece, Sym, Token, TokenKind, lex};
use weir::surface::read::parse::parse;
use weir::syntax::FileId;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// Every tracked `.weir` file, relative to the repository root.
fn weir_files() -> Vec<PathBuf> {
    let out = Command::new("git")
        .current_dir(root())
        .args(["ls-files", "-z", "*.weir"])
        .output()
        .expect("run git ls-files");
    assert!(out.status.success(), "git ls-files: {out:?}");
    let names = String::from_utf8(out.stdout).expect("UTF-8 paths");
    let files: Vec<PathBuf> = names.split_terminator('\0').map(PathBuf::from).collect();
    assert!(files.len() > 3000, "only {} .weir files", files.len());
    files
}

/// `weir build -O selfhost/<main>.weir` into `dir`, the executable's path.
fn build_native(dir: &Scratch, main: &str) -> PathBuf {
    let exe = dir.join(main.replace('/', "-"));
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(["build", "-O", &format!("selfhost/{main}.weir"), "-o"])
        .arg(&exe)
        .output()
        .expect("run weir build");
    assert!(
        out.status.success(),
        "weir build -O selfhost/{main}.weir failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    exe
}

fn put_token(out: &mut String, t: &Token) {
    let kind = match t.kind {
        TokenKind::Doc(k) => format!("Doc {k:?}"),
        TokenKind::Int(_, Some(ty)) => format!("Int {}", ty.name()),
        TokenKind::Int(_, None) => "Int".to_string(),
        TokenKind::Float(Some(ty)) => format!("Float {}", ty.name()),
        TokenKind::Float(None) => "Float".to_string(),
        TokenKind::Char(_) => "Char".to_string(),
        TokenKind::Interp(p) => format!("Interp {p:?}"),
        TokenKind::Sym(s) => format!("Sym {s:?}"),
        k => format!("{k:?}"),
    };
    writeln!(out, "{kind} {} {}", t.lo, t.hi).expect("write to a String");
}

/// The first (or `last`) token under `n` that is neither trivia nor the end of the file, and the
/// kind of the node holding it.
fn edge(n: &Node, last: bool) -> Option<(u32, SyntaxKind)> {
    let pick = |c: &Child| match c {
        Child::Node(m) => edge(m, last),
        Child::Token(t) if t.is_trivia() || t.kind == TokenKind::Eof => None,
        Child::Token(t) => Some((t.lo, n.kind)),
    };
    match last {
        false => n.children.iter().find_map(pick),
        true => n.children.iter().rev().find_map(pick),
    }
}

/// The line of `n`, ending in how many child nodes, children but trivia and doc comment lines it
/// has, its first and last token, each with its holder, and which attribute it is; then its
/// children's lines.
fn put_node(out: &mut String, n: &Node, depth: usize, src: &str) {
    let (nodes, tokens) = (n.child_nodes().count(), n.tokens().count());
    let docs = n.doc_tokens().count();
    write!(
        out,
        "{depth} {:?} {} {} {nodes} {} {docs}",
        n.kind,
        n.lo,
        n.hi,
        nodes + tokens
    )
    .expect("write to a String");
    for (lo, by) in [edge(n, false), edge(n, true)].into_iter().flatten() {
        write!(out, " {lo} {by:?}").expect("write to a String");
    }
    if n.kind == SyntaxKind::ItemAttr
        && let Some(name) = n.tokens().nth(2)
    {
        write!(out, " {}", name.text(src)).expect("write to a String");
    }
    out.push('\n');
    for c in &n.children {
        match c {
            Child::Node(m) => put_node(out, m, depth + 1, src),
            Child::Token(t) => {
                write!(out, "{} . ", depth + 1).expect("write to a String");
                put_token(out, t);
            }
        }
    }
}

/// What `selfhost/surface/dump.weir` prints for `src`, from the Rust reader.
fn rust_dump(src: &str) -> String {
    let (toks, _) = lex(FileId::ENTRY, src);
    let (tree, errors) = parse(FileId::ENTRY, src);
    let mut out = String::new();
    for e in &errors {
        writeln!(out, "error {} {} {}", e.span.lo, e.span.hi, e.msg).expect("write to a String");
    }
    for t in &toks {
        put_token(&mut out, t);
    }
    put_node(&mut out, &tree, 0, src);
    out
}

/// The first line where `got` and `want` differ, for a failure message.
fn first_diff(got: &str, want: &str) -> String {
    let (g, w): (Vec<_>, Vec<_>) = (got.lines().collect(), want.lines().collect());
    let i = (0..g.len().max(w.len()))
        .find(|&i| g.get(i) != w.get(i))
        .unwrap_or(0);
    format!(
        "line {}: selfhost {:?}, rust {:?}",
        i + 1,
        g.get(i).copied().unwrap_or("<end>"),
        w.get(i).copied().unwrap_or("<end>")
    )
}

/// What the program `exe` prints for `file`, read from `cwd`.
fn dump(exe: &Path, cwd: &Path, file: &Path) -> String {
    let out = Command::new(exe)
        .current_dir(cwd)
        .arg(file)
        .output()
        .expect("run the native reader");
    assert!(
        out.status.success(),
        "{}: reader exit {}\n{}",
        file.display(),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("UTF-8 dump")
}

/// Whether the tokens of the tree `dump` printed, in order, are every byte of a source of `len`
/// bytes: the tree drops nothing, whatever the oracle says of it.
fn lossless(dump: &str, len: usize) -> bool {
    let tree = dump.rfind("\n0 File ").expect("a tree") + 1;
    let mut at = 0;
    for l in dump[tree..].lines() {
        let words: Vec<&str> = l.split(' ').collect();
        if words[1] != "." {
            continue;
        }
        let end = |k: usize| words[words.len() - k].parse::<usize>().expect("an offset");
        if end(2) != at {
            return false;
        }
        at = end(1);
    }
    at == len
}

/// Fails when `drift` holds a source: each on a line `DRIFT <file>: <first difference>`.
fn no_drift(of: usize, drift: Vec<Option<String>>) {
    let drift: Vec<String> = drift.into_iter().flatten().collect();
    for d in &drift {
        eprintln!("DRIFT {d}");
    }
    assert!(
        drift.is_empty(),
        "{} differences over {of} sources (the DRIFT lines above)",
        drift.len()
    );
}

/// Fails naming each of `cases`, a path under `cwd` and its text, that `exe` reads otherwise than
/// the Rust reader, or whose tree does not hold it whole.
fn compare(exe: &Path, cwd: &Path, cases: &[(PathBuf, String)]) {
    let drift = par_map(cases, |(f, src)| {
        let got = dump(exe, cwd, f);
        let want = rust_dump(src);
        if got != want {
            return Some(format!("{}: {}", f.display(), first_diff(&got, &want)));
        }
        (!lossless(&got, src.len())).then(|| format!("{}: a token is dropped", f.display()))
    });
    no_drift(cases.len(), drift);
}

/// `srcs` as the files `<name>.weir` of `dir`.
fn write_cases(dir: &Scratch, srcs: Vec<(String, String)>) -> Vec<(PathBuf, String)> {
    srcs.into_iter()
        .map(|(name, src)| {
            let file = PathBuf::from(name + ".weir");
            std::fs::write(dir.join(&file), &src).expect("write a case");
            (file, src)
        })
        .collect()
}

/// The pieces a damaged source gains: what opens, closes or separates a form, and words a grammar
/// rule tests for.
const PIECES: &[&str] = &[
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    "<",
    ">",
    ";",
    ",",
    ":",
    "::",
    ".",
    "..",
    "..=",
    "->",
    "=>",
    "=",
    "==",
    "&",
    "|",
    "||",
    "?",
    "??",
    "+",
    "<<=",
    "@",
    "#[",
    "#[test]",
    "'a",
    "'",
    "\"",
    "f\"{x",
    "{y:04}",
    "b'",
    "/*",
    "é",
    "0x",
    "1.5",
    "x._0",
    "fn",
    "pub",
    "struct",
    "impl",
    "const",
    "use",
    "let",
    "mut",
    "with",
    "within",
    "in",
    "if",
    "else",
    "match",
    "for",
    "move(",
    "dyn",
    "new",
    "as",
    "return",
    "on_abort",
    "comptime for",
    "par[c]",
    "requires",
    "ensures",
    "where",
    "drops",
    "names any",
    "ground {",
    "edges {A}",
    "row {",
    "inside(",
    "held(",
    "keep &",
    "env",
    "default",
    "finally",
    "link",
    "unsafe",
    "align(8)",
    "copy",
    "linear",
];

/// `src` with one to four tokens dropped, added or replaced, sometimes cut short.
fn damaged(src: &str, rng: &mut Rng) -> String {
    let toks = lex(FileId::ENTRY, src).0;
    let mut parts: Vec<&str> = toks.iter().map(|t| t.text(src)).collect();
    for _ in 0..1 + rng.below(4) {
        let at = rng.below(parts.len());
        let piece = *rng.pick(PIECES).expect("a piece");
        match rng.below(3) {
            0 => drop(parts.drain(at..(at + 1 + rng.below(3)).min(parts.len()))),
            1 => parts.splice(at..at, [" ", piece, " "]).for_each(drop),
            _ => parts.splice(at..=at, [piece]).for_each(drop),
        }
        if parts.is_empty() {
            parts.push(" ");
        }
    }
    if rng.chance(10) {
        parts.truncate(rng.below(parts.len()));
    }
    parts.concat()
}

/// The native reader (`weir build -O selfhost/surface/dump.weir`) gives the Rust reader's tokens,
/// tree and errors for every tracked `.weir` file, for damaged copies of 1,500 of them, which
/// reach the recovery few files need, and at the nesting limit.
#[test]
fn native_reader_matches_the_rust_one() {
    let dir = Scratch::new("selfhost-fmt");
    let exe = build_native(&dir, "surface/dump");
    let read = |f: &PathBuf| {
        let src = std::fs::read_to_string(root().join(f)).expect("a .weir file is UTF-8");
        (f.clone(), src)
    };
    let files: Vec<(PathBuf, String)> = weir_files().iter().map(read).collect();
    compare(&exe, root(), &files);

    let small: Vec<&String> = (files.iter().map(|(_, s)| s))
        .filter(|s| s.len() < 8000)
        .collect();
    let mut rng = Rng::new(15753);
    let mut cases: Vec<(String, String)> = (0..1500)
        .map(|k| {
            let src = rng.pick(&small).expect("a small file");
            (format!("damaged{k}"), damaged(src, &mut rng))
        })
        .collect();
    cases.extend(nested());
    for (name, src) in [
        ("empty", ""),
        ("bom", "\u{feff}fn main() {}\n"),
        ("crlf", "fn main() {\r\n    let s = \"a\r\nb\";\r\n}\r\n"),
        (
            "docs",
            "//! m\n/// a\n#[test]\n/// b\nfn f() {}\n/// of nothing",
        ),
    ] {
        cases.push((name.to_string(), src.to_string()));
    }
    compare(&exe, dir.path(), &write_cases(&dir, cases));
}

/// Under `weir run`, whose monitors watch every step, the reader prints the same, on small files and
/// damaged copies of them: the interpreter reads about a kilobyte a second.
#[test]
fn interpreted_reader_matches_on_a_sample() {
    let dir = Scratch::new("selfhost-fmt-run");
    let read = |f: PathBuf| std::fs::read_to_string(root().join(f)).expect("a UTF-8 file");
    let small: Vec<String> = (weir_files().into_iter().map(read))
        .filter(|s| s.len() < 1000)
        .collect();
    let mut rng = Rng::new(15770);
    let mut cases = Vec::new();
    for (k, src) in small.iter().step_by(small.len() / 8).enumerate() {
        cases.push((format!("small{k}"), src.clone()));
        cases.push((format!("damaged{k}"), damaged(src, &mut rng)));
    }
    let cases = write_cases(&dir, cases);
    let drift = par_map(&cases, |(f, src)| {
        let out = Command::new(env!("CARGO_BIN_EXE_weir"))
            .current_dir(dir.path())
            .args(["run", "--max-fuel", "1000000000"])
            .arg(root().join("selfhost/surface/dump.weir"))
            .arg("--")
            .arg(f)
            .output()
            .expect("run weir run");
        let text = String::from_utf8(out.stdout).expect("UTF-8 output");
        // `weir run` follows the program's output with its outcome and trace lines.
        let want = rust_dump(src) + "outcome: exit 0\ntrace: \n";
        (text != want).then(|| format!("{}: {}", f.display(), first_diff(&text, &want)))
    });
    no_drift(cases.len(), drift);
}

/// A consumer that keeps the errors, and each of the parse's allocations refused in turn.
#[test]
fn errors_are_kept_and_refused_allocations_end_the_parse() {
    let out = Command::new(env!("CARGO_BIN_EXE_weir"))
        .current_dir(root())
        .args(["test", "selfhost/surface/keep.weir"])
        .output()
        .expect("run weir test");
    assert!(out.status.success(), "{out:?}");
}

/// Forms that nest a level a repeat, around `MAX_NESTING` of them.
fn nested() -> Vec<(String, String)> {
    let forms: [(&str, &str, &str, &str); 9] = [
        ("paren", "(", "1", ")"),
        ("sum", "", "1", " + 1"),
        ("borrow", "&", "x", ""),
        ("field", "", "x", ".f"),
        ("block", "{", "", "}"),
        ("else", "if a {} else ", "{}", ""),
        ("with", "with A; ", "x", ""),
        ("unclosed", "{ let x = ", "", ""),
        ("type", "let x: Box<", "u8", ">"),
    ];
    let limit = weir::syntax::MAX_NESTING as usize;
    forms
        .iter()
        .flat_map(|(name, open, mid, close)| {
            [limit - 3, limit - 2, limit - 1, limit, 2 * limit].map(|n| {
                let (open, close) = (open.repeat(n), close.repeat(n));
                (
                    format!("{name}{n}"),
                    format!("fn main() {{ {open}{mid}{close} }}\n"),
                )
            })
        })
        .collect()
}

/// How `scrambled` lays a file out before both formatters read it.
#[derive(Clone, Copy, Debug)]
enum Scramble {
    /// Not at all.
    Kept,
    /// Every line joined to the next, wherever no comment ends it.
    Joined,
    /// A blank line between every two tokens but those a shift or a hole keeps together.
    Spread,
    /// White space at random, and a comment of each kind now and then.
    Noisy,
}

/// `src` with other white space between its tokens, its comments kept.
fn scrambled(src: &str, how: Scramble) -> String {
    if matches!(how, Scramble::Kept) {
        return src.to_string();
    }
    let (toks, _) = lex(FileId::ENTRY, src);
    let mut out = String::with_capacity(2 * src.len());
    // The same for a file on every run.
    let mut rng = Rng::new(src.len() as u64);
    // How many interpolated literals are open: a literal is one line, its holes included.
    let mut holes = 0;
    let mut prev: Option<&Token> = None;
    let mut spaced = false;
    for t in &toks {
        let text = &src[t.lo as usize..t.hi as usize];
        if t.is_trivia() && !text.starts_with('/') {
            spaced = true;
            continue;
        }
        let ends_line = prev.is_some_and(|p| {
            let p = &src[p.lo as usize..p.hi as usize];
            p.starts_with("//")
        });
        let bound = prev.is_some_and(|p| {
            matches!((p.kind, t.kind), (TokenKind::Sym(a), TokenKind::Sym(b))
                if matches!(a, Sym::Lt | Sym::Gt | Sym::Question)
                    && matches!(b, Sym::Lt | Sym::Le | Sym::Gt | Sym::Ge | Sym::Question))
        });
        if prev.is_none() {
        } else if ends_line {
            out.push_str(match how {
                Scramble::Spread => "\n\n\n",
                Scramble::Noisy if rng.below(3) == 0 => "\n\n",
                _ => "\n",
            });
        } else if holes > 0 {
            out.push_str(if spaced { " " } else { "" });
        } else if bound {
            out.push_str(if spaced { "\n" } else { "" });
        } else {
            match how {
                Scramble::Kept | Scramble::Joined => out.push_str(if spaced { " " } else { "" }),
                Scramble::Spread => out.push_str("\n\n\t"),
                Scramble::Noisy => out.push_str(match rng.below(40) {
                    0 => " // noise\n",
                    1 => "\n\n  // noise\n\n",
                    2 => " /* noise */ ",
                    3 => "\n/* noise\n two */\n",
                    4 => "\n/// noise\n",
                    5..=9 => "\n\n",
                    10..=16 => "\n ",
                    _ if spaced => "  ",
                    _ => "",
                }),
            }
        }
        spaced = false;
        out.push_str(text);
        match t.kind {
            TokenKind::Interp(Piece::Open) => holes += 1,
            TokenKind::Interp(Piece::Close) => holes -= 1,
            _ => {}
        }
        prev = Some(t);
    }
    out
}

/// What a formatter does with a file: its standard output, the errors it names on standard error,
/// and its exit code.
#[derive(PartialEq)]
struct Formatted {
    out: String,
    errors: Vec<String>,
    code: i32,
}

impl Formatted {
    fn new(out: Vec<u8>, err: &[u8], code: i32) -> Formatted {
        // The Weir reader has no edits to offer, so no `help:` line follows its errors.
        let err = std::str::from_utf8(err).expect("UTF-8 errors");
        Formatted {
            out: String::from_utf8(out).expect("UTF-8 output"),
            errors: (err.lines().filter(|l| !l.contains(": help: ")))
                .map(str::to_string)
                .collect(),
            code,
        }
    }

    /// `weir fmt --format short`, with `--check` or without.
    fn rust(name: &str, src: &str, mode: FmtMode) -> Formatted {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let end = cli::fmt(name, src, mode, Layout::Short, &mut out, &mut err);
        Formatted::new(out, &err, end.code().into())
    }

    /// The native `selfhost/fmt.weir`, `exe`, on `cwd`'s file `name`.
    fn weir(exe: &Path, cwd: &Path, name: &str, args: &[&str]) -> Formatted {
        let out = (Command::new(exe).current_dir(cwd))
            .args(args)
            .arg(name)
            .output()
            .expect("run the native formatter");
        let code = out.status.code().unwrap_or(-1);
        Formatted::new(out.stdout, &out.stderr, code)
    }

    fn differs(&self, want: &Formatted, what: &str) -> Option<String> {
        if self == want {
            return None;
        }
        let at = if self.out == want.out {
            first_diff(&self.errors.join("\n"), &want.errors.join("\n"))
        } else {
            first_diff(&self.out, &want.out)
        };
        Some(format!(
            "{what}: {at}; exit {} against {}",
            self.code, want.code
        ))
    }
}

/// The native formatter (`weir build -O selfhost/fmt.weir`) lays out every tracked `.weir` file,
/// as it is and with its white space scrambled, as `weir fmt` does, at 100 columns and at two
/// widths where most lists, rows, chains and blocks break; a file that does not parse gives the
/// same errors and exit code. `--check` agrees on each file and on its diff.
#[test]
fn native_formatter_matches_on_every_file() {
    let dir = Scratch::new("selfhost-fmt");
    let exe = build_native(&dir, "fmt");
    let files = weir_files();
    let parsed = AtomicUsize::new(0);
    let laid = |f: &PathBuf, how: Scramble| -> Vec<String> {
        let kept = std::fs::read_to_string(root().join(f)).expect("a .weir file is UTF-8");
        let src = scrambled(&kept, how);
        let name = format!("{}-{how:?}.weir", f.display().to_string().replace('/', "-"));
        std::fs::write(dir.join(&name), &src).expect("write a scrambled file");
        let what = |mode: &str| format!("{} {how:?} {mode}", f.display());
        let mut bad = Vec::new();
        let plain = Formatted::rust(&name, &src, FmtMode::Print);
        let got = Formatted::weir(&exe, dir.path(), &name, &[]);
        bad.extend(got.differs(&plain, &what("at 100")));
        parsed.fetch_add(usize::from(plain.code == 0), Ordering::Relaxed);
        for width in [72, 40] {
            // Only the text depends on the width.
            let Ok(out) = format_width(&src, width) else {
                break;
            };
            let want = Formatted {
                out,
                errors: Vec::new(),
                code: 0,
            };
            let width = width.to_string();
            let got = Formatted::weir(&exe, dir.path(), &name, &["--width", &width]);
            bad.extend(got.differs(&want, &what(&format!("at {width}"))));
        }
        // A shortest diff of two long texts with no line in common costs their square.
        if matches!(how, Scramble::Kept) || src.lines().count() < 400 {
            let want = Formatted::rust(&name, &src, FmtMode::Check);
            let got = Formatted::weir(&exe, dir.path(), &name, &["--check"]);
            bad.extend(got.differs(&want, &what("--check")));
        }
        std::fs::remove_file(dir.join(&name)).expect("remove a scrambled file");
        bad
    };
    let hows = [
        Scramble::Kept,
        Scramble::Joined,
        Scramble::Spread,
        Scramble::Noisy,
    ];
    let drift = par_map(&files, |f| hows.map(|how| laid(f, how)).concat()).concat();
    let parsed = parsed.into_inner();
    let sources = hows.len() * files.len();
    assert!(
        parsed * 10 > sources * 9,
        "scrambling broke the syntax of too many files: {parsed} of {sources} parse"
    );
    no_drift(sources, drift.into_iter().map(Some).collect());
}
