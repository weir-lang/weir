//! The playground's engine: a program's surface files in, what the CLI command would print out
//! (`weir::cli`, stdout and stderr together), plus the structured facts the page needs
//! (diagnostics, explored paths, positions). The ABI is a byte buffer the host fills with a
//! JSON request (`buf_alloc`), one `eval` per request, and a JSON result buffer it reads
//! (`out_ptr`, `out_len`); no bindgen, so the page needs only `WebAssembly.instantiate`.
//!
//! The last analysis is kept: a request over the same files reuses it, and one over edited files
//! re-checks only the changed instances (`Analysis::reanalyse`), whose reused checks keep their
//! literal widths (`Report::literals`) for a checked run.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use weir::Analysis;
use weir::cli::{self, BuildArgs, Command, FmtMode, Gate, IfaceMode, Printed};
use weir::coins::CoinPath;
use weir::diagnostics::{self, Layout, Scope};
use weir::exit::Exit;
use weir::interp::{ExploreBudget, Limits, StopOn, StopReason};
use weir::json::Json;
use weir::package::Packages;
use weir::por::Reduction;
use weir::query::{self, Query};
use weir::surface::Loader;
use weir::syntax::{self, FileId, Loc};

/// The entry file every program has; diagnostics and runs show positions in it under this name.
const ENTRY: &str = "main.weir";
/// A traced run prints at most this many steps; the run itself is not cut short.
const MAX_TRACE_STEPS: u64 = 20_000;

/// A request: `{"cmd", "files": {path: text}, …}` with the command's own fields.
enum Request {
    /// `weir fmt` of one file of the program.
    Fmt {
        file: String,
    },
    Program(Cmd),
}

/// A command over the program.
enum Cmd {
    /// The CLI's: `weir run`, `weir explore` and `weir run --coins … --trace-steps`, checked
    /// unless `unchecked`, `weir check`, `weir interface`, `weir query`, `weir elaborate` and
    /// `weir build --emit-llvm`.
    Cli(Command),
    /// `weir check --explain <line>`, for a line of any file of the program.
    Explain { at: FilePos },
    /// The interface of the item named at a position, else the type of the expression there.
    Hover { at: FilePos },
    /// Where the item named at a position is declared.
    Definition { at: FilePos },
}

/// A 1-based line and column (in characters) of a named file of the program.
struct FilePos {
    file: String,
    loc: Loc,
}

impl Request {
    fn parse(req: &Json) -> Result<Request, String> {
        let gate = match req.get("unchecked").and_then(Json::as_bool) {
            Some(true) => Gate::Unchecked,
            _ => Gate::Checked,
        };
        let file = || {
            req.get("file")
                .and_then(Json::as_str)
                .unwrap_or(ENTRY)
                .to_string()
        };
        let pos = || -> Result<FilePos, String> {
            let n = |k: &str| req.get(k).and_then(Json::as_u32).filter(|&n| n > 0);
            let line = n("line").ok_or("`line` must be a positive integer")?;
            Ok(FilePos {
                file: file(),
                loc: Loc {
                    line,
                    col: n("col").unwrap_or(1),
                },
            })
        };
        let run = |coins, trace| Command::Run {
            gate,
            coins,
            explain: false,
            trace,
            limits: Limits::default(),
        };
        let cmd = req
            .get("cmd")
            .and_then(Json::as_str)
            .ok_or("missing `cmd`")?;
        Ok(Request::Program(Cmd::Cli(match cmd {
            "fmt" => return Ok(Request::Fmt { file: file() }),
            "run" => run(CoinPath::default(), None),
            "explore" => Command::Explore {
                gate,
                budget: ExploreBudget::SMALL,
                limits: Limits::default(),
                reduction: Reduction::None,
                conform: false,
                stop_on: StopOn::Violation,
            },
            "trace" => {
                let answers = |k: &str| {
                    (req.get(k).and_then(Json::as_arr).unwrap_or(&[]).iter())
                        .map(|c| c.as_bool().ok_or("`coins`, `pauses` and `weak` hold booleans"))
                        .collect::<Result<Vec<bool>, _>>()
                };
                let coins = CoinPath {
                    coins: answers("coins")?,
                    pauses: answers("pauses")?,
                    weak: answers("weak")?,
                };
                run(coins, Some(MAX_TRACE_STEPS))
            }
            "check" => Command::Check { explain: None },
            "interface" => Command::Interface(IfaceMode::Print),
            "query" => {
                let s = |k: &str| req.get(k).and_then(Json::as_str).unwrap_or("");
                Command::Query(Query::parse(s("kind"), s("target"))?)
            }
            "elaborate" => Command::Elaborate { reached: false },
            "llvm" => Command::Build {
                args: BuildArgs::O0,
                emit_llvm: true,
                instances: false,
                cost: None,
                out: None,
                manifest: None,
            },
            "explain" => return Ok(Request::Program(Cmd::Explain { at: pos()? })),
            "hover" => return Ok(Request::Program(Cmd::Hover { at: pos()? })),
            "definition" => return Ok(Request::Program(Cmd::Definition { at: pos()? })),
            other => return Err(format!("unknown command `{other}`")),
        })))
    }
}

/// The program's files by path relative to the entry's directory (`util.weir`, `a/b.weir`).
#[derive(PartialEq, Eq)]
struct Files(BTreeMap<String, String>);

impl Files {
    /// Takes the texts out of `req`, which is not read again, rather than copying them.
    fn parse(req: Json) -> Result<Files, String> {
        let Json::Obj(fields) = req else {
            return Err("missing `files`".into());
        };
        // The last `files`, as `Json::get` reads the request's other fields.
        let Some((_, Json::Obj(fs))) = fields.into_iter().rev().find(|(k, _)| k == "files") else {
            return Err("missing `files`".into());
        };
        let files: BTreeMap<String, String> = (fs.into_iter())
            .map(|(k, v)| match v {
                Json::Str(t) => Some((k, t)),
                _ => None,
            })
            .collect::<Option<_>>()
            .ok_or("`files` maps paths to texts")?;
        if !files.contains_key(ENTRY) {
            return Err(format!("no `{ENTRY}` among the files"));
        }
        Ok(Files(files))
    }

    fn entry(&self) -> &str {
        &self.0[ENTRY]
    }
}

/// `use m;` loads `m.weir` from the page's files.
impl Loader for Files {
    fn load(&self, path: &Path) -> Option<String> {
        self.0.get(path.to_str()?).cloned()
    }
}

thread_local! {
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static OUTPUT: RefCell<String> = const { RefCell::new(String::new()) };
    static LAST: RefCell<Option<(Files, Analysis)>> = const { RefCell::new(None) };
}

/// A buffer of `len` bytes for the request; valid until the next call.
#[unsafe(no_mangle)]
pub extern "C" fn buf_alloc(len: usize) -> *mut u8 {
    INPUT.with_borrow_mut(|b| {
        b.clear();
        b.resize(len, 0);
        b.as_mut_ptr()
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn out_ptr() -> *const u8 {
    OUTPUT.with_borrow(|o| o.as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn out_len() -> usize {
    OUTPUT.with_borrow(String::len)
}

/// Answers the request in the buffer; the result, `{"exit", "text", "diagnostics", …}`, is at
/// `out_ptr`/`out_len`. `exit` is the CLI's exit code for the same command, 2 for a malformed
/// request. A panic traps (`panic = "abort"`) with its message there instead (`on_panic`).
#[unsafe(no_mangle)]
pub extern "C" fn eval() {
    static HOOK: std::sync::Once = std::sync::Once::new();
    HOOK.call_once(|| std::panic::set_hook(Box::new(on_panic)));
    OUTPUT.with_borrow_mut(String::clear);
    let parsed = INPUT.with_borrow(|b| {
        let j = Json::parse(&String::from_utf8_lossy(b)).map_err(|e| e.to_string())?;
        Ok::<_, String>((Request::parse(&j)?, Files::parse(j)?))
    });
    let out = match parsed {
        Ok((req, files)) => answer(req, files),
        Err(e) => Reply::new(Exit::Refused, e).json(),
    };
    OUTPUT.with_borrow_mut(|o| {
        let _ = write!(o, "{out}");
    });
}

/// Leaves the panic's message and place where the host reads an answer: wasm32-unknown-unknown
/// has no stderr for the default hook, so the host would see only the trap (`unreachable`).
fn on_panic(info: &std::panic::PanicHookInfo<'_>) {
    OUTPUT.with(|o| {
        if let Ok(mut o) = o.try_borrow_mut() {
            o.clear();
            let _ = write!(o, "{info}");
        }
    });
}

/// What a command answers: the CLI's exit code and text, then fields only some commands set.
struct Reply {
    exit: Exit,
    text: String,
    diagnostics: Vec<Json>,
    extra: Vec<(&'static str, Json)>,
}

impl Reply {
    fn new(exit: Exit, text: String) -> Reply {
        Reply {
            exit,
            text,
            diagnostics: Vec::new(),
            extra: Vec::new(),
        }
    }

    fn with(mut self, key: &'static str, v: Json) -> Reply {
        self.extra.push((key, v));
        self
    }

    fn json(self) -> Json {
        let fields = [
            ("exit", Json::Int(self.exit.code().into())),
            ("text", Json::Str(self.text)),
            ("diagnostics", Json::Arr(self.diagnostics)),
        ];
        Json::obj(fields.into_iter().chain(self.extra))
    }
}

fn answer(req: Request, files: Files) -> Json {
    let cmd = match req {
        Request::Fmt { file } => return format_file(&files, &file).json(),
        Request::Program(cmd) => cmd,
    };
    LAST.with_borrow_mut(|last| {
        let an = match last.take() {
            Some((old, an)) if old == files => an,
            Some((_, an)) => (an.reanalyse(ENTRY, files.entry(), &files, Default::default(), None))
                .ok()
                .expect("uncancellable"),
            None => Analysis::new_surface(ENTRY, files.entry(), &files),
        };
        let reply = analysed(&cmd, &an, &files);
        *last = Some((files, an));
        reply.json()
    })
}

fn format_file(files: &Files, file: &str) -> Reply {
    let Some(src) = files.0.get(file) else {
        return Reply::new(Exit::Refused, format!("no file `{file}`"));
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let exit = cli::fmt(file, src, FmtMode::Print, Layout::Human, &mut out, &mut err);
    // Only one of them is written.
    out.extend(err);
    Reply::new(exit, String::from_utf8(out).expect("weir prints UTF-8"))
}

fn analysed(cmd: &Cmd, an: &Analysis, files: &Files) -> Reply {
    let mut reply = match cmd {
        // A query answers as the whole-std load does (surface.md §11), made on first use.
        Cmd::Cli(cmd @ Command::Query(_)) => command(cmd, an.whole_std(files)),
        Cmd::Cli(cmd) => command(cmd, an),
        // As `weir check --explain`: a program that does not parse or elaborate prints its
        // diagnostics, another its warnings before the explanation.
        Cmd::Explain { at } => match (an.program(), an.file_named(&at.file)) {
            (Err(_), _) => Reply::new(Exit::Diagnostics, rendered(an, Scope::Check)),
            (Ok(_), None) => Reply::new(Exit::Refused, format!("no file `{}`", at.file)),
            (Ok(_), Some(id)) => {
                let ex = an.explain_in(id, at.loc.line).expect("parsed");
                let exit = match ex.diags().is_empty() {
                    true => Exit::Ok,
                    false => Exit::Diagnostics,
                };
                Reply::new(exit, rendered(an, Scope::Elaboration) + &ex.to_string())
            }
        },
        Cmd::Hover { at } => return hover(an, files, at),
        Cmd::Definition { at } => return definition(an, files, at),
    };
    let ds = diagnostics::collect(an, Scope::Check);
    reply.diagnostics = ds.iter().map(diagnostics::Diagnostic::json).collect();
    reply
}

/// The diagnostics of `an` that `scope` reports, as the CLI prints them.
fn rendered(an: &Analysis, scope: Scope) -> String {
    diagnostics::render(&diagnostics::collect(an, scope), Layout::Human, an.sources())
}

/// What the CLI prints for `cmd`; a replayed path starts with the choices it replays, and an
/// explored program's paths are listed.
fn command(cmd: &Command, an: &Analysis) -> Reply {
    let Printed {
        exit,
        mut text,
        explored,
    } = cli::printed(an, &Packages::default(), cmd, Layout::Human);
    if let Command::Run {
        coins,
        trace: Some(_),
        ..
    } = cmd
        && exit != Exit::Diagnostics
    {
        text.insert_str(0, &format!("coin: {coins}\n"));
    }
    let reply = Reply::new(exit, text);
    let Some(ex) = explored else {
        return reply;
    };
    let path = |label: String, p: &CoinPath| {
        let bools = |a: &[bool]| Json::Arr(a.iter().map(|&c| Json::Bool(c)).collect());
        Json::obj([
            ("label", Json::Str(label)),
            ("coins", bools(&p.coins)),
            ("pauses", bools(&p.pauses)),
            ("weak", bools(&p.weak)),
        ])
    };
    let mut paths: Vec<Json> = (ex.outcomes.iter())
        .map(|(o, _, coins)| path(o.to_string(), coins))
        .collect();
    if let Some(s) = &ex.stopped {
        paths.push(path(stop_label(&s.reason), &s.coins));
    }
    reply.with("paths", Json::Arr(paths))
}

/// How the page labels the path an exploration stopped at.
fn stop_label(r: &StopReason) -> String {
    match r {
        StopReason::Violation(v) => format!("violation[{}]", v.monitor),
        StopReason::IllFormed(_) => "ill-formed".into(),
    }
}

/// The user file `at` names and the byte offset of its position, if the program has both.
fn file_offset(an: &Analysis, files: &Files, at: &FilePos) -> Option<(FileId, u32)> {
    let id = an.file_named(&at.file)?;
    Some((id, syntax::offset_at(files.0.get(&at.file)?, at.loc)?))
}

fn hover(an: &Analysis, files: &Files, at: &FilePos) -> Reply {
    let Some((id, offset)) = file_offset(an, files, at) else {
        return Reply::new(Exit::Refused, String::new());
    };
    match query::hover(an, files, id, offset) {
        Some(shown) => Reply::new(Exit::Ok, shown),
        None => Reply::new(Exit::Refused, String::new()),
    }
}

fn definition(an: &Analysis, files: &Files, at: &FilePos) -> Reply {
    let Some(span) =
        file_offset(an, files, at).and_then(|(id, offset)| query::definition(an, id, offset))
    else {
        return Reply::new(Exit::Refused, String::new());
    };
    let sm = an.sources();
    let (file, loc, _) = sm.range(span);
    Reply::new(Exit::Ok, String::new())
        .with("file", Json::Str(sm.name(file).to_string()))
        .with("line", Json::Int(loc.line.into()))
        .with("col", Json::Int(loc.col.into()))
}
