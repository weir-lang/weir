//! `weir bind` (research/ffi.md §4.4): C function declarations and integer constants read from
//! clang's JSON AST, written as Core W linked externs in ABI-plain types and `const`s (the raw
//! layer), or each linked extern of a program compared with them by ABI class.

use std::collections::HashMap;
use std::fmt;
use std::io::Write as _;
use std::process::{Command, Stdio};

use crate::json::Json;
use crate::syntax::{ExternDecl, FileId, FloatTy, IntTy, Program, SourceMap, TYPE_KEYWORDS, Ty};

/// What `weir bind` was asked: the headers, clang's include directories and macros, and what
/// to do with the declarations.
pub struct Request {
    /// `-I <dir>`, in order.
    pub includes: Vec<String>,
    /// `-D <name>[=<value>]`, in order.
    pub defines: Vec<String>,
    pub mode: Mode,
    /// Each included as `#include <h>`, in order.
    pub headers: Vec<String>,
}

pub enum Mode {
    /// `--row`, `--sym`, `--const`: the raw layer.
    Write(Layer),
    /// `--check <file>`: the program's linked externs against the headers.
    Check(String),
}

/// What the raw layer holds, each list in the order given.
pub struct Layer {
    /// `--sym`: a declaration per symbol.
    pub syms: Vec<String>,
    /// `--row`: the atoms every declaration's row names; empty for a pure `with {}` one.
    pub row: Vec<String>,
    /// `--const`: a `const` per macro or enumerator, each a C identifier.
    pub consts: Vec<String>,
}

/// The ABI class of a value crossing the C boundary: what a call's lowering depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Int {
        signed: bool,
        bits: u32,
    },
    Float(u32),
    Ptr,
    /// A function's missing result.
    Void,
}

impl Class {
    fn of_int(t: IntTy) -> Class {
        Class::Int {
            signed: t.min_val() < 0,
            bits: t.bits(),
        }
    }
}

impl fmt::Display for Class {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Class::Int { signed, bits } => write!(f, "{}{bits}", if *signed { 'i' } else { 'u' }),
            Class::Float(bits) => write!(f, "f{bits}"),
            Class::Ptr => f.write_str("ptr"),
            Class::Void => f.write_str("void"),
        }
    }
}

/// A signature by class, as `(i32, ptr, u64) -> i64`.
pub fn sig_text(params: &[Class], ret: Class) -> String {
    let ps: Vec<String> = params.iter().map(Class::to_string).collect();
    format!("({}) -> {ret}", ps.join(", "))
}

/// A C type the raw layer maps, by the Weir type it is written as.
#[derive(Clone, Debug, PartialEq)]
pub enum CType {
    /// `usize`/`isize` where a typedef chain passes through `size_t`/`ssize_t`/`ptrdiff_t`.
    Int(IntTy),
    Bool,
    Float(FloatTy),
    Void,
    /// A data pointer, with the Weir type of its pointee: an integer or float, else `u8`.
    Ptr(&'static str),
}

impl CType {
    pub fn class(&self) -> Class {
        match self {
            CType::Int(t) => Class::of_int(*t),
            CType::Bool => Class::Int {
                signed: false,
                bits: 8,
            },
            CType::Float(f) => Class::Float(f.bits()),
            CType::Void => Class::Void,
            CType::Ptr(_) => Class::Ptr,
        }
    }

    /// The raw layer's Weir type.
    pub fn weir(&self) -> String {
        match self {
            CType::Int(t) => t.name().into(),
            CType::Bool => "Bool".into(),
            CType::Float(f) => f.name().into(),
            CType::Void => "Unit".into(),
            CType::Ptr(p) => format!("Ptr[foreign] {p}"),
        }
    }
}

const VARIADIC: &str = "is variadic: a refinement fixes its arity (research/ffi.md §4.4)";
const PLAIN_CHAR: &str = "a plain `char`, whose signedness is the target's: a refinement picks `i8` or `u8` (research/ffi.md §4.5)";
const BLOCK_PTR: &str = "a block pointer, which has no C ABI class here";

/// The prefix of the enumerator `Header::read` probes the `i`th `--const` name with.
const PROBE: &str = "__weir_bind_const_";

/// `q` without C's qualifiers and nullability annotations, its words single-spaced.
pub fn strip(q: &str) -> String {
    const QUALS: &[&str] = &[
        "const",
        "volatile",
        "restrict",
        "__restrict",
        "_Nonnull",
        "_Nullable",
        "_Null_unspecified",
    ];
    // A qualifier may follow a `*` with no space: `char *restrict`.
    let words: Vec<&str> = (q.split_whitespace())
        .map(|w| match QUALS.contains(&w.trim_start_matches('*')) {
            true => &w[..w.len() - w.trim_start_matches('*').len()],
            false => w,
        })
        .filter(|w| !w.is_empty())
        .collect();
    let mut s = words.join(" ");
    while s.contains("* *") {
        s = s.replace("* *", "**");
    }
    s
}

/// The integer a spelling of C's integer types names on LP64, plain `char` aside.
fn int_of(q: &str) -> Option<IntTy> {
    let words: Vec<&str> = q.split(' ').collect();
    let known = ["signed", "unsigned", "char", "short", "int", "long"];
    if words.is_empty() || !words.iter().all(|w| known.contains(w)) {
        return None;
    }
    let has = |w: &str| words.contains(&w);
    let unsigned = has("unsigned");
    let bits = if has("char") {
        if !unsigned && !has("signed") {
            return None;
        }
        8
    } else if has("short") {
        16
    } else if has("long") {
        64
    } else {
        32
    };
    Some(match (unsigned, bits) {
        (false, 8) => IntTy::I8,
        (false, 16) => IntTy::I16,
        (false, 32) => IntTy::I32,
        (false, _) => IntTy::I64,
        (true, 8) => IntTy::U8,
        (true, 16) => IntTy::U16,
        (true, 32) => IntTy::U32,
        (true, _) => IntTy::U64,
    })
}

/// A C function as the headers declare it.
#[derive(Clone, Debug)]
pub struct CFn {
    /// Each parameter's name (empty when unnamed) and type, as written.
    pub params: Vec<(String, String)>,
    pub ret: String,
    pub variadic: bool,
    /// `static`: an inline function with no symbol to link.
    pub local: bool,
}

#[derive(Clone, Debug)]
enum Decl {
    Var,
    Fn(CFn),
}

/// A header function's signature in raw-layer types.
#[derive(Clone, Debug, PartialEq)]
pub struct Signature {
    /// Each parameter's name as the header writes it (empty when unnamed) and type.
    pub params: Vec<(String, CType)>,
    pub ret: CType,
}

/// Why a symbol has no raw-layer declaration.
#[derive(Debug, PartialEq)]
pub enum NoMap {
    /// The headers do not declare it.
    Absent,
    /// It does not map mechanically: a predicate of the symbol (`is variadic: …`).
    Why(String),
}

/// The top-level declarations of the headers: typedefs and functions by name, the first of each,
/// and the constants asked for.
#[derive(Default)]
pub struct Header {
    typedefs: HashMap<String, String>,
    decls: HashMap<String, Decl>,
    /// Each probed constant's C type and value by its probe's index, as the AST has them.
    probes: HashMap<usize, (String, String)>,
    /// Each `--const` name's C type and value, or why clang refused it.
    consts: HashMap<String, Result<(String, String), String>>,
}

impl Header {
    /// Runs clang over `req`'s headers, each `--const` name probed as an enumerator's value, and
    /// reads its AST; `Err` says why clang failed. A name whose probe clang refuses is refused
    /// with clang's message, and clang runs again without it.
    pub fn read(req: &Request) -> Result<Header, String> {
        let consts: &[String] = match &req.mode {
            Mode::Write(layer) => &layer.consts,
            Mode::Check(_) => &[],
        };
        let mut refused: HashMap<usize, String> = HashMap::new();
        loop {
            let mut src: String = (req.headers.iter())
                .map(|h| format!("#include <{h}>\n"))
                .collect();
            // One line per probe, so an error's line names the constant it is about. An
            // enumerator's initialiser is an integer constant expression C evaluates, so
            // clang's `ConstantExpr` carries the value and the expression's type.
            for (i, name) in consts.iter().enumerate() {
                if !refused.contains_key(&i) {
                    src.push_str(&format!("enum {{ {PROBE}{i} = ({name}) }};\n"));
                }
            }
            let (ok, stdout, stderr) = clang_ast(req, src)?;
            if ok {
                let root = Json::parse(&stdout)
                    .map_err(|e| format!("`{}`'s AST: {e}", crate::native::clang()))?;
                let mut h = Header::of_ast(&root);
                for (i, name) in consts.iter().enumerate() {
                    let got = match refused.remove(&i) {
                        Some(why) => Err(why),
                        None => (h.probes.remove(&i))
                            .ok_or_else(|| "clang printed no value".to_string()),
                    };
                    h.consts.entry(name.clone()).or_insert(got);
                }
                return Ok(h);
            }
            // Clang runs again only once, and only when each error is a probe's own.
            match probe_errors(&stderr, req.headers.len(), consts.len()) {
                Some(bad) if refused.is_empty() && !bad.is_empty() => refused = bad,
                _ => {
                    let first: Vec<&str> = stderr.lines().take(5).collect();
                    return Err(format!(
                        "`{}` failed on the headers:\n{}",
                        crate::native::clang(),
                        first.join("\n")
                    ));
                }
            }
        }
    }

    fn of_ast(root: &Json) -> Header {
        let mut h = Header::default();
        let str_of = |n: &Json, k: &str| n.get(k).and_then(Json::as_str).map(str::to_string);
        let qual = |n: &Json| {
            (n.get("type").and_then(|t| t.get("qualType")))
                .and_then(Json::as_str)
                .unwrap_or("")
                .to_string()
        };
        for n in root.get("inner").and_then(Json::as_arr).unwrap_or(&[]) {
            if n.get("kind").and_then(Json::as_str) == Some("EnumDecl") {
                for c in n.get("inner").and_then(Json::as_arr).unwrap_or(&[]) {
                    let probe = str_of(c, "name")
                        .and_then(|p| p.strip_prefix(PROBE).and_then(|i| i.parse().ok()));
                    if let Some(i) = probe
                        && let Some(e) = constant_expr(c)
                        && let Some(v) = str_of(e, "value")
                    {
                        h.probes.insert(i, (qual(e), v));
                    }
                }
                continue;
            }
            let Some(name) = str_of(n, "name") else {
                continue;
            };
            match n.get("kind").and_then(Json::as_str) {
                Some("TypedefDecl") => {
                    h.typedefs.entry(name).or_insert_with(|| qual(n));
                }
                Some("VarDecl") => {
                    h.decls.entry(name).or_insert(Decl::Var);
                }
                // clang's implicit builtin declarations name no parameter: the header's own wins.
                Some("FunctionDecl") if n.get("isImplicit") != Some(&Json::Bool(true)) => {
                    let params = (n.get("inner").and_then(Json::as_arr).unwrap_or(&[]).iter())
                        .filter(|p| p.get("kind").and_then(Json::as_str) == Some("ParmVarDecl"))
                        .map(|p| (str_of(p, "name").unwrap_or_default(), qual(p)))
                        .collect();
                    let f = CFn {
                        params,
                        ret: ret_of(&qual(n)),
                        variadic: n.get("variadic") == Some(&Json::Bool(true)),
                        local: str_of(n, "storageClass").as_deref() == Some("static"),
                    };
                    h.decls.entry(name).or_insert(Decl::Fn(f));
                }
                _ => {}
            }
        }
        h
    }

    /// `q` stripped, its typedefs resolved (bounded), and the integer a `size_t`-like name on
    /// the way spells.
    fn resolve(&self, q: &str) -> (String, Option<IntTy>) {
        let mut q = strip(q);
        let mut named = None;
        for _ in 0..16 {
            named = named.or(match q.as_str() {
                "size_t" | "__size_t" => Some(IntTy::Usize),
                "ssize_t" | "__ssize_t" | "ptrdiff_t" | "__ptrdiff_t" => Some(IntTy::Isize),
                _ => None,
            });
            match self.typedefs.get(&q) {
                Some(t) => q = strip(t),
                None => break,
            }
        }
        (q, named)
    }

    /// The raw-layer type of C type `q`; `Err` says what it is that does not map.
    pub fn ctype(&self, q: &str) -> Result<CType, String> {
        let (q, named) = self.resolve(q);
        // A function pointer's ABI class is a data pointer's on every target Weir builds for;
        // the values Weir can pass are an address C documents or one C returned.
        if q.contains("(*") {
            return Ok(CType::Ptr("u8"));
        }
        if q.contains("(^") {
            return Err(BLOCK_PTR.into());
        }
        if let Some(p) = q.strip_suffix('*') {
            return Ok(CType::Ptr(self.pointee(p.trim())));
        }
        if q.ends_with(']')
            && let Some((p, _)) = q.rsplit_once('[')
        {
            return Ok(CType::Ptr(self.pointee(p.trim())));
        }
        if let Some(t) = named
            && (int_of(&q).is_some() || matches!(q.as_str(), "__size_t" | "__ptrdiff_t"))
        {
            return Ok(CType::Int(t));
        }
        Ok(match q.as_str() {
            "void" => CType::Void,
            "_Bool" => CType::Bool,
            "float" => CType::Float(FloatTy::F32),
            "double" => CType::Float(FloatTy::F64),
            "char" => return Err(PLAIN_CHAR.into()),
            "long double" => return Err("a `long double`, which has no ABI class here".into()),
            _ if q.starts_with("struct ") || q.starts_with("union ") => {
                return Err(format!(
                    "a `{q}` by value: a refinement declares it a `c struct` (research/ffi.md §4.5)"
                ));
            }
            _ => match int_of(&q) {
                Some(t) => CType::Int(t),
                None => return Err(format!("a `{q}`, which has no ABI class")),
            },
        })
    }

    /// A pointee's Weir type: its integer or float, else `u8`.
    fn pointee(&self, p: &str) -> &'static str {
        match self.ctype(p) {
            Ok(CType::Int(t)) => t.name(),
            Ok(CType::Float(f)) => f.name(),
            _ => "u8",
        }
    }

    /// `sym`'s signature in raw-layer types.
    pub fn signature(&self, sym: &str) -> Result<Signature, NoMap> {
        let f = match self.decls.get(sym) {
            None => return Err(NoMap::Absent),
            Some(Decl::Var) => return Err(NoMap::Why("is a variable, not a function".into())),
            Some(Decl::Fn(f)) => f,
        };
        if f.local {
            return Err(NoMap::Why(
                "is `static`, with no symbol to link: a generated C shim calls it (research/ffi.md §4.4)"
                    .into(),
            ));
        }
        if f.variadic {
            return Err(NoMap::Why(VARIADIC.into()));
        }
        let ret = match self.ctype(&f.ret) {
            Ok(t) => t,
            Err(w) => return Err(NoMap::Why(format!("returns {w}"))),
        };
        let mut params = Vec::with_capacity(f.params.len());
        for (i, (name, q)) in f.params.iter().enumerate() {
            match self.ctype(q) {
                Ok(t) => params.push((name.clone(), t)),
                Err(w) => {
                    let which = if name.is_empty() {
                        format!("parameter {}", i + 1)
                    } else {
                        format!("parameter `{name}`")
                    };
                    return Err(NoMap::Why(format!("takes {which} as {w}")));
                }
            }
        }
        Ok(Signature { params, ret })
    }

    /// `--const` name `name`'s integer type and value; `Err` says why it has none.
    pub fn constant(&self, name: &str) -> Result<(IntTy, i128), String> {
        let (q, v) = match self.consts.get(name) {
            None => return Err("was not probed".into()),
            Some(Err(why)) => return Err(format!("is not an integer constant: {why}")),
            Some(Ok(got)) => got,
        };
        let t = match self.ctype(q) {
            Ok(CType::Int(t)) => t,
            _ => return Err(format!("is a `{}`, not an integer", strip(q))),
        };
        match v.parse::<i128>() {
            Ok(v) if (t.min_val()..=t.max_val()).contains(&v) => Ok((t, v)),
            _ => Err(format!("has the value `{v}`, not a `{}`", t.name())),
        }
    }
}

/// Clang's JSON AST dump of C source `src` with `req`'s include directories and macros:
/// whether clang succeeded, its stdout and its stderr.
#[expect(
    clippy::disallowed_methods,
    reason = "`weir bind` runs clang, never in the engine"
)]
fn clang_ast(req: &Request, src: String) -> Result<(bool, String, String), String> {
    let clang = crate::native::clang();
    let mut cmd = Command::new(&clang);
    // No error limit: each probe's error must be printed to be attributed to it.
    cmd.args(["-x", "c", "-fsyntax-only", "-ferror-limit=0"])
        .args(["-Xclang", "-ast-dump=json"]);
    for i in &req.includes {
        cmd.arg("-I").arg(i);
    }
    for d in &req.defines {
        cmd.arg("-D").arg(d);
    }
    cmd.arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("cannot run `{clang}`: {e}"))?;
    let mut stdin = child.stdin.take().expect("piped");
    // Written from a thread: many probes may exceed a pipe's buffer while clang's output fills.
    let writer = std::thread::spawn(move || stdin.write_all(src.as_bytes()));
    let out = child
        .wait_with_output()
        .map_err(|e| format!("`{clang}` failed: {e}"))?;
    let wrote = writer.join().is_ok_and(|w| w.is_ok());
    Ok((
        out.status.success() && wrote,
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

/// Clang's first error message on each probe line of its stderr, by probe index, the probes
/// following `headers` `#include` lines; `None` when an error is not on a probe line.
fn probe_errors(stderr: &str, headers: usize, probes: usize) -> Option<HashMap<usize, String>> {
    let mut bad = HashMap::new();
    for line in stderr.lines() {
        let Some((at, msg)) =
            (line.split_once(": error: ")).or_else(|| line.split_once(": fatal error: "))
        else {
            continue;
        };
        let mut parts = at.split(':');
        let (Some("<stdin>"), Some(l)) = (parts.next(), parts.next()) else {
            return None;
        };
        let i = (l.parse::<usize>().ok())
            .and_then(|l| l.checked_sub(headers + 1))
            .filter(|i| *i < probes)?;
        bad.entry(i).or_insert_with(|| msg.to_string());
    }
    Some(bad)
}

/// The `ConstantExpr` that holds an enumerator's value: its initialiser, or what an implicit
/// conversion to the enumerator's type wraps.
fn constant_expr(enumerator: &Json) -> Option<&Json> {
    let mut n = enumerator.get("inner")?.as_arr()?.first()?;
    for _ in 0..4 {
        if n.get("kind").and_then(Json::as_str) == Some("ConstantExpr") {
            return Some(n);
        }
        n = n.get("inner")?.as_arr()?.first()?;
    }
    None
}

/// The result type of a function type `R (P…)`: what precedes its parameter list. A result
/// that is itself a function pointer, `R (*(P…))(Q…)`, is kept whole, so it classes as one.
fn ret_of(fn_type: &str) -> String {
    match fn_type.find('(') {
        Some(i) if fn_type[i + 1..].trim_start().starts_with(['*', '^']) => fn_type.into(),
        Some(i) => fn_type[..i].trim().into(),
        None => fn_type.into(),
    }
}

/// Core W words a parameter may not be named.
const KEYWORDS: &[&str] = &[
    "as",
    "break",
    "const",
    "cont",
    "continue",
    "destroy",
    "drop",
    "dyn",
    "effect",
    "else",
    "ensures",
    "enum",
    "extern",
    "false",
    "fields",
    "finally",
    "fn",
    "for",
    "handler",
    "held",
    "if",
    "in",
    "keep",
    "let",
    "link",
    "loop",
    "match",
    "mut",
    "on_abort",
    "op",
    "par",
    "portable",
    "pub",
    "region",
    "requires",
    "resume",
    "return",
    "row",
    "self",
    "struct",
    "terminates",
    "test",
    "true",
    "type",
    "uninit",
    "unsafe",
    "use",
    "where",
    "while",
    "with",
    "within",
];

/// The raw-layer declaration of `sym`: ABI-plain types and, with `row` empty, the row `{}` and
/// the stub model `loop {}`, which checks and ends an interpreted path inconclusive
/// (research/ffi.md §7); with atoms, that row and no block, the effect's `model` handler being
/// the extern's model (W-Link clause 2).
pub fn declaration(sym: &str, sig: &Signature, row: &[String]) -> String {
    let mut names: Vec<String> = Vec::with_capacity(sig.params.len());
    for (i, (name, _)) in sig.params.iter().enumerate() {
        let mut n = match name.trim_start_matches('_') {
            "" => format!("a{i}"),
            n => n.to_string(),
        };
        while KEYWORDS.contains(&n.as_str())
            || TYPE_KEYWORDS.contains(&n.as_str())
            || names.contains(&n)
        {
            n.push('_');
        }
        names.push(n);
    }
    let params: Vec<String> = (names.iter().zip(&sig.params))
        .map(|(n, (_, t))| format!("{n}: {}", t.weir()))
        .collect();
    let tail = match row {
        [] => format!("with {{}} link \"{sym}\" {{ loop {{}} }}"),
        atoms => format!("with {{ {} }} link \"{sym}\";", atoms.join(", ")),
    };
    format!(
        "extern \"C\" fn {sym}({}) -> {} {tail}",
        params.join(", "),
        sig.ret.weir()
    )
}

/// The raw-layer `const` of `name`: its C type's integer and its value, a negative one written
/// as Core W writes negatives, `0 -% m`.
pub fn const_declaration(name: &str, t: IntTy, v: i128) -> String {
    let value = match v {
        0.. => v.to_string(),
        // The magnitude of a type's minimum is out of its range, so it is reached in two steps.
        _ if v == t.min_val() => format!("0 -% {} -% 1", -(v + 1)),
        _ => format!("0 -% {}", -v),
    };
    format!("const {name}: {} = {value};", t.name())
}

/// The `weir bind` command that writes `layer` from `req`'s headers.
fn command(req: &Request, layer: &Layer) -> String {
    let mut words = vec!["weir bind".to_string()];
    words.extend(req.includes.iter().map(|i| format!("-I {i}")));
    words.extend(req.defines.iter().map(|d| format!("-D {d}")));
    for (flag, list) in [
        ("--row", &layer.row),
        ("--sym", &layer.syms),
        ("--const", &layer.consts),
    ] {
        if !list.is_empty() {
            words.push(format!("{flag} {}", list.join(",")));
        }
    }
    words.extend(req.headers.iter().cloned());
    words.join(" ")
}

/// `weir bind --sym`/`--const`: after a comment line naming the command, the `const` of each
/// constant, then the declaration of each symbol, on `out`; a line on `err` for each that does
/// not map. `false` when one did not.
pub fn generate(
    header: &Header,
    req: &Request,
    layer: &Layer,
    out: &mut dyn std::io::Write,
    err: &mut dyn std::io::Write,
) -> bool {
    let (comment, refs) = match (layer.syms.is_empty(), layer.row.is_empty()) {
        (true, _) => ("", "research/ffi.md §4.4"),
        (false, true) => (
            "; refine each type by its ABI class and replace the body `loop {}` with the model",
            "research/ffi.md §4.4",
        ),
        (false, false) => (
            "; refine each type by its ABI class; the effect's `model` handler is each extern's model",
            "research/ffi.md §4.4, research/foreign-effects.md",
        ),
    };
    let mut lines = Vec::new();
    let mut all = true;
    let mut refuse = |name: &str, why: String| {
        all = false;
        let _ = writeln!(err, "weir: bind: `{name}`: {why}");
    };
    for name in &layer.consts {
        if KEYWORDS.contains(&name.as_str()) || TYPE_KEYWORDS.contains(&name.as_str()) {
            refuse(name, "is a Core W word, which no `const` is named".into());
            continue;
        }
        match header.constant(name) {
            Ok((t, v)) => lines.push(const_declaration(name, t, v)),
            Err(why) => refuse(name, why),
        }
    }
    for sym in &layer.syms {
        match header.signature(sym) {
            Ok(sig) => lines.push(declaration(sym, &sig, &layer.row)),
            Err(NoMap::Absent) => refuse(sym, "is not declared by the headers".into()),
            Err(NoMap::Why(w)) => refuse(sym, w),
        }
    }
    if !lines.is_empty() {
        let _ = writeln!(
            out,
            "// {}: raw layer, ABI-plain types{comment} ({refs})",
            command(req, layer)
        );
        for l in lines {
            let _ = writeln!(out, "{l}");
        }
    }
    all
}

/// The ABI class of a linked extern's parameter type (W-Link): one, or two for a view (its
/// pointer, then its length); `None` when it has none.
pub fn param_classes(t: &Ty) -> Option<Vec<Class>> {
    let len = Class::of_int(IntTy::U64);
    match t {
        Ty::Borrow(_, inner, _) if matches!(**inner, Ty::Bytes(None) | Ty::Slice(..)) => {
            Some(vec![Class::Ptr, len])
        }
        Ty::Unit => None,
        t => scalar_or_ptr(t).map(|c| vec![c]),
    }
}

/// The ABI class of a linked extern's result type; `None` when it has none.
pub fn result_class(t: &Ty) -> Option<Class> {
    let foreign = |t: &Ty| matches!(t, Ty::Ptr(r, _) if r == crate::syntax::FOREIGN_REGION);
    match t {
        Ty::Unit => Some(Class::Void),
        Ty::Ptr(..) if foreign(t) => Some(Class::Ptr),
        Ty::Named(n, _, args) if n == "Option" && args.len() == 1 && foreign(&args[0]) => {
            Some(Class::Ptr)
        }
        t => scalar(t),
    }
}

fn scalar(t: &Ty) -> Option<Class> {
    Some(match t {
        Ty::Int => Class::of_int(IntTy::I64),
        Ty::Fixed(t) => Class::of_int(*t),
        Ty::Bool => Class::Int {
            signed: false,
            bits: 8,
        },
        Ty::Float(f) => Class::Float(f.bits()),
        _ => return None,
    })
}

fn scalar_or_ptr(t: &Ty) -> Option<Class> {
    let pointer = |t: &Ty| matches!(t, Ty::Borrow(..) | Ty::Ptr(..));
    match t {
        Ty::Str => Some(Class::Ptr),
        Ty::Borrow(_, inner, _) if matches!(**inner, Ty::Bytes(None) | Ty::Slice(..)) => None,
        t if pointer(t) => Some(Class::Ptr),
        Ty::Named(n, _, args) if n == "Option" && args.len() == 1 && pointer(&args[0]) => {
            Some(Class::Ptr)
        }
        t => scalar(t),
    }
}

/// `weir bind --check`: a line on `out` per linked extern of the program's own files, in order,
/// saying whether its classes are the header's. `false` when one is not.
pub fn check(
    header: &Header,
    prog: &Program,
    sources: &SourceMap,
    out: &mut dyn std::io::Write,
) -> bool {
    let mut all = true;
    let linked = (prog.externs.iter())
        .filter(|e| e.span.file != FileId::Prelude && !prog.std_files.contains(&e.span.file));
    for e in linked {
        let Some(sym) = &e.link else {
            continue;
        };
        let verdict = verdict(header, e, sym);
        all &= verdict.is_ok();
        let text = verdict.unwrap_or_else(|e| e);
        let _ = writeln!(
            out,
            "{}: `{}` links `{sym}`: {text}",
            sources.at(e.span),
            e.name
        );
    }
    all
}

/// Extern `e`'s signature by class, `Ok` when it is `sym`'s in the headers, else why not.
fn verdict(header: &Header, e: &ExternDecl, sym: &str) -> Result<String, String> {
    let mut declared = Vec::new();
    for p in &e.params {
        match param_classes(&p.ty) {
            Some(cs) => declared.extend(cs),
            None => {
                return Err(format!(
                    "parameter `{}`: `{}` has no C ABI class",
                    p.name, p.ty
                ));
            }
        }
    }
    let Some(ret) = result_class(&e.ret) else {
        return Err(format!("the result `{}` has no C ABI class", e.ret));
    };
    let sig = match header.signature(sym) {
        Ok(sig) => sig,
        Err(NoMap::Absent) => return Err(format!("the headers declare no `{sym}`")),
        Err(NoMap::Why(w)) => return Err(format!("`{sym}` {w}")),
    };
    let theirs: Vec<Class> = sig.params.iter().map(|(_, t)| t.class()).collect();
    let (mine, theirs) = (sig_text(&declared, ret), sig_text(&theirs, sig.ret.class()));
    match mine == theirs {
        true => Ok(format!("{mine}: ok")),
        false => Err(format!("declared {mine}, the header {theirs}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Mutability;

    fn header() -> Header {
        let mut h = Header::default();
        for (n, q) in [
            ("size_t", "unsigned long"),
            ("__ssize_t", "long"),
            ("ssize_t", "__ssize_t"),
            ("FILE", "struct _IO_FILE"),
            ("cmp_t", "int (*)(const void *, const void *)"),
            ("uint8_t", "unsigned char"),
        ] {
            h.typedefs.insert(n.into(), q.into());
        }
        h
    }

    #[test]
    fn strip_drops_qualifiers() {
        assert_eq!(strip("const char *restrict _Nonnull _Nonnull"), "char *");
        assert_eq!(strip("char **__restrict"), "char **");
        assert_eq!(strip("volatile  unsigned   int"), "unsigned int");
    }

    #[test]
    fn ctype_classes_by_width_and_typedef() {
        let h = header();
        let ok = |q: &str| h.ctype(q).expect(q);
        assert_eq!(ok("size_t"), CType::Int(IntTy::Usize));
        assert_eq!(ok("__size_t"), CType::Int(IntTy::Usize));
        assert_eq!(ok("ssize_t"), CType::Int(IntTy::Isize));
        assert_eq!(ok("long"), CType::Int(IntTy::I64));
        assert_eq!(ok("unsigned short"), CType::Int(IntTy::U16));
        assert_eq!(ok("const int"), CType::Int(IntTy::I32));
        assert_eq!(ok("signed char"), CType::Int(IntTy::I8));
        assert_eq!(ok("uint8_t"), CType::Int(IntTy::U8));
        assert_eq!(ok("_Bool"), CType::Bool);
        assert_eq!(ok("double"), CType::Float(FloatTy::F64));
        assert_eq!(ok("void"), CType::Void);
        assert_eq!(ok("int *"), CType::Ptr("i32"));
        assert_eq!(ok("const char *restrict"), CType::Ptr("u8"));
        assert_eq!(ok("unsigned char *"), CType::Ptr("u8"));
        assert_eq!(ok("signed char *"), CType::Ptr("i8"));
        assert_eq!(ok("size_t *"), CType::Ptr("usize"));
        assert_eq!(ok("FILE *"), CType::Ptr("u8"));
        assert_eq!(ok("char **"), CType::Ptr("u8"));
        assert_eq!(ok("char *[]"), CType::Ptr("u8"));
        assert_eq!(ok("double [4]"), CType::Ptr("f64"));
        assert_eq!(ok("void *").class(), Class::Ptr);
        assert_eq!(ok("_Bool").class().to_string(), "u8");
        // A function pointer is a code pointer, a data pointer's class: SQLite's destructor.
        assert_eq!(ok("cmp_t"), CType::Ptr("u8"));
        assert_eq!(ok("void (*)(void *)"), CType::Ptr("u8"));
        for (q, why) in [
            ("char", "plain `char`"),
            ("FILE", "`struct _IO_FILE` by value"),
            ("void (^)(int)", "block pointer"),
            ("long double", "`long double`"),
            ("__int128", "`__int128`"),
        ] {
            let e = h.ctype(q).expect_err(q);
            assert!(e.contains(why), "{q}: {e}");
        }
    }

    #[test]
    fn signatures_refuse_what_does_not_map() {
        let mut h = header();
        let f = |params: &[(&str, &str)], ret: &str, variadic: bool| {
            Decl::Fn(CFn {
                params: params
                    .iter()
                    .map(|(n, q)| (n.to_string(), q.to_string()))
                    .collect(),
                ret: ret.into(),
                variadic,
                local: false,
            })
        };
        h.decls.insert(
            "printf".into(),
            f(&[("__format", "const char *")], "int", true),
        );
        h.decls.insert(
            "qsort".into(),
            f(&[("", "void *"), ("__compar", "cmp_t")], "void", false),
        );
        h.decls.insert("stdout".into(), Decl::Var);
        h.decls.insert("getpid".into(), f(&[], "__pid_t", false));
        h.typedefs.insert("__pid_t".into(), "int".into());
        assert_eq!(h.signature("nope"), Err(NoMap::Absent));
        assert_eq!(h.signature("printf"), Err(NoMap::Why(VARIADIC.into())));
        let qsort = h.signature("qsort").expect("qsort");
        assert_eq!(qsort.params[1].1, CType::Ptr("u8"));
        assert!(matches!(h.signature("stdout"), Err(NoMap::Why(_))));
        assert_eq!(
            ret_of("void (*(int, void (*)(int)))(int)"),
            "void (*(int, void (*)(int)))(int)"
        );
        assert_eq!(ret_of("void *(const void *, int, __size_t)"), "void *");
        let sig = h.signature("getpid").expect("getpid");
        assert_eq!(sig_text(&[], sig.ret.class()), "() -> i32");
    }

    #[test]
    fn declaration_names_and_types() {
        let sig = Signature {
            params: vec![
                ("__s".into(), CType::Ptr("u8")),
                ("".into(), CType::Int(IntTy::I32)),
                ("loop".into(), CType::Int(IntTy::Usize)),
                ("s".into(), CType::Float(FloatTy::F64)),
                ("_".into(), CType::Bool),
            ],
            ret: CType::Void,
        };
        assert_eq!(
            declaration("f", &sig, &[]),
            "extern \"C\" fn f(s: Ptr[foreign] u8, a1: i32, loop_: usize, s_: f64, a4: Bool) -> Unit with {} link \"f\" { loop {} }"
        );
        let row = ["block".to_string(), "Alloc".to_string()];
        assert_eq!(
            declaration(
                "g",
                &Signature {
                    params: vec![],
                    ret: CType::Int(IntTy::I32)
                },
                &row
            ),
            "extern \"C\" fn g() -> i32 with { block, Alloc } link \"g\";"
        );
    }

    #[test]
    fn constants_in_core_w_spelling() {
        assert_eq!(const_declaration("OK", IntTy::I32, 0), "const OK: i32 = 0;");
        assert_eq!(
            const_declaration("E", IntTy::I32, -5),
            "const E: i32 = 0 -% 5;"
        );
        assert_eq!(
            const_declaration("MIN", IntTy::I64, i128::from(i64::MIN)),
            "const MIN: i64 = 0 -% 9223372036854775807 -% 1;"
        );
        let mut h = header();
        for (n, got) in [
            ("A", Ok(("int".to_string(), "100".to_string()))),
            ("S", Ok(("size_t".to_string(), "4096".to_string()))),
            ("P", Ok(("void *".to_string(), "0".to_string()))),
            ("V", Err("use of undeclared identifier 'V'".to_string())),
        ] {
            h.consts.insert(n.into(), got);
        }
        assert_eq!(h.constant("A"), Ok((IntTy::I32, 100)));
        assert_eq!(h.constant("S"), Ok((IntTy::Usize, 4096)));
        assert_eq!(h.constant("P"), Err("is a `void *`, not an integer".into()));
        assert_eq!(
            h.constant("V"),
            Err("is not an integer constant: use of undeclared identifier 'V'".into())
        );
        let stderr = "<stdin>:3:18: error: integer constant expression must have integer type, not 'char[7]'\n    3 | enum …\n<stdin>:4:9: error: use of undeclared identifier 'NOPE'\n<stdin>:4:20: error: again\n2 errors generated.\n";
        let bad = probe_errors(stderr, 2, 3).expect("each error a probe's");
        assert_eq!(bad.len(), 2);
        assert!(bad[&0].starts_with("integer constant expression"));
        assert_eq!(bad[&1], "use of undeclared identifier 'NOPE'");
        assert_eq!(
            probe_errors("<stdin>:1:10: fatal error: 'x.h' file not found\n", 1, 3),
            None
        );
        assert_eq!(probe_errors("/usr/include/a.h:9:1: error: x\n", 1, 3), None);
    }

    #[test]
    fn weir_types_class_per_contract() {
        let b = |m, t| Ty::Borrow(m, Box::new(t), None);
        let opt = |t| Ty::Named("Option".into(), None, vec![t]);
        let ptr = |r: &str, t| Ty::Ptr(r.into(), Box::new(t));
        let one = |t: &Ty| param_classes(t).map(|cs| sig_text(&cs, Class::Void));
        let p = |s: &str| Some(format!("({s}) -> void"));
        assert_eq!(one(&Ty::Int), p("i64"));
        assert_eq!(one(&Ty::Fixed(IntTy::Isize)), p("i64"));
        assert_eq!(one(&Ty::Fixed(IntTy::Usize)), p("u64"));
        assert_eq!(one(&Ty::Fixed(IntTy::U16)), p("u16"));
        assert_eq!(one(&Ty::Bool), p("u8"));
        assert_eq!(one(&Ty::Float(FloatTy::F32)), p("f32"));
        assert_eq!(one(&Ty::Str), p("ptr"));
        assert_eq!(one(&b(Mutability::Shared, Ty::Int)), p("ptr"));
        assert_eq!(one(&ptr("foreign", Ty::Fixed(IntTy::U8))), p("ptr"));
        assert_eq!(one(&opt(b(Mutability::Mut, Ty::Int))), p("ptr"));
        assert_eq!(one(&opt(ptr("r", Ty::Int))), p("ptr"));
        assert_eq!(one(&b(Mutability::Shared, Ty::Bytes(None))), p("ptr, u64"));
        let slice = Ty::Slice("r".into(), Box::new(Ty::Fixed(IntTy::I32)));
        assert_eq!(one(&b(Mutability::Mut, slice)), p("ptr, u64"));
        assert_eq!(one(&Ty::Named("S".into(), None, vec![])), None);
        assert_eq!(one(&Ty::Char), None);
        assert_eq!(one(&opt(Ty::Int)), None);
        assert_eq!(one(&Ty::Unit), None);
        assert_eq!(result_class(&Ty::Unit), Some(Class::Void));
        assert_eq!(
            result_class(&Ty::Fixed(IntTy::I32)),
            Some(Class::of_int(IntTy::I32))
        );
        assert_eq!(result_class(&ptr("foreign", Ty::Int)), Some(Class::Ptr));
        assert_eq!(
            result_class(&opt(ptr("foreign", Ty::Int))),
            Some(Class::Ptr)
        );
        assert_eq!(result_class(&b(Mutability::Shared, Ty::Int)), None);
        assert_eq!(result_class(&Ty::Named("S".into(), None, vec![])), None);
    }
}
