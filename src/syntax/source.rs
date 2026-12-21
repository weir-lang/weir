//! Source texts, item anchors and spans: `SourceMap` is the only place byte spans
//! become lines and columns.

use std::collections::HashMap;
use std::fmt;

/// A byte-order mark, which a source file may start with and every lexer skips.
pub const BOM: char = '\u{feff}';

/// The source text a span points into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FileId {
    /// `prelude::PRELUDE`, parsed before every program.
    Prelude,
    /// A user file: a `.w` program's Core W file (`USER`), or a surface program's entry
    /// (`ENTRY`) and each module it loads.
    User(u32),
}

impl FileId {
    pub const USER: FileId = FileId::User(0);
    pub const ENTRY: FileId = FileId::User(1);
    /// A file the program does not load, which a fix may still edit: a committed `.iface`.
    pub const OUTSIDE: FileId = FileId::User(u32::MAX);
    /// The id of the first embedded std module (`stdlib::FILES`): a program loading module `k`
    /// of it, its embedded text, names it `User(EMBEDDED + k)`, whatever else it loads, so what
    /// is lowered of std reads the same in every program.
    pub const EMBEDDED: u32 = 1 << 24;

    /// Its place in `stdlib::FILES` when it is an embedded std module's id (`EMBEDDED`).
    pub fn embedded(self) -> Option<u32> {
        match self {
            FileId::User(n) if (FileId::EMBEDDED..u32::MAX).contains(&n) => {
                Some(n - FileId::EMBEDDED)
            }
            FileId::Prelude | FileId::User(_) => None,
        }
    }
}

// `Span::default()`, the empty range at the user file's start (which no token has), marks a
// whole-program diagnostic (e.g. no `main`); it renders as `0:0` of the program's first file.
impl Default for FileId {
    fn default() -> Self {
        FileId::USER
    }
}

/// A top-level item of one load, numbered from 1 in parse order across its files (the prelude's
/// first). `ItemId::FILE` anchors at the start of a file: lexer errors and whole-program spans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ItemId(pub u32);

impl ItemId {
    pub const FILE: ItemId = ItemId(0);

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A source range: bytes `lo..hi` of `file`, counted from the anchor of `item` (its first
/// token), so an edit inside one item moves no other item's spans. Byte offsets in the file, lines
/// and columns are presentation, resolved by `SourceMap`, so no checker fact, summary or message
/// depends on them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Span {
    pub file: FileId,
    pub item: ItemId,
    pub lo: u32,
    pub hi: u32,
}

/// Where a span starts, as diagnostics print it: 1-based line and column, columns in chars.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Loc {
    pub line: u32,
    pub col: u32,
}

impl Loc {
    /// Where a span with no position starts (`Span::default()`, an unregistered file): `0:0`.
    pub const UNKNOWN: Loc = Loc { line: 0, col: 0 };
}

impl fmt::Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Display name of the prelude in diagnostics.
pub const PRELUDE_NAME: &str = "<prelude>";

/// One loaded text: its display name, and where each line starts (the first after a BOM, as
/// the lexer counts columns).
#[derive(Debug)]
pub(super) struct Source {
    name: String,
    text: String,
    line_starts: Vec<u32>,
    /// Per `CHUNK` bytes of `text`, the chars that start before it: a column is counted from
    /// the nearest of them, never from its line's start, so a long line costs no more per
    /// lookup than a short one.
    chars_before: Vec<u32>,
}

/// The stride of `Source::chars_before`.
const CHUNK: usize = 64;

impl Source {
    fn new(name: &str, text: &str) -> Source {
        let rest = text.match_indices('\n').map(|(i, _)| i as u32 + 1);
        let mut chars = 0;
        let counts = (text.as_bytes().chunks(CHUNK)).map(|c| {
            chars += c.iter().filter(|&&b| !is_continuation(b)).count() as u32;
            chars
        });
        Source {
            name: name.to_string(),
            text: text.to_string(),
            line_starts: std::iter::once(first_line_start(text))
                .chain(rest)
                .collect(),
            chars_before: std::iter::once(0).chain(counts).collect(),
        }
    }
    fn loc_of(&self, byte: u32) -> Loc {
        let line = self.line_starts.partition_point(|&l| l <= byte).max(1);
        let start = self.line_starts[line - 1];
        if !self.text.is_char_boundary(byte as usize) {
            return Loc::UNKNOWN;
        }
        Loc {
            line: line as u32,
            col: self.chars_to(byte) - self.chars_to(start.min(byte)) + 1,
        }
    }
    /// The chars that start before byte `byte`, at most `text.len()`.
    fn chars_to(&self, byte: u32) -> u32 {
        let (k, byte) = (byte as usize / CHUNK, byte as usize);
        let tail = &self.text.as_bytes()[k * CHUNK..byte];
        self.chars_before[k] + tail.iter().filter(|&&b| !is_continuation(b)).count() as u32
    }
    /// The byte range of 1-based line `line`, without its newline; `None` past the end.
    fn line(&self, line: u32) -> Option<(u32, u32)> {
        let i = (line as usize).checked_sub(1)?;
        let lo = *self.line_starts.get(i)?;
        let hi = (self.line_starts.get(i + 1)).map_or(self.text.len() as u32, |&n| n - 1);
        Some((lo, hi))
    }
}

/// Whether `b` continues a UTF-8 sequence (`0b10xx_xxxx`) rather than starting a char.
fn is_continuation(b: u8) -> bool {
    b & 0xC0 == 0x80
}

/// Where line 1 of `text` starts: after a leading BOM, as the lexer counts columns.
pub(super) fn first_line_start(text: &str) -> u32 {
    text.strip_prefix(BOM).map_or(0, |_| BOM.len_utf8() as u32)
}

/// Byte `byte` of `text` on line `line`, which starts at byte `start`; `0:0` when `byte` is not
/// a char boundary of `text`.
pub(super) fn line_loc(text: &str, line: u32, start: u32, byte: u32) -> Loc {
    match text.get(start.min(byte) as usize..byte as usize) {
        Some(before) => Loc {
            line,
            col: before.chars().count() as u32 + 1,
        },
        None => Loc::UNKNOWN,
    }
}

/// The 1-based line and character column of byte `byte` of `text`, as `SourceMap` counts them (a
/// leading BOM is no column); `0:0` when `byte` is not a char boundary of `text`.
pub fn loc_at(text: &str, byte: u32) -> Loc {
    let Some(before) = text.get(..byte as usize) else {
        return Loc::UNKNOWN;
    };
    let start = before
        .rfind('\n')
        .map_or(first_line_start(text), |nl| nl as u32 + 1);
    line_loc(text, before.matches('\n').count() as u32 + 1, start, byte)
}

/// The byte offset of `loc` in `text`, counted as [`loc_at`] counts, its column clamped to the
/// end of its line; `None` for line 0 or past the last line.
pub fn offset_at(text: &str, loc: Loc) -> Option<u32> {
    if loc.line == 0 {
        return None;
    }
    let mut start = first_line_start(text) as usize;
    for _ in 1..loc.line {
        start += text[start..].find('\n')? + 1;
    }
    let line = text[start..].split('\n').next().unwrap_or("");
    let col: usize = (line.chars())
        .take(loc.col.saturating_sub(1) as usize)
        .map(char::len_utf8)
        .sum();
    u32::try_from(start + col).ok()
}

/// The texts behind `FileId`s and the anchors of their items: names files in diagnostics and
/// resolves item-relative spans to offsets and lines. `parse_into` fills it for a Core W file;
/// elaboration registers a surface program's files and anchors each item it lowers at the
/// surface item it came from.
#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<(FileId, Source)>,
    /// Per `ItemId` from 1: the byte offset of the item's first token in its file.
    anchors: Vec<u32>,
    /// Whether the user files are a surface program's (`add_surface`).
    surface: bool,
    /// An elaborated program's Core W item names that its surface writes otherwise, with the
    /// surface path (`sample__dev__meter` is `dev::meter::sample`; surface.md §11).
    names: HashMap<String, String>,
    /// Per file, what it imports: each imported path (an item's, or a module's for `use m;`)
    /// with the name the file binds it to (decision 2500). An item at or under an imported path
    /// is named in that file's messages from the binding (`Buf`, `Buf::push`), not its path.
    imports: HashMap<FileId, Vec<(String, String)>>,
    /// Per elaborated Core W item, each capability name elaboration generated in it, with how
    /// a message names it (the handler or trait it is an instance of).
    locals: HashMap<ItemId, Vec<(String, String)>>,
    /// Per elaborated Core W item, the locals and call arguments elaboration generated in it, as
    /// messages name them (surface.md §12).
    generated: HashMap<ItemId, Vec<Generated>>,
    /// Per copy of an item generic in an associated row, the note its diagnostics carry,
    /// naming the item and its rows: its spans are all the site instantiating it (surface.md
    /// §10, design decision 74).
    copy_notes: HashMap<ItemId, String>,
}

/// What elaboration generated in an item, as a message names it: by the surface construct it
/// stands for, never by its Core W name (surface.md §12).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Generated {
    /// A local, by its Core W name: `alone` names it where a message quotes the name by itself
    /// (`` `__it3` `` is the iterator of the `for` loop at line 8), `inline` inside quoted code.
    Local {
        name: String,
        alone: String,
        inline: String,
    },
    /// Argument `arg` (from 1) of a call elaboration wrote at span `at`, which a message about
    /// that span calls `argument {arg}`: `what` names it instead.
    Arg { at: Span, arg: usize, what: String },
    /// The `return` of the `?` at span `at` (surface.md §5), which `returns` (its `Err`): a
    /// message about a scope ending there names the `?` that returns.
    TryExit { at: Span, returns: String },
    /// The call at span `at`, of a method call `x.m(…)`: its argument 1 is the receiver,
    /// written before the method's name rather than in the parentheses.
    Method { at: Span },
    /// The call `f(a…)` at span `at` of the value `callee` names (`` `f` ``), elaborated to the
    /// method call `f.call(a…)`: its argument 1 is the callee, argument `n + 1` the `n`th
    /// written, and its method `call` the callee's call.
    Callee { at: Span, callee: String },
    /// The `wrapping { … }` block at span `at`, inside which the surface's `+`, `-` and `*`
    /// wrap.
    Wrapping { at: Span },
    /// The reads of a later source of a lockstep `for`.
    Lockstep(Box<Lockstep>),
}

/// A later source of a lockstep `for`, whose length must equal the first's (surface.md §5): what
/// elaboration generated to read it, and the two sources.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lockstep {
    /// The span of each call generated to read the source or prove its length: its whole clause
    /// `y in b`, which no expression of the program has.
    pub site: Span,
    /// The source as written, `b`, which messages about `site` show.
    pub source: Span,
    /// The places the first source and this one iterate, each where `.len()` may follow it.
    pub places: [Option<Span>; 2],
    /// Whether both are locals or fields, whose lengths a test before the loop names.
    pub named: bool,
    /// Whether both are arrays, whose lengths no test changes.
    pub arrays: bool,
}

impl SourceMap {
    /// Registers text `text` as file `id`, shown as `name`, in place of any text it had.
    pub fn add(&mut self, id: FileId, name: &str, text: &str) {
        let source = Source::new(name, text);
        self.files.retain(|(f, _)| *f != id);
        self.files.push((id, source));
    }
    /// Shows registered file `id` as `name` from now on: its text and every position in it are
    /// unchanged.
    pub fn rename(&mut self, id: FileId, name: &str) {
        if let Some((_, s)) = self.files.iter_mut().find(|(f, _)| *f == id) {
            s.name = name.to_string();
        }
    }
    /// Registers a surface file (`FileId::User(1 + i)`).
    pub fn add_surface(&mut self, id: FileId, name: &str, text: &str) {
        self.surface = true;
        self.add(id, name, text);
    }
    /// Registers a file of a Core W program its parse does not: a std module it loads
    /// (`syntax::Use`). The program stays a Core W one, whose messages speak Core W.
    pub fn add_module(&mut self, id: FileId, name: &str, text: &str) {
        self.add(id, name, text);
    }
    /// The items parsed next begin at these byte offsets of their file.
    pub fn anchor_items(&mut self, anchors: &[u32]) {
        self.anchors.extend_from_slice(anchors);
    }
    /// Anchors elaborated item `item` at byte `offset` of its surface file.
    pub fn set_anchor(&mut self, item: ItemId, offset: u32) {
        let i = item.index().checked_sub(1).expect("an item, not the file");
        if self.anchors.len() <= i {
            self.anchors.resize(i + 1, 0);
        }
        self.anchors[i] = offset;
    }
    /// Records the surface path of each Core W item name a program renames and what each file
    /// imports (`imports`), and forgets the previous elaboration's generated names
    /// (`set_locals`).
    pub fn set_names(
        &mut self,
        names: impl IntoIterator<Item = (String, String)>,
        imports: HashMap<FileId, Vec<(String, String)>>,
    ) {
        self.names = names.into_iter().collect();
        self.imports = imports;
        self.locals.clear();
        self.generated.clear();
        self.copy_notes.clear();
    }
    /// The surface path of Core W item `core`, when elaboration renamed it.
    pub fn surface_name(&self, core: &str) -> Option<&str> {
        self.names.get(core).map(String::as_str)
    }
    /// Whether elaboration renamed any Core W item name (`set_names`).
    pub(super) fn has_names(&self) -> bool {
        !self.names.is_empty()
    }
    /// How messages name the capabilities elaboration generated in item `item` (`set_locals`).
    pub(super) fn locals(&self, item: ItemId) -> &[(String, String)] {
        self.locals.get(&item).map_or(&[], Vec::as_slice)
    }
    /// The locals and call arguments elaboration generated in item `item` (`set_generated`).
    pub(super) fn generated(&self, item: ItemId) -> &[Generated] {
        self.generated.get(&item).map_or(&[], Vec::as_slice)
    }
    /// The surface path of Core W item name `core`: elaboration's (`surface_name`), else, for a
    /// name no item of the program has (a stale `.iface` entry's), the path it spells by the
    /// names that are: `{head}__{method}` the method of a known `head`, `{name}__{module…}` an
    /// item of a module some known item is of. `None` for any other word.
    pub(super) fn surface_path(&self, core: &str) -> Option<std::borrow::Cow<'_, str>> {
        use std::borrow::Cow;
        if let Some(p) = self.surface_name(core) {
            return Some(Cow::Borrowed(p));
        }
        let (head, method) = core.rsplit_once("__")?;
        if let Some(ty) = self.surface_name(head) {
            return Some(Cow::Owned(format!("{ty}::{method}")));
        }
        let (name, suffix) = core.split_once("__")?;
        let module = self.names.iter().find_map(|(c, path)| {
            let item = c.strip_suffix(suffix)?.strip_suffix("__")?;
            let module = path.strip_suffix(item)?;
            Some(module.strip_suffix("::").unwrap_or(module))
        })?;
        Some(Cow::Owned(match module {
            "" => name.to_string(),
            m => format!("{m}::{name}"),
        }))
    }
    /// Item path `path` as file `file` writes it: from the longest imported path it starts
    /// with, replaced by its binding, else whole.
    pub(super) fn as_imported<'a>(
        &'a self,
        file: FileId,
        path: &'a str,
    ) -> std::borrow::Cow<'a, str> {
        let file = match file {
            FileId::USER if self.surface => FileId::ENTRY,
            f => f,
        };
        let under = |p: &str| {
            let rest = path.strip_prefix(p)?;
            (rest.is_empty() || rest.starts_with("::")).then_some(rest)
        };
        let best = (self.imports.get(&file).into_iter().flatten())
            .filter_map(|(p, bound)| Some((p.len(), bound, under(p)?)))
            .max_by_key(|&(len, ..)| len);
        match best {
            Some((_, bound, "")) => std::borrow::Cow::Borrowed(bound),
            Some((_, bound, rest)) => std::borrow::Cow::Owned(format!("{bound}{rest}")),
            None => std::borrow::Cow::Borrowed(path),
        }
    }
    /// Records how messages name the capabilities elaboration generated in item `item`.
    pub fn set_locals(&mut self, item: ItemId, names: Vec<(String, String)>) {
        self.locals.insert(item, names);
    }
    /// Records how messages name the locals and call arguments elaboration generated in item
    /// `item`.
    pub fn set_generated(&mut self, item: ItemId, generated: Vec<Generated>) {
        self.generated.insert(item, generated);
    }
    /// Records the note diagnostics in copy `item` carry (`copy_note`).
    pub fn set_copy_note(&mut self, item: ItemId, note: String) {
        self.copy_notes.insert(item, note);
    }
    /// The note a diagnostic at `at` carries when `at` lies in a copy of a row-generic item:
    /// which item, at which rows, the copy is.
    pub fn copy_note(&self, at: Span) -> Option<&str> {
        self.copy_notes.get(&at.item).map(String::as_str)
    }
    /// Whether the program is a surface program, elaborated rather than parsed as Core W.
    pub fn surface(&self) -> bool {
        self.surface
    }
    /// Whether the call at `at` is a method call `x.m(…)` (`Generated::Method`), whose
    /// argument 1, the receiver, its parentheses do not hold.
    pub fn method_call(&self, at: Span) -> bool {
        (self.generated.get(&at.item).into_iter().flatten())
            .any(|g| matches!(g, Generated::Method { at: call } if self.same(*call, at)))
    }
    /// Whether `at` lies inside a `wrapping { … }` block (`Generated::Wrapping`), where the
    /// surface's `-` is the wrapping operator.
    pub fn in_wrapping(&self, at: Span) -> bool {
        let whole = |s: Span| (s.file, self.offset(s), self.offset_hi(s));
        let (file, lo, hi) = whole(at);
        (self.generated.get(&at.item).into_iter().flatten()).any(|g| match g {
            Generated::Wrapping { at: block } => {
                let (f, blo, bhi) = whole(*block);
                f == file && blo <= lo && hi <= bhi
            }
            _ => false,
        })
    }
    /// How the call at `at` names its callee where it is a call `f(a…)` of a value
    /// (`Generated::Callee`), whose method `call` and argument 1 the checker names.
    pub fn callee_call(&self, at: Span) -> Option<&str> {
        (self.generated.get(&at.item).into_iter().flatten()).find_map(|g| match g {
            Generated::Callee { at: call, callee } if self.same(*call, at) => Some(callee.as_str()),
            _ => None,
        })
    }
    /// The lockstep `for` source whose generated reads are at `at` (`Generated::Lockstep`).
    pub fn lockstep(&self, at: Span) -> Option<&Lockstep> {
        (self.generated.get(&at.item).into_iter().flatten()).find_map(|g| match g {
            Generated::Lockstep(l) if self.same(l.site, at) => Some(&**l),
            _ => None,
        })
    }
    /// The expression messages show for `at`: the source a generated read at `at` reads, else
    /// `at` itself.
    pub fn shown_span(&self, at: Span) -> Span {
        self.lockstep(at).map_or(at, |l| l.source)
    }
    /// Whether `a` and `b` cover the same text: a span lowering recorded is file-absolute, the
    /// checker's is from its item's anchor.
    pub(super) fn same(&self, a: Span, b: Span) -> bool {
        let whole = |s: Span| (s.file, self.offset(s), self.offset_hi(s));
        whole(a) == whole(b)
    }
    /// The text `span` covers.
    pub fn slice(&self, span: Span) -> Option<&str> {
        let text = &self.source(span.file)?.text;
        text.get(self.offset(span) as usize..self.offset_hi(span) as usize)
    }
    /// The registered files, in the order they were added.
    pub fn files(&self) -> impl Iterator<Item = FileId> + '_ {
        self.files.iter().map(|(f, _)| *f)
    }
    fn source(&self, id: FileId) -> Option<&Source> {
        self.files.iter().find(|(f, _)| *f == id).map(|(_, s)| s)
    }
    /// The byte offset in its file where `span` starts; an unregistered item anchors at 0.
    pub fn offset(&self, span: Span) -> u32 {
        self.anchor(span.item) + span.lo
    }
    fn offset_hi(&self, span: Span) -> u32 {
        self.anchor(span.item) + span.hi
    }
    fn anchor(&self, item: ItemId) -> u32 {
        let i = item.index().checked_sub(1);
        i.and_then(|i| self.anchors.get(i)).copied().unwrap_or(0)
    }
    /// The file's display name; `<prelude>` or `<unknown>` for unregistered files. A surface
    /// program has no Core W file: its whole-program spans (`Span::default()`) name the entry.
    pub fn name(&self, id: FileId) -> &str {
        let id = match id {
            FileId::USER if self.surface => FileId::ENTRY,
            id => id,
        };
        match (self.source(id), id) {
            (Some(s), _) => &s.name,
            (None, FileId::Prelude) => PRELUDE_NAME,
            (None, FileId::User(_)) => "<unknown>",
        }
    }
    /// Where `span` starts; `0:0` for `Span::default()` and for a span of an unregistered file.
    pub fn loc(&self, span: Span) -> Loc {
        match self.source(span.file).filter(|_| span != Span::default()) {
            Some(s) => s.loc_of(self.offset(span)),
            None => Loc::UNKNOWN,
        }
    }
    /// `name:line:col` of `span`.
    pub fn at(&self, span: Span) -> String {
        format!("{}:{}", self.name(span.file), self.loc(span))
    }
    /// Where `span` starts as a run's output names a point of the program: `line:col` in the
    /// entry file (Core W, or the surface file elaborated into it), which needs no name, and
    /// `name:line:col` in a module file or the prelude.
    pub fn site(&self, span: Span) -> String {
        let at = self.loc(span);
        match span.file {
            FileId::Prelude => format!("{PRELUDE_NAME}:{at}"),
            FileId::USER | FileId::ENTRY => at.to_string(),
            FileId::User(_) => format!("{}:{at}", self.name(span.file)),
        }
    }
    /// The file, start and end locations of `span`.
    pub fn range(&self, span: Span) -> (FileId, Loc, Loc) {
        match self.source(span.file).filter(|_| span != Span::default()) {
            Some(s) => {
                let start = s.loc_of(self.offset(span));
                (span.file, start, s.loc_of(self.offset_hi(span)))
            }
            None => (span.file, Loc::UNKNOWN, Loc::UNKNOWN),
        }
    }
    /// The bytes of 1-based line `line` of `file`, without its newline, anchored at the file's
    /// start; `None` past the end.
    pub fn line(&self, file: FileId, line: u32) -> Option<Span> {
        let (lo, hi) = self.source(file)?.line(line)?;
        Some(Span {
            file,
            item: ItemId::FILE,
            lo,
            hi,
        })
    }
    /// The text of `file`, if registered.
    pub fn text(&self, file: FileId) -> Option<&str> {
        self.source(file).map(|s| s.text.as_str())
    }
    /// A value holding spans, rendered with them resolved.
    pub fn show<'a, T: Render + ?Sized>(&'a self, value: &'a T) -> Shown<'a, T> {
        Shown(self, value)
    }
}

/// Rendering of a value whose spans only a `SourceMap` can turn into lines and file names.
pub trait Render {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result;
}

/// `SourceMap::show`'s `Display` adapter.
pub struct Shown<'a, T: ?Sized>(&'a SourceMap, &'a T);

impl<T: Render + ?Sized> fmt::Display for Shown<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.1.render(self.0, f)
    }
}
