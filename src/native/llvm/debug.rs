//! Debug locations for the emitted IR: one compile unit, a subprogram per function and one
//! `DILocation` per source position a statement records (`Stmt::Loc`), as LLVM metadata.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::Path;

use super::write_llvm_bytes;
use crate::native::{LocKind, Locations, OptLevel};
use crate::syntax::{FileId, Span};

/// The metadata ids below this one are the branch weights (`!0`, `!1`) and `!unpredictable`'s
/// empty node (`!2`).
const FIRST_ID: u32 = 3;

/// A function's subprogram: its metadata id, its file and its first line.
#[derive(Clone, Copy)]
pub(super) struct Sub {
    pub id: u32,
    file: FileId,
    line: u32,
}

/// The module's debug metadata as it is built: each node's text, numbered from `FIRST_ID`.
pub(super) struct Meta<'a> {
    locs: Locations<'a>,
    nodes: String,
    next: u32,
    cu: u32,
    routine: u32,
    files: HashMap<FileId, u32>,
    /// Per subprogram, the lexical block file its code from another file is scoped in.
    scopes: HashMap<(u32, FileId), u32>,
    lines: HashMap<(u32, u32, u32), u32>,
}

impl<'a> Meta<'a> {
    pub fn new(locs: Locations<'a>) -> Self {
        let mut m = Meta {
            locs,
            nodes: String::new(),
            next: FIRST_ID,
            cu: 0,
            routine: 0,
            files: HashMap::new(),
            scopes: HashMap::new(),
            lines: HashMap::new(),
        };
        let file = m.file(FileId::USER);
        let kind = match locs.kind {
            LocKind::LineTables => "LineTablesOnly",
            LocKind::Remarks => "NoDebug",
        };
        let producer = concat!("weir ", env!("CARGO_PKG_VERSION"));
        m.cu = m.node(format_args!(
            "distinct !DICompileUnit(language: DW_LANG_C, file: !{file}, producer: \"{producer}\", isOptimized: {}, runtimeVersion: 0, emissionKind: {kind})",
            locs.opt == OptLevel::O2
        ));
        m.routine = m.node(format_args!("!DISubroutineType(types: !{{}})"));
        m
    }

    fn node(&mut self, body: std::fmt::Arguments<'_>) -> u32 {
        let id = self.next;
        self.next += 1;
        let _ = writeln!(self.nodes, "!{id} = {body}");
        id
    }

    /// The `DIFile` of `file`; a std file names its read-only copy on disk, which a debugger
    /// can open (`stdlib::disk_path`).
    fn file(&mut self, file: FileId) -> u32 {
        if let Some(&id) = self.files.get(&file) {
            return id;
        }
        let name = self.locs.sources.name(file);
        let disk = crate::stdlib::is_std(Path::new(name))
            .then(|| crate::stdlib::disk_path(Path::new(name)).ok())
            .flatten();
        let name = disk.as_deref().map_or(name.into(), Path::to_string_lossy);
        let dir = std::env::current_dir().unwrap_or_default();
        let mut text = String::from("!DIFile(filename: \"");
        write_llvm_bytes(&mut text, name.as_bytes());
        text.push_str("\", directory: \"");
        write_llvm_bytes(&mut text, dir.as_os_str().as_encoded_bytes());
        text.push_str("\")");
        let id = self.node(format_args!("{text}"));
        self.files.insert(file, id);
        id
    }

    /// The subprogram of function `name`, at `at`, its first recorded position (else the
    /// program's file at line 0).
    pub fn subprogram(&mut self, name: &str, at: Option<Span>) -> Sub {
        let file = at.map_or(FileId::USER, |s| s.file);
        let line = at.map_or(0, |s| self.locs.sources.loc(s).line);
        self.sub_node(name, file, line, "", "DISPFlagLocalToUnit | ")
    }

    /// The subprogram of `name`, a function the backend generates around a call of the one
    /// `of` describes (C `main` around the entry, a step function's direct step): artificial,
    /// at `of`'s first line, so code LLVM inlines into it keeps its own lines under a call at
    /// that item, and the wrapper's own code (the runtime's start, the result's print) reads as
    /// the item it runs rather than as line 0, which symbolizers print as no line. C `main`
    /// is `external`, every other function local to the unit.
    pub fn wrapper(&mut self, name: &str, of: Sub, external: bool) -> Sub {
        let local = if external {
            ""
        } else {
            "DISPFlagLocalToUnit | "
        };
        self.sub_node(name, of.file, of.line, "flags: DIFlagArtificial, ", local)
    }

    /// A subprogram node: `flags` its `DIFlags` field (with its separator) or empty, `local`
    /// its `DISPFlagLocalToUnit` (with its separator) or empty.
    fn sub_node(
        &mut self,
        name: &str,
        file_id: FileId,
        line: u32,
        flags: &str,
        local: &str,
    ) -> Sub {
        let file = self.file(file_id);
        let optimized = match self.locs.opt {
            OptLevel::O0 => "",
            OptLevel::O2 => " | DISPFlagOptimized",
        };
        let (cu, routine) = (self.cu, self.routine);
        let id = self.node(format_args!(
            "distinct !DISubprogram(name: \"{name}\", scope: !{file}, file: !{file}, line: {line}, type: !{routine}, scopeLine: {line}, {flags}spFlags: {local}DISPFlagDefinition{optimized}, unit: !{cu})"
        ));
        Sub {
            id,
            file: file_id,
            line,
        }
    }

    /// The location of `sub`'s first line, for its code before any recorded position.
    pub fn entry(&mut self, sub: Sub) -> u32 {
        self.line(sub.id, sub.line, 0)
    }

    /// The location of `span` in `sub`'s code: in a lexical block file when `span` is in
    /// another file than `sub`'s.
    pub fn at(&mut self, sub: Sub, span: Span) -> u32 {
        let loc = self.locs.sources.loc(span);
        let scope = if span.file == sub.file {
            sub.id
        } else if let Some(&s) = self.scopes.get(&(sub.id, span.file)) {
            s
        } else {
            let file = self.file(span.file);
            let s = self.node(format_args!(
                "!DILexicalBlockFile(scope: !{}, file: !{file}, discriminator: 0)",
                sub.id
            ));
            self.scopes.insert((sub.id, span.file), s);
            s
        };
        self.line(scope, loc.line, loc.col)
    }

    fn line(&mut self, scope: u32, line: u32, col: u32) -> u32 {
        if let Some(&id) = self.lines.get(&(scope, line, col)) {
            return id;
        }
        let id = self.node(format_args!(
            "!DILocation(line: {line}, column: {col}, scope: !{scope})"
        ));
        self.lines.insert((scope, line, col), id);
        id
    }

    /// Appends the named metadata, the module flags debug info needs, and every node.
    ///
    /// The unit is DWARF 4: at DWARF 5 LLVM gives a unit whose functions are all in its own file
    /// a file table of that file 0 alone, which binutils' `addr2line` (2.47) reports as `DWARF
    /// error: mangled line number section (bad file number)`, as it does for clang's one-file C
    /// units, where at DWARF 4 the file is file 1 and it reads the table quietly.
    pub fn finish(mut self, out: &mut String) {
        let dwarf = self.node(format_args!("!{{i32 7, !\"Dwarf Version\", i32 4}}"));
        let version = self.node(format_args!("!{{i32 2, !\"Debug Info Version\", i32 3}}"));
        let _ = writeln!(out, "!llvm.dbg.cu = !{{!{}}}", self.cu);
        let _ = writeln!(out, "!llvm.module.flags = !{{!{dwarf}, !{version}}}");
        out.push_str(&self.nodes);
    }
}
