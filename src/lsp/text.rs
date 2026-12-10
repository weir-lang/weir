//! A document's text as the protocol addresses it: LSP positions (0-based lines, UTF-16
//! columns) to and from byte offsets (`Lines`, per file `FileLines`), the one change between two
//! texts and the positions it maps (`Edit`), and the identifier at an offset.

use std::collections::HashMap;

use crate::diagnostics::Location;
use crate::json::Json;
use crate::syntax::{self, FileId, Loc, Span};

pub(super) fn position(line: u32, character: u32) -> Json {
    Json::obj([
        ("line", Json::Int(i64::from(line))),
        ("character", Json::Int(i64::from(character))),
    ])
}

pub(super) fn position_range(start: Json, end: Json) -> Json {
    Json::obj([("start", start), ("end", end)])
}

/// A text with where each of its lines starts (line 1 after a BOM, as `SourceMap` counts), so a
/// position conversion is a binary search and a scan of one line, not of the text before it:
/// built once per text a request converts positions of.
pub(super) struct Lines<'t> {
    text: &'t str,
    starts: Vec<u32>,
}

impl<'t> Lines<'t> {
    pub(super) fn new(text: &'t str) -> Self {
        let first = text
            .strip_prefix('\u{feff}')
            .map_or(0, |_| '\u{feff}'.len_utf8() as u32);
        let newlines = (text.bytes().enumerate())
            .filter(|&(_, b)| b == b'\n')
            .map(|(i, _)| i as u32 + 1);
        Lines {
            text,
            starts: std::iter::once(first).chain(newlines).collect(),
        }
    }

    /// `syntax::loc_at`: the 1-based line and character column of byte `byte`; `0:0` when it is
    /// not a char boundary of the text.
    fn loc_at(&self, byte: u32) -> Loc {
        if self.text.get(..byte as usize).is_none() {
            return Loc::UNKNOWN;
        }
        let line = self.starts.partition_point(|&s| s <= byte).max(1);
        let start = self.starts[line - 1];
        match self.text.get(start.min(byte) as usize..byte as usize) {
            Some(before) => Loc {
                line: line as u32,
                col: before.chars().count() as u32 + 1,
            },
            None => Loc::UNKNOWN,
        }
    }

    /// Line `line` (1-based), without its newline, and the byte offset it starts at.
    fn line_of(&self, line: u32) -> Option<(u32, &'t str)> {
        let start = *self.starts.get((line as usize).checked_sub(1)?)?;
        let rest = &self.text[start as usize..];
        Some((start, rest.split('\n').next().unwrap_or("")))
    }

    /// The LSP position (0-based line, UTF-16 column) of `loc` (as `SourceMap` counts).
    fn loc_pos(&self, loc: Loc) -> Json {
        let units = self.line_of(loc.line).map_or(0, |(_, l)| {
            let chars = l.chars().take(loc.col.saturating_sub(1) as usize);
            chars.map(char::len_utf16).sum::<usize>() as u32
        });
        position(loc.line.saturating_sub(1), units)
    }

    /// The LSP range of diagnostic location `l`.
    pub(super) fn loc_range(&self, l: &Location) -> Json {
        let at = |line, col| self.loc_pos(Loc { line, col });
        position_range(at(l.line, l.col), at(l.end_line, l.end_col))
    }

    /// The LSP position of byte `offset`, a char boundary of the text.
    pub(super) fn offset_pos(&self, offset: u32) -> Json {
        self.loc_pos(self.loc_at(offset))
    }

    /// The byte offset of the LSP position `(line0, units)`, clamped to its line.
    pub(super) fn lsp_offset(&self, line0: u32, units: u32) -> Option<u32> {
        let (start, line) = self.line_of(line0 + 1)?;
        let mut seen = 0;
        let mut bytes = 0;
        for ch in line.chars() {
            if seen >= units {
                break;
            }
            seen += ch.len_utf16() as u32;
            bytes += ch.len_utf8() as u32;
        }
        Some(start + bytes)
    }

    /// `offset`, or the next byte when a `'` is there: a loop label is named after its quote.
    pub(super) fn past_quote(&self, offset: u32) -> u32 {
        offset + u32::from(self.text.as_bytes().get(offset as usize) == Some(&b'\''))
    }

    /// The LSP range of bytes `lo..hi`, char boundaries of the text.
    pub(super) fn offsets_range(&self, lo: u32, hi: u32) -> Json {
        position_range(self.offset_pos(lo), self.offset_pos(hi))
    }

    /// The text of bytes `lo..hi`; empty when they are not char boundaries of the text in order.
    pub(super) fn slice(&self, lo: u32, hi: u32) -> &'t str {
        self.text.get(lo as usize..hi as usize).unwrap_or("")
    }

    /// The LSP range of `span`; `None` when the span does not lie in the text.
    pub(super) fn span_range(&self, span: Span) -> Option<Json> {
        let text = self.text;
        let (lo, hi) = (span.lo as usize, span.hi as usize);
        if lo > hi || hi > text.len() || !text.is_char_boundary(lo) || !text.is_char_boundary(hi) {
            return None;
        }
        Some(self.offsets_range(span.lo, span.hi))
    }
}

/// The [`Lines`] of each file of a source map a request converts positions in, each built on
/// its first use.
pub(super) struct FileLines<'a> {
    sm: &'a syntax::SourceMap,
    by_file: HashMap<FileId, Lines<'a>>,
}

impl<'a> FileLines<'a> {
    pub(super) fn new(sm: &'a syntax::SourceMap) -> Self {
        FileLines {
            sm,
            by_file: HashMap::new(),
        }
    }

    /// The lines of `file`'s text; `None` when the source map has no text for it.
    pub(super) fn of(&mut self, file: FileId) -> Option<&Lines<'a>> {
        let sm = self.sm;
        match self.by_file.entry(file) {
            std::collections::hash_map::Entry::Occupied(e) => Some(e.into_mut()),
            std::collections::hash_map::Entry::Vacant(e) => {
                Some(e.insert(Lines::new(sm.text(file)?)))
            }
        }
    }
}

/// The one change between two texts of a document: their common prefix and suffix, in bytes.
/// Positions in either map across it; the changed middle maps nowhere.
#[derive(Clone, Copy)]
pub(super) struct Edit {
    old_len: u32,
    new_len: u32,
    prefix: u32,
    suffix: u32,
}

impl Edit {
    pub(super) fn between(old: &str, new: &str) -> Edit {
        let mut prefix = old
            .bytes()
            .zip(new.bytes())
            .take_while(|(a, b)| a == b)
            .count();
        while prefix > 0 && !(old.is_char_boundary(prefix) && new.is_char_boundary(prefix)) {
            prefix -= 1;
        }
        let room = old.len().min(new.len()) - prefix;
        let mut suffix = (old.bytes().rev())
            .zip(new.bytes().rev())
            .take(room)
            .take_while(|(a, b)| a == b)
            .count();
        while suffix > 0
            && !(old.is_char_boundary(old.len() - suffix)
                && new.is_char_boundary(new.len() - suffix))
        {
            suffix -= 1;
        }
        Edit {
            old_len: old.len() as u32,
            new_len: new.len() as u32,
            prefix: prefix as u32,
            suffix: suffix as u32,
        }
    }

    /// The lengths of the text `from_old` names, and of the text it maps to.
    fn lens(&self, from_old: bool) -> (u32, u32) {
        if from_old {
            (self.old_len, self.new_len)
        } else {
            (self.new_len, self.old_len)
        }
    }

    /// The offset `off` of the text `from_old` names, as an offset of the other text; `None` in
    /// the changed middle.
    pub(super) fn map_offset(&self, off: u32, from_old: bool) -> Option<u32> {
        let (from, to) = self.lens(from_old);
        if off <= self.prefix {
            Some(off)
        } else if off + self.suffix >= from {
            Some((i64::from(off) + i64::from(to) - i64::from(from)) as u32)
        } else {
            None
        }
    }

    /// The span `span` of the text `from_old` names, as a span of the other text; `None` when it
    /// reaches into the changed middle.
    pub(super) fn map_span(&self, span: Span, from_old: bool) -> Option<Span> {
        let (from, _) = self.lens(from_old);
        if span.hi <= self.prefix {
            Some(span)
        } else if span.lo + self.suffix >= from {
            Some(Span {
                lo: self.map_offset(span.lo, from_old)?,
                hi: self.map_offset(span.hi, from_old)?,
                ..span
            })
        } else {
            None
        }
    }
}

/// The identifier of `text` that holds byte `offset` or ends there; empty when there is none.
pub(super) fn word_at(text: &str, offset: u32) -> &str {
    let word = |c: &u8| c.is_ascii_alphanumeric() || *c == b'_';
    let (b, at) = (text.as_bytes(), (offset as usize).min(text.len()));
    let lo = at - b[..at].iter().rev().take_while(|c| word(c)).count();
    let hi = at + b[at..].iter().take_while(|c| word(c)).count();
    &text[lo..hi]
}
