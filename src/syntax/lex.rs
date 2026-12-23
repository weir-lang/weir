//! The Core W lexer, and the scanners the surface lexer shares.

use std::fmt;

use super::*;

// Scanners shared by this lexer and the surface lexer.

pub(crate) fn word_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

/// The end of the identifier characters from `i` on.
pub(crate) fn word_end(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
        i += 1;
    }
    i
}

/// The end of the name after the `'` or `?` at `i`, when one follows it directly.
pub(crate) fn sigil_name_end(b: &[u8], i: usize) -> Option<usize> {
    b.get(i + 1)
        .is_some_and(|c| word_start(*c))
        .then(|| word_end(b, i + 2))
}

/// What stands before the name of a raw identifier. Declared here, as whatever `pub(crate)` this
/// file reads must be: tests/selfhost.rs compiles it alone over the library's public names.
pub(crate) const RAW: &str = "r#";

/// The name `written`, an identifier of Core W source, spells: without its `r#` when it is raw.
pub(crate) fn plain_name(written: &str) -> &str {
    written.strip_prefix(RAW).unwrap_or(written)
}

/// The start of the name of the raw identifier `r#name` at `i`, when one is there.
pub(crate) fn raw_name_start(b: &[u8], i: usize) -> Option<usize> {
    let name = i + RAW.len();
    (b[i..].starts_with(RAW.as_bytes()) && b.get(name).is_some_and(|c| word_start(*c)))
        .then_some(name)
}

/// The end of the number at `i` (its digits, then a `.` and digits, then an exponent, each
/// optional but the first; or a radix prefix `0x`, `0o`, `0b` and its digits), of the suffix
/// word directly after it (equal if none), and whether it has a fraction or an exponent
/// (R-FloatLit). Digits may be separated by `_`; `int_value` and `float_text` read them.
pub(crate) fn number_end(b: &[u8], mut i: usize) -> (usize, usize, bool) {
    let run = |b: &[u8], mut i: usize, digit: fn(&u8) -> bool| {
        while i < b.len() && (digit(&b[i]) || b[i] == b'_') {
            i += 1;
        }
        i
    };
    let is_digit = |j: usize| b.get(j).is_some_and(u8::is_ascii_digit);
    let suffix = |i: usize| {
        if i < b.len() && word_start(b[i]) {
            word_end(b, i)
        } else {
            i
        }
    };
    if b.get(i) == Some(&b'0') {
        // Octal and binary scan every decimal digit, so `0b12` is one bad literal, not two.
        let digit: Option<fn(&u8) -> bool> = match b.get(i + 1) {
            Some(b'x') => Some(u8::is_ascii_hexdigit),
            Some(b'o' | b'b') => Some(u8::is_ascii_digit),
            _ => None,
        };
        if let Some(digit) = digit {
            let end = run(b, i + 2, digit);
            return (end, suffix(end), false);
        }
    }
    i = run(b, i, u8::is_ascii_digit);
    let mut float = false;
    if b.get(i) == Some(&b'.') && is_digit(i + 1) {
        i = run(b, i + 1, u8::is_ascii_digit);
        float = true;
    }
    if matches!(b.get(i), Some(b'e' | b'E')) {
        let sign = usize::from(matches!(b.get(i + 1), Some(b'+' | b'-')));
        if is_digit(i + 1 + sign) {
            i = run(b, i + 1 + sign, u8::is_ascii_digit);
            float = true;
        }
    }
    (i, suffix(i), float)
}

/// The value of integer literal `text` (`number_end`'s digits, prefix included): decimal, or
/// hexadecimal, octal or binary after `0x`, `0o`, `0b`, with `_` anywhere after the first
/// character; `Err` says what is wrong with it.
pub(crate) fn int_value(text: &str) -> Result<u64, String> {
    let (radix, digits, name) = match text.get(..2) {
        Some("0x") => (16, &text[2..], "a hexadecimal"),
        Some("0o") => (8, &text[2..], "an octal"),
        Some("0b") => (2, &text[2..], "a binary"),
        _ => (10, text, "a decimal"),
    };
    let clean: String = digits.chars().filter(|&c| c != '_').collect();
    if clean.is_empty() {
        return Err(format!("{name} literal needs a digit after its prefix"));
    }
    if let Some(bad) = clean.chars().find(|c| !c.is_digit(radix)) {
        return Err(format!("`{bad}` is not {name} digit"));
    }
    u64::from_str_radix(&clean, radix).map_err(|_| "integer literal out of range".to_string())
}

/// Float literal `text` without its `_` separators, as the float parser reads it.
pub(crate) fn float_text(text: &str) -> String {
    text.chars().filter(|&c| c != '_').collect()
}

/// The end of the block comment `/* … */` opened at `i`, past its `*/`; block comments nest,
/// so commenting out code that holds one works. `Err` when one is still open at the end.
pub(crate) fn block_comment_end(b: &[u8], mut i: usize) -> Result<usize, usize> {
    let mut depth = 0usize;
    while i < b.len() {
        if b[i..].starts_with(b"/*") {
            depth += 1;
            i += 2;
        } else if b[i..].starts_with(b"*/") {
            depth -= 1;
            i += 2;
            if depth == 0 {
                return Ok(i);
            }
        } else {
            i += 1;
        }
    }
    Err(b.len())
}

/// The index of the quote closing the string literal opened at `start`, stepping over each
/// escape; `Err` holds where an unterminated literal stops (a newline or the end).
pub(crate) fn string_end(b: &[u8], start: usize) -> Result<usize, usize> {
    let mut i = start + 1;
    while i < b.len() && b[i] != b'\n' {
        match b[i] {
            b'"' => return Ok(i),
            b'\\' if b.get(i + 1).is_some_and(|c| *c != b'\n') => i += 2,
            _ => i += 1,
        }
    }
    Err(i.min(b.len()))
}

/// The byte the one-character escape `\e` stands for in a string or byte literal.
pub(crate) fn escape_byte(e: u8) -> Option<u8> {
    Some(match e {
        b'n' => b'\n',
        b'r' => b'\r',
        b't' => b'\t',
        b'0' => 0,
        b'\\' | b'"' => e,
        _ => return None,
    })
}

/// The byte offset past the `n` characters of `s` from byte `from`, or the end of `s`.
fn past_chars(s: &str, from: usize, n: usize) -> usize {
    from + s[from..].chars().take(n).map(char::len_utf8).sum::<usize>()
}

/// Decodes the body of a string literal (decisions 389, 4036): any character of the UTF-8 source,
/// `\n \r \t \0 \\ \"`, `\xHH` with `HH` in `00`–`7F` and `\u{H…}` naming a Unicode scalar value
/// in one to six hex digits, so the value stays UTF-8. Errors give the byte range of the bad
/// escape's `\` and the character after it.
pub fn decode_str(body: &str) -> Result<String, (std::ops::Range<usize>, &'static str)> {
    decode_text(body, false)
}

/// Decodes a text piece of an interpolated literal (surface.md §2, decision 4042): as
/// `decode_str`, and `{{`, `}}` stand for `{`, `}`; a lone brace, which the surface lexer
/// reports, stands for itself.
pub fn decode_interp(body: &str) -> Result<String, (std::ops::Range<usize>, &'static str)> {
    decode_text(body, true)
}

fn decode_text(body: &str, braces: bool) -> Result<String, (std::ops::Range<usize>, &'static str)> {
    let b = body.as_bytes();
    let mut out = String::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if braces && matches!(b[i], b'{' | b'}') {
            out.push(char::from(b[i]));
            i += if b.get(i + 1) == Some(&b[i]) { 2 } else { 1 };
            continue;
        }
        // A CR before a newline is the line end of a CRLF source, not text (rustc reads CRLF as
        // LF); a CR elsewhere is a character of the text.
        if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        if b[i] != b'\\' {
            let ch = body[i..].chars().next().unwrap_or_default();
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }
        if b.get(i + 1) == Some(&b'x') {
            let hex = |d: Option<&u8>| d.and_then(|c| (*c as char).to_digit(16));
            match (hex(b.get(i + 2)), hex(b.get(i + 3))) {
                (Some(h), Some(l)) if h * 16 + l < 0x80 => {
                    out.push(char::from_u32(h * 16 + l).unwrap_or_default());
                    i += 4;
                    continue;
                }
                _ => {
                    return Err((
                        i..past_chars(body, i, 2),
                        "`\\x` takes two hex digits in `00`–`7F`",
                    ));
                }
            }
        }
        if b.get(i + 1) == Some(&b'u') {
            let digits = (b.get(i + 2) == Some(&b'{'))
                .then(|| body[i + 3..].find('}'))
                .flatten()
                .map(|n| &body[i + 3..i + 3 + n]);
            match digits
                .filter(|d| (1..=6).contains(&d.len()))
                .and_then(|d| u32::from_str_radix(d, 16).ok())
                .and_then(char::from_u32)
            {
                Some(c) => {
                    out.push(c);
                    i += 4 + digits.map_or(0, str::len);
                    continue;
                }
                None => {
                    return Err((
                        i..past_chars(body, i, 2),
                        "`\\u{…}` takes one to six hex digits naming a Unicode scalar value",
                    ));
                }
            }
        }
        let Some(v) = b.get(i + 1).and_then(|e| escape_byte(*e)) else {
            return Err((
                i..past_chars(body, i, 2),
                "unknown string escape (`\\n \\r \\t \\0 \\\\ \\\" \\xHH \\u{H…}`)",
            ));
        };
        out.push(char::from(v));
        i += 2;
    }
    Ok(out)
}

/// The literal body of `s` (between its quotes) that `decode_str` reads back as `s`.
pub fn encode_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                _ = fmt::Write::write_fmt(&mut out, format_args!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

/// Decodes the body of a byte-string literal `b"…"` (decision 4298): a printable ASCII
/// character (space to `~`) other than `"` and `\` stands for its byte, as does a newline of a
/// literal spanning lines (the surface's; Core W's is one line), and the escapes are a byte
/// literal's, `\n \r \t \0 \\ \' \"` and `\xHH` with `HH` in `00`–`FF`. Any other character, a
/// non-ASCII one or a tab included, is an error naming the byte range it spans in `body`, so a
/// value is exactly the bytes the literal spells.
pub fn decode_bytes(body: &str) -> Result<Vec<u8>, (std::ops::Range<usize>, String)> {
    let b = body.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'\\' => {
                let hex = |d: Option<&u8>| d.and_then(|c| (*c as char).to_digit(16));
                let (v, len) = match b.get(i + 1) {
                    Some(b'x') => match (hex(b.get(i + 2)), hex(b.get(i + 3))) {
                        (Some(h), Some(l)) => (Some((h * 16 + l) as u8), 4),
                        _ => (None, 2),
                    },
                    Some(b'\'') => (Some(b'\''), 2),
                    Some(e) => (escape_byte(*e), 2),
                    None => (None, 1),
                };
                let Some(v) = v else {
                    let msg = "unknown byte string escape (`\\n \\r \\t \\0 \\\\ \\' \\\" \\xHH`)";
                    return Err((i..past_chars(body, i, 2), msg.to_string()));
                };
                out.push(v);
                i += len;
            }
            // A CR before a newline is the source's line end, not a byte (rustc reads CRLF as
            // LF), so a literal's bytes do not depend on how the file's lines end.
            b'\r' if b.get(i + 1) == Some(&b'\n') => i += 1,
            c @ (b' '..=b'~' | b'\n') if c != b'"' => {
                out.push(c);
                i += 1;
            }
            _ => {
                let ch = body[i..].chars().next().unwrap_or_default();
                let len = ch.len_utf8();
                let bytes: String = body.as_bytes()[i..i + len]
                    .iter()
                    .map(|x| format!("\\x{x:02x}"))
                    .collect();
                // A control character (a tab, a CR not before a newline) is named, not shown.
                let shown = match ch.is_control() {
                    true => format!("the control character U+{:04X}", u32::from(ch)),
                    false => format!("`{ch}`"),
                };
                let msg =
                    format!("a byte string holds printable ASCII only: write {shown} as `{bytes}`");
                return Err((i..i + len, msg));
            }
        }
    }
    Ok(out)
}

/// The literal body of `b` (between the quotes of `b"…"`) that `decode_bytes` reads back as `b`.
pub fn encode_bytes(b: &[u8]) -> String {
    let mut out = String::with_capacity(b.len());
    for &c in b {
        match c {
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0 => out.push_str("\\0"),
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b' '..=b'~' => out.push(char::from(c)),
            _ => _ = fmt::Write::write_fmt(&mut out, format_args!("\\x{c:02x}")),
        }
    }
    out
}

/// The character literal whose `'` is at `i` (R-Char): `Some(Ok((c, end)))`, `end` past its
/// closing quote; `Some(Err((end, why)))` for a malformed one, `end` where its text stops;
/// `None` when the `'` starts a label (`'outer`) instead. The body is one character of the UTF-8
/// source other than `'`, `\` and a newline, or a string literal's escape (`\n \r \t \0 \\ \'
/// \"`, `\xHH` in `00`–`7F`, `\u{H…}` naming a scalar value), so the value is a scalar value.
#[allow(clippy::type_complexity)]
pub(crate) fn char_literal(src: &str, i: usize) -> Option<Result<(char, usize), (usize, String)>> {
    let b = src.as_bytes();
    let body = i + 1;
    let line_end = |from: usize| {
        b[from..]
            .iter()
            .position(|&c| c == b'\n')
            .map_or(b.len(), |n| from + n)
    };
    let close = |c: char, at: usize| match b.get(at) {
        Some(b'\'') => Ok((c, at + 1)),
        _ => {
            let stop = b[at..].iter().position(|&c| matches!(c, b'\'' | b'\n'));
            match stop.map(|n| at + n) {
                Some(q) if b[q] == b'\'' => Err((
                    q + 1,
                    "a character literal holds one character; text of several is a string literal `\"…\"`"
                        .to_string(),
                )),
                _ => Err((line_end(at), "unterminated character literal".to_string())),
            }
        }
    };
    match *b.get(body)? {
        b'\'' => Some(Err((
            body + 1,
            "empty character literal: write one character between the quotes".to_string(),
        ))),
        b'\n' => None,
        b'\\' => {
            let hex = |d: Option<&u8>| d.and_then(|c| (*c as char).to_digit(16));
            let (c, len) = match b.get(body + 1) {
                Some(b'x') => match (hex(b.get(body + 2)), hex(b.get(body + 3))) {
                    (Some(h), Some(l)) if h * 16 + l < 0x80 => (char::from((h * 16 + l) as u8), 4),
                    _ => {
                        let msg = "`\\x` takes two hex digits in `00`–`7F`; write a code point past them as `\\u{…}`";
                        return Some(Err((
                            line_end(body).min(past_chars(src, body, 4)),
                            msg.to_string(),
                        )));
                    }
                },
                Some(b'u') => {
                    let digits = (b.get(body + 2) == Some(&b'{'))
                        .then(|| {
                            src[body + 3..]
                                .find(['}', '\n', '\''])
                                .map(|n| &src[body + 3..body + 3 + n])
                        })
                        .flatten()
                        .filter(|d| {
                            (1..=6).contains(&d.len()) && b.get(body + 3 + d.len()) == Some(&b'}')
                        });
                    let Some(d) = digits else {
                        let msg = "`\\u{…}` takes one to six hex digits between braces";
                        return Some(Err((line_end(body), msg.to_string())));
                    };
                    let end = body + 4 + d.len();
                    let Ok(v) = u32::from_str_radix(d, 16) else {
                        let msg = "`\\u{…}` takes one to six hex digits between braces";
                        return Some(Err((end, msg.to_string())));
                    };
                    match char::from_u32(v) {
                        Some(c) => (c, 4 + d.len()),
                        None if (0xD800..=0xDFFF).contains(&v) => {
                            let msg = format!(
                                "`\\u{{{d}}}` is a surrogate (`D800`–`DFFF`), which is no Unicode scalar value, so no `char`"
                            );
                            return Some(Err((end, msg)));
                        }
                        None => {
                            let msg = format!(
                                "`\\u{{{d}}}` is past `10FFFF`, the last Unicode scalar value, so no `char`"
                            );
                            return Some(Err((end, msg)));
                        }
                    }
                }
                Some(b'\'') => ('\'', 2),
                e => match e.and_then(|e| escape_byte(*e)) {
                    Some(v) => (char::from(v), 2),
                    None => {
                        let msg = "unknown character escape (`\\n \\r \\t \\0 \\\\ \\' \\\" \\xHH \\u{H…}`)";
                        return Some(Err((past_chars(src, body, 2), msg.to_string())));
                    }
                },
            };
            Some(close(c, body + len))
        }
        _ => {
            let c = src[body..].chars().next()?;
            let after = body + c.len_utf8();
            if b.get(after) == Some(&b'\'') {
                return Some(Ok((c, after + 1)));
            }
            match sigil_name_end(b, i) {
                // `'ab'` is a literal of two characters; `'ab` a label.
                Some(end) if b.get(end) != Some(&b'\'') => None,
                _ => Some(close(c, after)),
            }
        }
    }
}

/// The body of a character literal (between its quotes) that `char_literal` reads back as `c`:
/// the escapes of `\n \r \t \0 \\ \'`, `\xHH` for the other ASCII controls, else `c` itself.
pub fn encode_char(c: char) -> String {
    match c {
        '\n' => "\\n".into(),
        '\r' => "\\r".into(),
        '\t' => "\\t".into(),
        '\0' => "\\0".into(),
        '\\' => "\\\\".into(),
        '\'' => "\\'".into(),
        c if (c as u32) < 0x20 || c as u32 == 0x7f => format!("\\x{:02x}", c as u32),
        c => c.into(),
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) enum Tok {
    Ident(String),
    /// `r#name`: a name no word of the grammar matches (`raw`).
    Raw(String),
    Str(String),
    /// `b"…"`: its bytes (decision 4298).
    ByteStr(Vec<u8>),
    Int(i64),
    IntLit(u64, Option<IntTy>),
    /// `'a'` (R-Char).
    Char(char),
    /// A float literal's digits as written and its suffix (R-FloatLit).
    FloatLit(String, Option<FloatTy>),
    Sym(Sym),
    Label(String),
    /// `?name`, one token as a label is.
    Hole(String),
    Eof,
}

impl Tok {
    /// The name it spells, raw or bare, if it is one.
    pub(super) fn name(&self) -> Option<&str> {
        match self {
            Tok::Ident(s) | Tok::Raw(s) => Some(s),
            _ => None,
        }
    }
}

/// How parse errors name a token: `` `;` ``, `integer 1`, `end of input`.
impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) => write!(f, "`{s}`"),
            Tok::Raw(s) => write!(f, "`{RAW}{s}`"),
            Tok::Str(s) => write!(f, "string \"{s}\""),
            Tok::ByteStr(b) => write!(f, "byte string b\"{}\"", encode_bytes(b)),
            Tok::Int(n) => write!(f, "integer {n}"),
            Tok::IntLit(n, Some(t)) => write!(f, "integer {n}{t}"),
            Tok::IntLit(n, None) => write!(f, "integer {n}"),
            Tok::Char(c) => write!(f, "character '{}'", encode_char(*c)),
            Tok::FloatLit(s, Some(t)) => write!(f, "float {s}{t}"),
            Tok::FloatLit(s, None) => write!(f, "float {s}"),
            Tok::Sym(s) => write!(f, "`{}`", s.text()),
            Tok::Label(l) => write!(f, "`'{l}`"),
            Tok::Hole(h) => write!(f, "`?{h}`"),
            Tok::Eof => f.write_str("end of input"),
        }
    }
}

#[derive(Debug)]
pub struct ParseError {
    pub span: Span,
    pub msg: String,
    /// The machine-applicable edit that rewrites an old form into the one the message names
    /// (`bound` into `limit`, a function's `with B` and a `fn` type's `env B` into `within B`).
    pub fix: Option<Box<ParseFix>>,
}

/// Edits to the parsed file that remove a parse error, each replacing its span's text (an empty
/// span inserts); they preserve meaning, so they apply without asking.
#[derive(Debug)]
pub struct ParseFix {
    pub title: String,
    pub edits: Vec<(Span, String)>,
}

impl Render for ParseError {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: parse error: {}", sm.at(self.span), self.msg)
    }
}

pub(super) fn fail<T>(span: Span, msg: impl Into<String>) -> PResult<T> {
    Err(ParseError {
        span,
        msg: msg.into(),
        fix: None,
    })
}

/// `fail` with the fix that rewrites the old form at `span`.
pub(super) fn fail_fixed<T>(span: Span, msg: impl Into<String>, fix: ParseFix) -> PResult<T> {
    Err(ParseError {
        span,
        msg: msg.into(),
        fix: Some(Box::new(fix)),
    })
}

/// A symbol token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Sym {
    Arrow,
    FatArrow,
    Minus,
    WrapSub,
    Assign,
    EqEq,
    Bang,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    WrapAdd,
    Star,
    WrapMul,
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    Dot,
    Pipe,
    Hash,
    Amp,
}

impl Sym {
    pub(super) fn text(self) -> &'static str {
        match self {
            Sym::Arrow => "->",
            Sym::FatArrow => "=>",
            Sym::Minus => "-",
            Sym::WrapSub => "-%",
            Sym::Assign => "=",
            Sym::EqEq => "==",
            Sym::Bang => "!",
            Sym::Ne => "!=",
            Sym::Lt => "<",
            Sym::Le => "<=",
            Sym::Gt => ">",
            Sym::Ge => ">=",
            Sym::Plus => "+",
            Sym::WrapAdd => "+%",
            Sym::Star => "*",
            Sym::WrapMul => "*%",
            Sym::LBrace => "{",
            Sym::RBrace => "}",
            Sym::LParen => "(",
            Sym::RParen => ")",
            Sym::LBracket => "[",
            Sym::RBracket => "]",
            Sym::Comma => ",",
            Sym::Semi => ";",
            Sym::Colon => ":",
            Sym::Dot => ".",
            Sym::Pipe => "|",
            Sym::Hash => "#",
            Sym::Amp => "&",
        }
    }
}

/// The symbol token at the start of `b`, the longest that matches.
pub(super) fn sym_at(b: &[u8]) -> Option<Sym> {
    let next = b.get(1).copied();
    let pick = |c: u8, long: Sym, short: Sym| if next == Some(c) { long } else { short };
    Some(match b[0] {
        b'-' if next == Some(b'>') => Sym::Arrow,
        b'-' => pick(b'%', Sym::WrapSub, Sym::Minus),
        b'=' if next == Some(b'>') => Sym::FatArrow,
        b'=' => pick(b'=', Sym::EqEq, Sym::Assign),
        b'!' => pick(b'=', Sym::Ne, Sym::Bang),
        b'<' => pick(b'=', Sym::Le, Sym::Lt),
        b'>' => pick(b'=', Sym::Ge, Sym::Gt),
        b'+' => pick(b'%', Sym::WrapAdd, Sym::Plus),
        b'*' => pick(b'%', Sym::WrapMul, Sym::Star),
        b'{' => Sym::LBrace,
        b'}' => Sym::RBrace,
        b'(' => Sym::LParen,
        b')' => Sym::RParen,
        b'[' => Sym::LBracket,
        b']' => Sym::RBracket,
        b',' => Sym::Comma,
        b';' => Sym::Semi,
        b':' => Sym::Colon,
        b'.' => Sym::Dot,
        b'|' => Sym::Pipe,
        b'#' => Sym::Hash,
        b'&' => Sym::Amp,
        _ => return None,
    })
}

pub(super) fn lex(src: &str, file: FileId) -> PResult<Vec<(Tok, Span)>> {
    let bytes = src.as_bytes();
    let mut i = src.strip_prefix(BOM).map_or(0, |_| BOM.len_utf8());
    let at = |i: usize| Span {
        file,
        item: ItemId::FILE,
        lo: i as u32,
        hi: i as u32,
    };
    let mut out = Vec::with_capacity(src.len() / 4);
    while i < bytes.len() {
        let c = bytes[i];
        let start = i;
        let mut span = at(i);
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if src[i..].starts_with("//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if src[i..].starts_with("/*") {
            match block_comment_end(bytes, i) {
                Ok(end) => i = end,
                Err(_) => return fail(span, "unterminated block comment"),
            }
            continue;
        }
        let tok = if c == b'b' && bytes.get(i + 1) == Some(&b'"') {
            let Ok(close) = string_end(bytes, i + 1) else {
                return fail(span, "unterminated byte string literal");
            };
            i = close + 1;
            match decode_bytes(&src[start + 2..close]) {
                Ok(b) => Tok::ByteStr(b),
                Err((_, msg)) => return fail(span, msg),
            }
        } else if let Some(name) = raw_name_start(bytes, i) {
            i = word_end(bytes, name);
            Tok::Raw(src[name..i].to_string())
        } else if word_start(c) {
            i = word_end(bytes, i);
            Tok::Ident(src[start..i].to_string())
        } else if c.is_ascii_digit() {
            let (digits, end, float) = number_end(bytes, i);
            i = end;
            span.hi = i as u32;
            let suffix = &src[digits..end];
            let radix = matches!(src.get(start..start + 2), Some("0x" | "0o" | "0b"));
            if !radix && (float || FloatTy::from_name(suffix).is_some()) {
                let ft = match suffix {
                    "" => None,
                    s => match FloatTy::from_name(s) {
                        Some(ft) => Some(ft),
                        None => return fail(span, format!("unknown float suffix `{s}`")),
                    },
                };
                Tok::FloatLit(float_text(&src[start..digits]), ft)
            } else {
                let suffix = if digits < end {
                    let Some(it) = IntTy::from_name(suffix) else {
                        return fail(span, format!("unknown integer suffix `{suffix}`"));
                    };
                    Some(it)
                } else {
                    None
                };
                let u = match int_value(&src[start..digits]) {
                    Ok(u) => u,
                    Err(msg) => return fail(span, msg),
                };
                match (suffix, i64::try_from(u)) {
                    (None, Ok(n)) => Tok::Int(n),
                    (s, _) => Tok::IntLit(u, s),
                }
            }
        } else if c == b'"' {
            let Ok(close) = string_end(bytes, i) else {
                return fail(span, "unterminated string literal");
            };
            i = close + 1;
            match decode_str(&src[start + 1..close]) {
                Ok(s) => Tok::Str(s),
                Err((_, msg)) => return fail(span, msg),
            }
        } else if let Some(lit) = (c == b'\'').then(|| char_literal(src, i)).flatten() {
            match lit {
                Ok((ch, end)) => {
                    i = end;
                    Tok::Char(ch)
                }
                Err((end, msg)) => {
                    span.hi = end as u32;
                    return fail(span, msg);
                }
            }
        } else if let Some(end) = (c == b'\'' || c == b'?')
            .then(|| sigil_name_end(bytes, i))
            .flatten()
        {
            i = end;
            let name = src[start + 1..i].to_string();
            if c == b'\'' {
                Tok::Label(name)
            } else {
                Tok::Hole(name)
            }
        } else if let Some(s) = sym_at(&bytes[i..]) {
            i += s.text().len();
            Tok::Sym(s)
        } else {
            let ch = src[i..].chars().next().unwrap_or_default();
            span.hi = (i + ch.len_utf8()) as u32;
            return fail(span, format!("unexpected character {ch:?}"));
        };
        span.hi = i as u32;
        out.push((tok, span));
    }
    out.push((Tok::Eof, at(i)));
    Ok(out)
}

pub(super) type PResult<T> = Result<T, ParseError>;

#[cfg(test)]
mod tests {
    use super::{char_literal, encode_char};

    /// `encode_char` writes what `char_literal` reads back, across every UTF-8 length.
    #[test]
    fn char_literal_round_trips() {
        let samples = [
            '\0',
            '\n',
            '\x01',
            '\x7f',
            '\'',
            '\\',
            '"',
            'a',
            '\u{80}',
            '\u{7ff}',
            '\u{800}',
            '\u{ffff}',
            '\u{10000}',
            '\u{10ffff}',
        ];
        for c in samples {
            let src = format!("'{}'", encode_char(c));
            assert_eq!(char_literal(&src, 0), Some(Ok((c, src.len()))), "{src}");
        }
    }

    /// Each malformed literal names its reason, ending where its text stops.
    #[test]
    fn char_literal_errors_name_why() {
        let why = |src: &str| match char_literal(src, 0) {
            Some(Err((_, msg))) => msg,
            other => panic!("{src}: {other:?}"),
        };
        assert!(why("''").starts_with("empty"));
        assert!(why("'ab'").contains("holds one character"));
        assert!(why("'\\q'").starts_with("unknown character escape"));
        assert!(why("'\\x80'").contains("`00`–`7F`"));
        assert!(why("'\\u{D800}'").contains("surrogate"));
        assert!(why("'\\u{110000}'").contains("past `10FFFF`"));
        assert!(why("'\\u{}'").contains("one to six"));
        assert!(why("'\\n").starts_with("unterminated"));
        // `'ab` is a label, `'\n` alone no literal.
        assert_eq!(char_literal("'ab x", 0), None);
    }
}
