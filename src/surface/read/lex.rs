//! Lexer for the surface syntax (surface.md §2): every byte of the file belongs to one token,
//! trivia (whitespace, comments) included, so the tree built from the tokens is lossless.

use crate::surface::{SRule, SurfaceError};
use crate::syntax::{
    BOM, FileId, FloatTy, IntTy, ItemId, Span, block_comment_end, escape_byte, int_value,
    number_end, sigil_name_end, word_end, word_start,
};

/// A symbol token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sym {
    DotDotEq,
    Arrow,
    FatArrow,
    EqEq,
    Ne,
    Le,
    Ge,
    AndAnd,
    OrOr,
    /// `??`, `a ?? b` (surface.md §5): one token, so `x??` is never two postfix `?`.
    QuestionQuestion,
    WrapAdd,
    WrapSub,
    WrapMul,
    SatAdd,
    SatSub,
    SatMul,
    WrapAddEq,
    WrapSubEq,
    WrapMulEq,
    SatAddEq,
    SatSubEq,
    SatMulEq,
    AmpEq,
    PipeEq,
    CaretEq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    ColonColon,
    DotDot,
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
    Bang,
    Assign,
    Lt,
    Gt,
    Plus,
    Minus,
    Hash,
    Amp,
    Caret,
    Star,
    Slash,
    Percent,
    Question,
    At,
}

impl Sym {
    /// Every symbol, longest first so prefix matching picks the right one.
    pub(super) const ALL: [Sym; 57] = [
        Sym::DotDotEq,
        Sym::WrapAddEq,
        Sym::WrapSubEq,
        Sym::WrapMulEq,
        Sym::SatAddEq,
        Sym::SatSubEq,
        Sym::SatMulEq,
        Sym::Arrow,
        Sym::FatArrow,
        Sym::EqEq,
        Sym::Ne,
        Sym::Le,
        Sym::Ge,
        Sym::AndAnd,
        Sym::OrOr,
        Sym::QuestionQuestion,
        Sym::WrapAdd,
        Sym::WrapSub,
        Sym::WrapMul,
        Sym::SatAdd,
        Sym::SatSub,
        Sym::SatMul,
        Sym::AmpEq,
        Sym::PipeEq,
        Sym::CaretEq,
        Sym::PlusEq,
        Sym::MinusEq,
        Sym::StarEq,
        Sym::SlashEq,
        Sym::PercentEq,
        Sym::ColonColon,
        Sym::DotDot,
        Sym::LBrace,
        Sym::RBrace,
        Sym::LParen,
        Sym::RParen,
        Sym::LBracket,
        Sym::RBracket,
        Sym::Comma,
        Sym::Semi,
        Sym::Colon,
        Sym::Dot,
        Sym::Pipe,
        Sym::Bang,
        Sym::Assign,
        Sym::Lt,
        Sym::Gt,
        Sym::Plus,
        Sym::Minus,
        Sym::Hash,
        Sym::Amp,
        Sym::Caret,
        Sym::Star,
        Sym::Slash,
        Sym::Percent,
        Sym::Question,
        Sym::At,
    ];

    pub const fn text(self) -> &'static str {
        match self {
            Sym::DotDotEq => "..=",
            Sym::Arrow => "->",
            Sym::FatArrow => "=>",
            Sym::EqEq => "==",
            Sym::Ne => "!=",
            Sym::Le => "<=",
            Sym::Ge => ">=",
            Sym::AndAnd => "&&",
            Sym::OrOr => "||",
            Sym::QuestionQuestion => "??",
            Sym::WrapAdd => "+%",
            Sym::WrapSub => "-%",
            Sym::WrapMul => "*%",
            Sym::SatAdd => "+|",
            Sym::SatSub => "-|",
            Sym::SatMul => "*|",
            Sym::WrapAddEq => "+%=",
            Sym::WrapSubEq => "-%=",
            Sym::WrapMulEq => "*%=",
            Sym::SatAddEq => "+|=",
            Sym::SatSubEq => "-|=",
            Sym::SatMulEq => "*|=",
            Sym::AmpEq => "&=",
            Sym::PipeEq => "|=",
            Sym::CaretEq => "^=",
            Sym::PlusEq => "+=",
            Sym::MinusEq => "-=",
            Sym::StarEq => "*=",
            Sym::SlashEq => "/=",
            Sym::PercentEq => "%=",
            Sym::ColonColon => "::",
            Sym::DotDot => "..",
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
            Sym::Bang => "!",
            Sym::Assign => "=",
            Sym::Lt => "<",
            Sym::Gt => ">",
            Sym::Plus => "+",
            Sym::Minus => "-",
            Sym::Hash => "#",
            Sym::Amp => "&",
            Sym::Caret => "^",
            Sym::Star => "*",
            Sym::Slash => "/",
            Sym::Percent => "%",
            Sym::Question => "?",
            Sym::At => "@",
        }
    }
}

/// Which piece of an interpolated literal `f"…{e}…"` (surface.md §2, decision 4042) a token is:
/// the text from `f"` to the closing `"` of one with no hole (`Whole`), from `f"` to the first
/// hole's `{` (`Open`), from a hole's `}` to the next one's `{` (`Mid`), or from the last hole's
/// `}` to the `"` (`Close`). Each hole's expression is the tokens between two pieces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Piece {
    Whole,
    Open,
    Mid,
    Close,
}

impl Piece {
    /// The text a piece holds of `token_text`, its delimiters (`f"`, `}`, `{`, `"`) cut off.
    pub fn body(self, token_text: &str) -> &str {
        let lead = match self {
            Piece::Whole | Piece::Open => 2,
            Piece::Mid | Piece::Close => 1,
        };
        token_text
            .get(lead..token_text.len().saturating_sub(1))
            .unwrap_or("")
    }
}

/// Which item a doc comment documents (surface.md §15): `///` the member after it, `//!` the
/// module whose file it opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DocKind {
    Outer,
    Inner,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Trivia,
    /// A doc comment line (`///`, not `////`, or `//!`), without its newline: trivia to the
    /// parser, which places an outer one inside the member it documents.
    Doc(DocKind),
    Ident,
    /// An identifier the parser consumed as a keyword; the lexer never produces it, since
    /// keywords are contextual.
    Kw,
    Int(u64, Option<IntTy>),
    /// `'a'`: a `char` literal, its value checked by the scanner Core W's lexer uses (R-Char).
    Char(char),
    /// A float literal (`1.5`, `1e9`, `2.5f32`): its digits are the text before the suffix.
    Float(Option<FloatTy>),
    Str,
    /// A byte-string literal `b"…"` (decision 4298).
    ByteStr,
    /// A piece of an interpolated literal.
    Interp(Piece),
    /// A hole's format specification, `:` through the character before the `}` that closes
    /// the hole (`fmt_spec`).
    FmtSpec,
    Label,
    /// `?name`: a typed hole, one token as a label is; a `?` not followed by a name is a symbol.
    Hole,
    Sym(Sym),
    Error,
    Eof,
}

/// A token: its kind and its bytes `lo..hi` of the source it was lexed from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub lo: u32,
    pub hi: u32,
}

impl Token {
    pub fn span(&self, file: FileId) -> Span {
        Span {
            file,
            item: ItemId::FILE,
            lo: self.lo,
            hi: self.hi,
        }
    }

    /// Whitespace, a comment or a doc comment: what the parser skips.
    pub fn is_trivia(&self) -> bool {
        matches!(self.kind, TokenKind::Trivia | TokenKind::Doc(_))
    }

    /// The token's text in `src`, the source it was lexed from.
    pub fn text<'s>(&self, src: &'s str) -> &'s str {
        &src[self.lo as usize..self.hi as usize]
    }

    /// The token as a parse error names it ("found …").
    pub fn describe(&self, src: &str) -> String {
        let text = self.text(src);
        match &self.kind {
            TokenKind::Ident | TokenKind::Kw => format!("`{text}`"),
            TokenKind::Str => format!("string {text}"),
            TokenKind::ByteStr => format!("byte string {text}"),
            TokenKind::Interp(_) => format!("interpolated literal piece `{text}`"),
            TokenKind::FmtSpec => format!("format specification `{text}`"),
            TokenKind::Int(n, Some(t)) => format!("integer {n}{t}"),
            TokenKind::Char(_) => format!("character {text}"),
            TokenKind::Int(n, None) => format!("integer {n}"),
            TokenKind::Float(_) => format!("float {text}"),
            TokenKind::Sym(s) => format!("`{}`", s.text()),
            TokenKind::Label | TokenKind::Hole | TokenKind::Error => format!("`{text}`"),
            TokenKind::Trivia | TokenKind::Doc(_) | TokenKind::Eof => "end of input".to_string(),
        }
    }
}

/// `Sym::ALL`'s texts, so the lexer's prefix scan reads a table instead of matching.
pub(super) const SYM_TEXTS: [&str; Sym::ALL.len()] = {
    let mut texts = [""; Sym::ALL.len()];
    let mut k = 0;
    while k < texts.len() {
        texts[k] = Sym::ALL[k].text();
        k += 1;
    }
    texts
};

/// `Sym::ALL` grouped by first byte, each group in `ALL`'s order (longest first), and each
/// byte's group as `(start, len)` in it: the lexer tries the symbols starting with the byte it
/// is at, not every symbol.
const SYM_GROUPS: ([Sym; Sym::ALL.len()], [(u8, u8); 256]) = {
    let mut order = [Sym::At; Sym::ALL.len()];
    let mut groups = [(0u8, 0u8); 256];
    let mut n = 0;
    let mut b = 0;
    while b < 256 {
        let start = n;
        let mut k = 0;
        while k < Sym::ALL.len() {
            if SYM_TEXTS[k].as_bytes()[0] as usize == b {
                order[n] = Sym::ALL[k];
                n += 1;
            }
            k += 1;
        }
        groups[b] = (start as u8, (n - start) as u8);
        b += 1;
    }
    (order, groups)
};

/// The symbol `rest` starts with, the longest one.
fn symbol_at(rest: &[u8]) -> Option<Sym> {
    let (start, len) = SYM_GROUPS.1[usize::from(*rest.first()?)];
    let group = &SYM_GROUPS.0[usize::from(start)..][..usize::from(len)];
    group
        .iter()
        .copied()
        .find(|s| rest.starts_with(s.text().as_bytes()))
}

pub fn lex(file: FileId, src: &str) -> (Vec<Token>, Vec<SurfaceError>) {
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    let mut errors = Vec::new();

    if src.starts_with(BOM) {
        let len = BOM.len_utf8();
        out.push(Token {
            kind: TokenKind::Trivia,
            lo: 0,
            hi: len as u32,
        });
        i = len;
    }

    // The interpolated literals whose hole is open, innermost last; and the start of the
    // outermost one already reported as running past its line.
    let mut holes: Vec<OpenHole> = Vec::new();
    let mut broken: Option<usize> = None;
    let span = |lo: usize, hi: usize| Span {
        file,
        item: ItemId::FILE,
        lo: lo as u32,
        hi: hi as u32,
    };

    while i < bytes.len() {
        let c = bytes[i];
        let start = i;
        if c.is_ascii_whitespace() {
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            // An interpolated literal is one line, its holes' expressions included; reported
            // once, and lexing goes on in the hole, so its `}` still closes it.
            if let Some(h) = holes.first()
                && bytes[start..i].contains(&b'\n')
                && broken != Some(h.start)
            {
                errors.push(unterminated_interp(span(h.start, start)));
                broken = Some(h.start);
            }
            out.push(Token {
                kind: TokenKind::Trivia,
                lo: start as u32,
                hi: i as u32,
            });
            continue;
        }
        if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            let kind = match &bytes[start..i] {
                [b'/', b'/', b'/', b'/', ..] => TokenKind::Trivia,
                [b'/', b'/', b'/', ..] => TokenKind::Doc(DocKind::Outer),
                [b'/', b'/', b'!', ..] => TokenKind::Doc(DocKind::Inner),
                _ => TokenKind::Trivia,
            };
            out.push(Token {
                kind,
                lo: start as u32,
                hi: i as u32,
            });
            continue;
        }
        if bytes[i..].starts_with(b"/*") {
            i = block_comment_end(bytes, i).unwrap_or_else(|end| {
                errors.push(SurfaceError::new(
                    SRule::Parse,
                    span(start, end),
                    "unterminated block comment",
                ));
                end
            });
            out.push(Token {
                kind: TokenKind::Trivia,
                lo: start as u32,
                hi: i as u32,
            });
            continue;
        }
        let kind = if c == b'b' && bytes.get(i + 1) == Some(&b'\'') {
            match byte_literal(&bytes[i + 2..]) {
                Some((value, len)) => {
                    i += 2 + len;
                    TokenKind::Int(u64::from(value), None)
                }
                None => {
                    i += 2;
                    while i < bytes.len() && !matches!(bytes[i], b'\'' | b'\n') {
                        i += 1;
                    }
                    if bytes.get(i) == Some(&b'\'') {
                        i += 1;
                    }
                    errors.push(SurfaceError::new(
                        SRule::Parse,
                        span(start, i),
                        "malformed byte literal: `b'c'` takes one printable ASCII character \
                         or an escape `\\n` `\\r` `\\t` `\\0` `\\\\` `\\'` `\\\"` `\\xHH`",
                    ));
                    TokenKind::Error
                }
            }
        } else if c == b'b' && bytes.get(i + 1) == Some(&b'"') {
            // As a string literal, a byte string may span lines, each newline a byte `\n`.
            match str_end(bytes, i + 1) {
                Err(stop) => {
                    i = stop;
                    let msg = "unterminated byte string literal";
                    errors.push(SurfaceError::new(SRule::Parse, span(start, i), msg));
                    TokenKind::Error
                }
                Ok(close) => {
                    i = close + 1;
                    // A bad character is reported here and the token stays a byte string, so
                    // the parse goes on without a second error.
                    if let Err((at, msg)) = crate::syntax::decode_bytes(&src[start + 2..close]) {
                        let at = span(start + 2 + at.start, start + 2 + at.end);
                        errors.push(SurfaceError::new(SRule::Parse, at, msg));
                    }
                    TokenKind::ByteStr
                }
            }
        } else if c == b'}' && holes.last().is_some_and(|h| h.depth == 0) {
            let h = holes.pop().expect("an open hole");
            i += 1;
            interp_piece(src, &mut i, h.start, false, &mut holes, &mut errors, &span)
        } else if let Some((end, read)) = (c == b':').then(|| hole_spec(src, i, &holes)).flatten() {
            if let Err((at, msg)) = read {
                let at = span(i + 1 + at.start, i + 1 + at.end);
                errors.push(SurfaceError::new(SRule::Parse, at, msg));
            }
            i = end;
            TokenKind::FmtSpec
        } else if c == b'f' && bytes.get(i + 1) == Some(&b'"') {
            i += 2;
            interp_piece(src, &mut i, start, true, &mut holes, &mut errors, &span)
        } else if word_start(c) {
            i = word_end(bytes, i);
            TokenKind::Ident
        } else if c.is_ascii_digit() {
            let (digits_end, end, float) = number_end(bytes, i);
            i = end;
            let digits = &src[start..digits_end];
            let s = &src[digits_end..end];
            let radix = matches!(digits.get(..2), Some("0x" | "0o" | "0b"));
            if !radix && (float || FloatTy::from_name(s).is_some()) {
                match s {
                    "" => TokenKind::Float(None),
                    s => match FloatTy::from_name(s) {
                        Some(ft) => TokenKind::Float(Some(ft)),
                        None => {
                            errors.push(SurfaceError::new(
                                SRule::Parse,
                                span(start, i),
                                format!("unknown float suffix `{s}`"),
                            ));
                            TokenKind::Error
                        }
                    },
                }
            } else {
                let suffix = if digits_end < end {
                    match IntTy::from_name(s) {
                        Some(it) => Ok(Some(it)),
                        None => {
                            errors.push(SurfaceError::new(
                                SRule::Parse,
                                span(start, i),
                                format!("unknown integer suffix `{s}`"),
                            ));
                            Err(())
                        }
                    }
                } else {
                    Ok(None)
                };
                match (suffix, int_value(digits)) {
                    (Ok(suf), Ok(u)) => TokenKind::Int(u, suf),
                    (Ok(_), Err(msg)) => {
                        errors.push(SurfaceError::new(SRule::Parse, span(start, i), msg));
                        TokenKind::Error
                    }
                    (Err(()), _) => TokenKind::Error,
                }
            }
        } else if c == b'"' {
            match str_end(bytes, i) {
                Err(stop) => {
                    i = stop;
                    errors.push(SurfaceError::new(
                        SRule::Parse,
                        span(start, i),
                        "unterminated string literal",
                    ));
                    TokenKind::Error
                }
                Ok(close) => {
                    i = close + 1;
                    match crate::syntax::decode_str(&src[start + 1..close]) {
                        Err((at, msg)) => {
                            errors.push(SurfaceError::new(
                                SRule::Parse,
                                span(start + 1 + at.start, start + 1 + at.end),
                                msg,
                            ));
                            TokenKind::Error
                        }
                        Ok(_) => TokenKind::Str,
                    }
                }
            }
        } else if let Some(lit) = (c == b'\'')
            .then(|| crate::syntax::char_literal(src, i))
            .flatten()
        {
            match lit {
                Ok((ch, end)) => {
                    i = end;
                    TokenKind::Char(ch)
                }
                Err((end, msg)) => {
                    errors.push(SurfaceError::new(SRule::Parse, span(start, end), msg));
                    // The token runs through a closing quote after it (`'\x80'`, `'''`), so that
                    // quote opens no second literal.
                    i = end + usize::from(bytes.get(end) == Some(&b'\''));
                    TokenKind::Error
                }
            }
        } else if let Some(end) = (c == b'\'' || c == b'?')
            .then(|| sigil_name_end(bytes, i))
            .flatten()
        {
            i = end;
            if c == b'\'' {
                TokenKind::Label
            } else {
                TokenKind::Hole
            }
        } else if let Some(s) = symbol_at(&bytes[i..]) {
            i += s.text().len();
            if let Some(h) = holes.last_mut() {
                match s {
                    Sym::LBrace => h.depth += 1,
                    Sym::RBrace => h.depth -= 1,
                    _ => {}
                }
            }
            TokenKind::Sym(s)
        } else {
            let ch = src[i..].chars().next().unwrap_or_default();
            i += ch.len_utf8();
            let mut msg = format!("unexpected character {ch:?}");
            if ch == '\\' && !holes.is_empty() {
                msg.push_str(
                    " in a hole of an interpolated literal, which a `{` opens: the character `{` is \
                     written `{{`, and `}` is `}}`",
                );
            }
            errors.push(SurfaceError::new(SRule::Parse, span(start, i), msg));
            TokenKind::Error
        };
        out.push(Token {
            kind,
            lo: start as u32,
            hi: i as u32,
        });
    }
    if let Some(h) = holes.first()
        && broken != Some(h.start)
    {
        errors.push(unterminated_interp(span(h.start, bytes.len())));
    }
    out.push(Token {
        kind: TokenKind::Eof,
        lo: bytes.len() as u32,
        hi: bytes.len() as u32,
    });
    (out, errors)
}

/// An interpolated literal whose hole the lexer is in: where the literal starts, and how many `{`
/// the hole's expression has opened and not closed.
struct OpenHole {
    start: usize,
    depth: u32,
}

/// The format specification a hole's `:` at `i` opens (surface.md §2): a `:` that is not part
/// of `::`, outside every `{` of the innermost open hole's expression, followed up to the next
/// `}` by a spec in Rust's grammar (`fmt_spec::read`). That `}` then closes the hole, as a spec
/// holds no brace; so a `:` inside a `(` or `[`, which closes before it, is never followed by one.
/// The end of the spec, and the spec or the form it holds that Weir refuses.
fn hole_spec(
    src: &str,
    i: usize,
    holes: &[OpenHole],
) -> Option<(
    usize,
    Result<super::fmt_spec::Spec, super::fmt_spec::Refusal>,
)> {
    let rest = &src[i + 1..];
    if rest.starts_with(':') || !holes.last().is_some_and(|h| h.depth == 0) {
        return None;
    }
    let len = rest.find(['}', '"', '\n'])?;
    if !rest[len..].starts_with('}') {
        return None;
    }
    Some((i + 1 + len, super::fmt_spec::read(&rest[..len])?))
}

fn unterminated_interp(at: Span) -> SurfaceError {
    SurfaceError::new(
        SRule::Parse,
        at,
        "unterminated interpolated literal: it ends on its line with `\"`, each `{` of its holes \
         closed by a `}`",
    )
}

/// Lexes the text piece of an interpolated literal starting at `*i` (just after its `f"` when
/// `first`, else after a hole's `}`) of the literal starting at `start`, through the `{` that
/// opens the next hole (pushed on `holes`) or the closing `"`.
fn interp_piece(
    src: &str,
    i: &mut usize,
    start: usize,
    first: bool,
    holes: &mut Vec<OpenHole>,
    errors: &mut Vec<SurfaceError>,
    span: &impl Fn(usize, usize) -> Span,
) -> TokenKind {
    let body = *i;
    let (end, opens) = match interp_text(src.as_bytes(), body, errors, span) {
        Ok(found) => found,
        Err(stop) => {
            *i = stop;
            errors.push(unterminated_interp(span(start, stop)));
            return TokenKind::Error;
        }
    };
    *i = end;
    if let Err((at, msg)) = crate::syntax::decode_interp(&src[body..end - 1]) {
        errors.push(SurfaceError::new(
            SRule::Parse,
            span(body + at.start, body + at.end),
            msg,
        ));
        return TokenKind::Error;
    }
    if opens {
        holes.push(OpenHole { start, depth: 0 });
    }
    TokenKind::Interp(match (first, opens) {
        (true, false) => Piece::Whole,
        (true, true) => Piece::Open,
        (false, true) => Piece::Mid,
        (false, false) => Piece::Close,
    })
}

/// The closing `"` of the string (or byte string) literal opening at `start`: as in Rust, the
/// literal may span lines, its newlines part of its text (Core W prints them as `\n`). `Err`
/// holds the end of the file, where an unterminated literal stops.
fn str_end(b: &[u8], start: usize) -> Result<usize, usize> {
    let mut i = start + 1;
    while i < b.len() {
        match b[i] {
            b'"' => return Ok(i),
            b'\\' => i += 2,
            _ => i += 1,
        }
    }
    Err(b.len())
}

/// Scans an interpolated literal's text from `i` to the `{` opening a hole (`Ok((end, true))`)
/// or the closing `"` (`Ok((end, false))`), `end` just past it. `{{` and `}}` are text, and
/// each escape is stepped over whole (`\u{…}` with its braces); a lone `}` is reported and
/// scanned past. `Err` holds where an unterminated literal stops: a newline or the end.
fn interp_text(
    b: &[u8],
    mut i: usize,
    errors: &mut Vec<SurfaceError>,
    span: &impl Fn(usize, usize) -> Span,
) -> Result<(usize, bool), usize> {
    while i < b.len() && b[i] != b'\n' {
        match (b[i], b.get(i + 1)) {
            (b'"', _) => return Ok((i + 1, false)),
            (b'{', Some(b'{')) | (b'}', Some(b'}')) => i += 2,
            (b'{', _) => return Ok((i + 1, true)),
            (b'}', _) => {
                errors.push(SurfaceError::new(
                    SRule::Parse,
                    span(i, i + 1),
                    "a `}` in an interpolated literal's text is written `}}`",
                ));
                i += 1;
            }
            (b'\\', Some(b'u')) if b.get(i + 2) == Some(&b'{') => {
                let close = b[i + 3..]
                    .iter()
                    .position(|c| matches!(c, b'}' | b'"' | b'\n'));
                i += match close {
                    Some(n) if b[i + 3 + n] == b'}' => n + 4,
                    _ => 2,
                };
            }
            (b'\\', Some(c)) if *c != b'\n' => i += 2,
            _ => i += 1,
        }
    }
    Err(i.min(b.len()))
}

/// The value and length (closing quote included) of the byte literal whose text after `b'` is
/// `rest`.
fn byte_literal(rest: &[u8]) -> Option<(u8, usize)> {
    let (value, len) = match rest {
        [b'\\', b'x', h, l, ..] => {
            let hex = |d: u8| (d as char).to_digit(16);
            (u8::try_from(hex(*h)? * 16 + hex(*l)?).ok()?, 4)
        }
        [b'\\', e, ..] => (
            if *e == b'\'' {
                Some(b'\'')
            } else {
                escape_byte(*e)
            }?,
            2,
        ),
        [c, ..] if (b' '..=b'~').contains(c) && *c != b'\'' && *c != b'\\' => (*c, 1),
        _ => return None,
    };
    (rest.get(len) == Some(&b'\'')).then_some((value, len + 1))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `symbol_at` takes, of the symbols a text starts with, the one the first in `Sym::ALL`
    /// (longest first) is: over every symbol, alone and followed by any other or a letter.
    #[test]
    fn a_symbol_is_the_first_of_all_it_starts() {
        let scan = |rest: &[u8]| {
            Sym::ALL
                .iter()
                .copied()
                .find(|s| rest.starts_with(s.text().as_bytes()))
        };
        for a in Sym::ALL {
            for b in Sym::ALL.iter().map(|b| b.text()).chain(["", "x", "  "]) {
                let text = format!("{}{b}", a.text());
                assert_eq!(symbol_at(text.as_bytes()), scan(text.as_bytes()), "{text}");
            }
        }
        assert_eq!(symbol_at(b"x+"), None);
        assert_eq!(symbol_at(b""), None);
    }

    /// A hole's spec is one token from its `:` up to the hole's `}`, which then closes the hole.
    #[test]
    fn a_spec_is_one_token_up_to_the_holes_brace() {
        for (src, spec) in [("f\"{n:5}\"", ":5"), ("f\"{n:>4x}\"", ":>4x")] {
            let (tokens, errors) = lex(FileId::ENTRY, src);
            assert!(errors.is_empty(), "{src}: {errors:?}");
            let texts: Vec<(&str, bool)> = (tokens.iter())
                .map(|t| (t.text(src), t.kind == TokenKind::FmtSpec))
                .collect();
            assert_eq!(
                texts,
                [
                    ("f\"{", false),
                    ("n", false),
                    (spec, true),
                    ("}\"", false),
                    ("", false)
                ],
                "{src}"
            );
        }
    }
}
