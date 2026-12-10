//! The format specification after a hole's expression in an interpolated literal, `f"{n:04}"`
//! (surface.md §2, decision 10600): Rust's `format_spec`, of which Weir takes fill and alignment,
//! `+`, `#`, `0`, a literal width, a literal precision and the types `?`, `x`, `X`, `b`, `o`,
//! `e`, `E`. [`read`] recognises the whole of Rust's grammar, so a form Weir refuses (`#?`, a
//! width taken from an argument, `.*`, `-`) is reported as itself rather than read as part of
//! the expression.

use std::ops::Range;

/// The largest width or precision, as Rust's (a `u16`).
pub const MAX_COUNT: usize = u16::MAX as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Align {
    Left,
    Center,
    Right,
}

/// What writes the value: its `Display`, its `Debug`, or a number's radix or exponent form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Display,
    Debug,
    LowerHex,
    UpperHex,
    Binary,
    Octal,
    LowerExp,
    UpperExp,
}

/// A read specification. `fill` is `' '` when none is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spec {
    pub fill: char,
    pub align: Option<Align>,
    pub plus: bool,
    pub alt: bool,
    pub zero: bool,
    pub width: Option<usize>,
    pub precision: Option<usize>,
    pub kind: Kind,
}

impl Spec {
    /// What `{e}` and `{e:}` mean: the value's `Display`, as it writes it.
    pub const NONE: Spec = Spec {
        fill: ' ',
        align: None,
        plus: false,
        alt: false,
        zero: false,
        width: None,
        precision: None,
        kind: Kind::Display,
    };
}

/// A spec Weir does not take: the bytes of the text naming the form, and the message.
pub type Refusal = (Range<usize>, String);

/// The specification `text` (what follows the hole's `:`, up to its closing `}`) holds:
/// `None` when it is not one in Rust's grammar
/// (`[[fill]align][sign]['#']['0'][width]['.' precision]type`, the whole text), else the spec,
/// or the first form in it Weir refuses.
pub fn read(text: &str) -> Option<Result<Spec, Refusal>> {
    let cs: Vec<(usize, char)> = text.char_indices().collect();
    let at = |k: usize| cs.get(k).map_or(text.len(), |c| c.0);
    let ch = |k: usize| cs.get(k).map(|c| c.1);
    let align = |c: Option<char>| match c {
        Some('<') => Some(Align::Left),
        Some('^') => Some(Align::Center),
        Some('>') => Some(Align::Right),
        _ => None,
    };
    let mut s = Spec::NONE;
    let mut refused: Option<Refusal> = None;
    let mut refuse = |r: Range<usize>, msg: &str| {
        refused.get_or_insert_with(|| (r, msg.to_string()));
    };
    let mut k = 0;
    if let (Some(fill), Some(a)) = (ch(0), align(ch(1)))
        && !matches!(fill, '{' | '}')
    {
        (s.fill, s.align, k) = (fill, Some(a), 2);
    } else if let Some(a) = align(ch(0)) {
        (s.align, k) = (Some(a), 1);
    }
    match ch(k) {
        Some('+') => {
            s.plus = true;
            k += 1;
        }
        Some('-') => {
            refuse(
                at(k)..at(k + 1),
                "`-` is no format flag (Rust accepts it and ignores it): remove it",
            );
            k += 1;
        }
        _ => {}
    }
    let alt_at = k;
    if ch(k) == Some('#') {
        s.alt = true;
        k += 1;
    }
    let zero_at = k;
    if ch(k) == Some('0') && ch(k + 1) != Some('$') {
        s.zero = true;
        k += 1;
    }
    match count(&cs, k) {
        Count::Int(n, end) => {
            if n > MAX_COUNT {
                refuse(at(k)..at(end), "a width is at most 65535");
            }
            s.width = Some(n);
            k = end;
        }
        Count::Arg(end) => {
            refuse(
                at(k)..at(end),
                "a width taken from an argument (`w$`, `1$`) is not in Weir: a hole holds one \
                 expression, so write the width as a number",
            );
            k = end;
        }
        Count::None => {}
    }
    let prec_at = k;
    if ch(k) == Some('.') {
        if ch(k + 1) == Some('*') {
            refuse(
                at(k)..at(k + 2),
                "a precision taken from an argument (`.*`) is not in Weir: a hole holds one \
                 expression, so write the precision as a number",
            );
            k += 2;
        } else {
            match count(&cs, k + 1) {
                Count::Int(n, end) => {
                    if n > MAX_COUNT {
                        refuse(at(k)..at(end), "a precision is at most 65535");
                    }
                    s.precision = Some(n);
                    k = end;
                }
                Count::Arg(end) => {
                    refuse(
                        at(k)..at(end),
                        "a precision taken from an argument (`.p$`, `.1$`) is not in Weir: a \
                         hole holds one expression, so write the precision as a number",
                    );
                    k = end;
                }
                Count::None => return None,
            }
        }
    }
    let ty_at = k;
    let mut end = k;
    while ch(end).is_some_and(|c| c == '_' || c.is_alphanumeric()) {
        end += 1;
    }
    let name = &text[at(k)..at(end)];
    let question = ch(end) == Some('?');
    if question && !(name.is_empty() || name == "x" || name == "X") {
        return None;
    }
    if at(end + usize::from(question)) != text.len() {
        return None;
    }
    s.kind = match (name, question) {
        ("", false) => Kind::Display,
        ("", true) => Kind::Debug,
        ("x", false) => Kind::LowerHex,
        ("X", false) => Kind::UpperHex,
        ("b", false) => Kind::Binary,
        ("o", false) => Kind::Octal,
        ("e", false) => Kind::LowerExp,
        ("E", false) => Kind::UpperExp,
        (_, true) => {
            refuse(
                at(k)..text.len(),
                "`x?` and `X?` (`Debug` in hexadecimal) are not in Weir: write `?`, or `x` on an \
                 integer",
            );
            Kind::Debug
        }
        _ => {
            refuse(
                at(k)..at(end),
                &format!(
                    "unknown format type `{name}`: a hole's type is `?`, `x`, `X`, `b`, `o`, `e` \
                     or `E`"
                ),
            );
            Kind::Display
        }
    };
    if s.kind == Kind::Debug {
        if s.alt {
            refuse(
                at(alt_at)..text.len(),
                "`#?` (pretty `Debug`) is not in Weir: write `?`",
            );
        } else if s.plus || s.zero || s.precision.is_some() {
            let (form, r) = if s.plus {
                ("`+`", at(alt_at - 1)..at(alt_at))
            } else if s.zero {
                ("`0`", at(zero_at)..at(zero_at + 1))
            } else {
                ("a precision", at(prec_at)..at(ty_at))
            };
            refuse(
                r,
                &format!(
                    "{form} with `?` is not in Weir: on a number write the spec without `?`, which \
                     writes the same text"
                ),
            );
        }
    }
    Some(match refused {
        Some(r) => Err(r),
        None => Ok(s),
    })
}

enum Count {
    None,
    /// A literal count and the index of the character after it.
    Int(usize, usize),
    /// A count taken from an argument, `n$` or `name$`: the index after its `$`.
    Arg(usize),
}

/// The count (`integer`, `integer '$'` or `identifier '$'`) at character `k` of `cs`.
fn count(cs: &[(usize, char)], k: usize) -> Count {
    let ch = |k: usize| cs.get(k).map(|c| c.1);
    let mut end = k;
    if ch(k).is_some_and(|c| c.is_ascii_digit()) {
        let mut n = 0usize;
        while let Some(d) = ch(end).and_then(|c| c.to_digit(10)) {
            n = n.saturating_mul(10).saturating_add(d as usize);
            end += 1;
        }
        return match ch(end) {
            Some('$') => Count::Arg(end + 1),
            _ => Count::Int(n, end),
        };
    }
    while ch(end).is_some_and(|c| c == '_' || c.is_alphanumeric()) {
        end += 1;
    }
    match (end > k, ch(end)) {
        (true, Some('$')) => Count::Arg(end + 1),
        _ => Count::None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(text: &str) -> Spec {
        read(text)
            .expect("a spec")
            .unwrap_or_else(|e| panic!("{text}: {e:?}"))
    }

    #[test]
    fn reads_each_form() {
        assert_eq!(ok("").kind, Kind::Display);
        assert_eq!(ok("?").kind, Kind::Debug);
        let s = ok("*^+#012.3x");
        assert_eq!((s.fill, s.align), ('*', Some(Align::Center)));
        assert!(s.plus && s.alt && s.zero);
        assert_eq!(
            (s.width, s.precision, s.kind),
            (Some(12), Some(3), Kind::LowerHex)
        );
        assert_eq!(ok(" >5").fill, ' ');
        assert_eq!(ok("é<5").fill, 'é');
        assert_eq!(ok("<").align, Some(Align::Left));
        assert_eq!(ok("0").width, None);
        assert!(ok("0").zero);
        assert_eq!(ok("05").width, Some(5));
        assert_eq!(ok(">>3").fill, '>');
        assert_eq!(ok("E").kind, Kind::UpperExp);
        assert_eq!(ok(".0e").precision, Some(0));
        assert_eq!(ok("65535").width, Some(MAX_COUNT));
        assert_eq!(ok(".65535").precision, Some(MAX_COUNT));
    }

    #[test]
    fn what_is_no_spec() {
        for t in [
            " u8", "x)", "{<3", ">4 ", "3 + 1", ".x", "u8| x", "5)", "$", ".$", ">$", "y?",
        ] {
            assert_eq!(read(t), None, "{t}");
        }
    }

    #[test]
    fn refusals_name_their_form() {
        let refused = |t: &str| read(t).expect("a spec").expect_err(t);
        assert_eq!(refused("#?").0, 0..2);
        assert_eq!(refused(">w$").0, 1..3);
        assert_eq!(refused("1$").0, 0..2);
        assert_eq!(refused(".*").0, 0..2);
        assert_eq!(refused("8.p$").0, 1..4);
        assert_eq!(refused("-5").0, 0..1);
        assert_eq!(refused("x?").0, 0..2);
        assert_eq!(refused("X?").0, 0..2);
        assert_eq!(refused("0$").0, 0..2);
        assert!(refused("65536").1.contains("width"));
        assert_eq!(refused("p").0, 0..1);
        assert_eq!(refused("+?").0, 0..1);
        assert_eq!(refused("05?").0, 0..1);
        assert_eq!(refused(".2?").0, 0..2);
        assert_eq!(refused("70000").0, 0..5);
        assert!(refused(".70000").1.contains("precision"));
    }
}
