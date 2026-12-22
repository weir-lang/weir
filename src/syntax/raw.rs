//! Raw identifiers, `r#name` (docs/syntax.md "Lexical"): a name the parser tests against no
//! word of the grammar. Which bare words each position would read as something else, so that
//! Core W text (a `Display` under `{:#}`) writes `r#` there and nowhere else; under `{}`, as a
//! message or an interface quotes one, a name is always its plain spelling.

use std::fmt;

use super::*;

/// The words no position reads as a name.
pub(super) fn is_reserved(word: &str) -> bool {
    matches!(word, "requires" | "ensures" | "uninit")
}

/// The words that start a component of a bound expression or a row's wildcard, so no limit or
/// row atom's name.
pub(super) const BOUND_WORDS: &[&str] = &["names", "ground", "edges"];

/// A name as its position writes it.
#[derive(Clone, Copy)]
pub(crate) struct Name<'a> {
    name: &'a str,
    raw: bool,
}

impl<'a> Name<'a> {
    /// Where only the reserved words are no names: most binders, fields, ops and references.
    pub(crate) fn plain(name: &'a str) -> Name<'a> {
        Name::beside(name, &[])
    }

    /// Where the position also takes one of `words`.
    pub(crate) fn beside(name: &'a str, words: &[&str]) -> Name<'a> {
        Name {
            name,
            raw: is_reserved(name) || words.contains(&name),
        }
    }

    /// Where a bound expression or a row names a limit or an effect.
    pub(crate) fn bound(name: &'a str) -> Name<'a> {
        Name::beside(name, BOUND_WORDS)
    }

    /// At the start of an expression, before the symbol `next`; `None` for a variable, which
    /// another word (`on_abort`) or an operator may follow.
    pub(crate) fn head(name: &'a str, next: Option<char>) -> Name<'a> {
        let form = match name {
            "true" | "false" | "if" | "with" | "discard" | "forget" | "destroy" | "event"
            | "loop" | "for" | "return" | "break" | "continue" | "shield" | "unsafe" | "resume"
            | "cancel" | "abort" | "dyn" | "new" | "match" => true,
            "fn" | "par" => next == Some('['),
            "move" => next == Some('('),
            "type_name" => matches!(next, None | Some('<')),
            "within" => next.is_none(),
            _ => false,
        };
        Name {
            name,
            raw: form || is_reserved(name),
        }
    }

    /// At the start of a type, before the symbol `next` if one follows as part of it.
    pub(super) fn ty(name: &'a str, next: Option<char>) -> Name<'a> {
        let built_in = match name {
            "fn" | "Group" => true,
            "for" => next == Some('<'),
            "Atomic" | "Array" => next == Some('['),
            _ => TYPE_KEYWORDS.contains(&name),
        };
        Name {
            name,
            raw: built_in || is_reserved(name),
        }
    }
}

impl fmt::Display for Name<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.raw && f.alternate() {
            f.write_str(RAW)?;
        }
        f.write_str(self.name)
    }
}

/// Names in a list, `, ` between them.
pub(crate) struct Names<'a>(pub(crate) &'a [String]);

impl fmt::Display for Names<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, n) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            Name::plain(n).fmt(f)?;
        }
        Ok(())
    }
}

/// Names of one path, `.` between them.
pub(super) struct Dotted<'a>(pub(super) &'a [String]);

impl fmt::Display for Dotted<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, n) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            Name::plain(n).fmt(f)?;
        }
        Ok(())
    }
}
