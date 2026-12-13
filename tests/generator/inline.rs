//! Inline hints (docs/syntax.md, `hint`): `hinted_items` puts `#[inline]`, `#[inline(always)]`
//! or `#[inline(never)]` before some of the functions and handler clauses a program already
//! declares. No rule reads a hint, so the verdict and the run stay the unhinted program's,
//! while native code marks the hinted units (`alwaysinline` held to lowering's budget), so the
//! native differential and the model's diff see hinted programs. Core W only, as `align` is:
//! `weir kernel` drops the hint.

use super::*;

/// The hints, as written before an item or a clause.
const HINTS: [&str; 3] = ["#[inline] ", "#[inline(always)] ", "#[inline(never)] "];

/// The handler clause kinds a hint may stand before (every kind, docs/syntax.md).
const CLAUSES: [&str; 6] = [
    "tail ",
    "fallible ",
    "once ",
    "linear ",
    "raise ",
    "terminal ",
];

impl<S: Source> Gen<S> {
    /// `text` (declarations, one or more per line) with a hint before each function and
    /// handler clause, each with probability `p`: an item starting a line or following a `}`,
    /// `{` or `;` (`fn name`, with `pub` or `const` or both, a clause `kind name(`, never an
    /// effect's `kind op`).
    pub(super) fn hinted_items(&mut self, text: &str, p: f64) -> String {
        let mut out = String::with_capacity(text.len());
        let mut at = 0;
        while let Some(k) = next_hintable(text, at) {
            out.push_str(&text[at..k]);
            out.push_str(self.hint(p));
            let word = text[k..].find(' ').map_or(text.len(), |w| k + w + 1);
            out.push_str(&text[k..word]);
            at = word;
        }
        out.push_str(&text[at..]);
        out
    }

    /// A hint with probability `p`, else nothing.
    pub(super) fn hint(&mut self, p: f64) -> &'static str {
        match self.chance(p) {
            true => HINTS[self.rng.below(HINTS.len())],
            false => "",
        }
    }
}

/// The start of the next function or clause at or after byte `from` of `text`.
fn next_hintable(text: &str, from: usize) -> Option<usize> {
    let mut k = from;
    while k < text.len() {
        let rest = &text[k..];
        let before = text[..k].trim_end_matches([' ', '\t']);
        let opens = before.is_empty() || before.ends_with(['\n', '}', '{', ';']);
        let named = |kw: &str| {
            rest.strip_prefix(kw)
                .is_some_and(|r| r.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
        };
        let fn_item = ["fn ", "pub fn ", "const fn ", "pub const fn "]
            .iter()
            .any(|kw| named(kw));
        let clause = CLAUSES.iter().any(|c| {
            rest.strip_prefix(c).is_some_and(|r| {
                let len = r
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .unwrap_or(r.len());
                len > 0 && &r[..len] != "op" && r[len..].starts_with('(')
            })
        });
        if opens && (fn_item || clause) {
            return Some(k);
        }
        k += rest.chars().next().map_or(1, char::len_utf8);
    }
    None
}
