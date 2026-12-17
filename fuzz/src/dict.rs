//! `dict <file>…`: an AFL dictionary for the text target, on stdout: the words and symbols the
//! surface lexer reads in the given programs, those in at least two files, most widespread first.
//! Keywords are contextual (`TokenKind::Kw` is the parser's), so they are among the words.

use std::collections::{BTreeMap, BTreeSet};

use weir::surface::read::lex::{TokenKind, lex};
use weir::syntax::FileId;

/// Entries past this many only slow AFL's deterministic stage.
const MAX_ENTRIES: usize = 400;

fn main() {
    let mut files: BTreeMap<String, usize> = BTreeMap::new();
    for path in std::env::args().skip(1) {
        let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let (toks, _) = lex(FileId::ENTRY, &src);
        let words: BTreeSet<&str> = (toks.iter())
            .filter(|t| matches!(t.kind, TokenKind::Ident | TokenKind::Sym(_)))
            .map(|t| t.text(&src))
            .filter(|w| w.bytes().all(printable))
            .collect();
        for w in words {
            *files.entry(w.to_string()).or_default() += 1;
        }
    }
    let mut ranked: Vec<(String, usize)> = files.into_iter().filter(|(_, n)| *n >= 2).collect();
    ranked.sort_by(|(a, m), (b, n)| n.cmp(m).then_with(|| a.cmp(b)));
    // A NUL splits an input into an edit's `before` and `after` (`text`).
    println!("\"\\x00\"");
    for (w, _) in ranked.into_iter().take(MAX_ENTRIES) {
        println!("\"{w}\"");
    }
}

/// A byte AFL's dictionary format takes unescaped.
fn printable(b: u8) -> bool {
    (b' '..=b'~').contains(&b) && b != b'"' && b != b'\\'
}
