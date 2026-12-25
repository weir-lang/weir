//! The reference's search index, `search-index.js`: each documented item and member with its
//! module, owner, anchor, summary, declaration head and `Sig`, which `search.js` ranks in the
//! browser. It is a classic script setting `self.weirSearchIndex`, not JSON to `fetch`, so a
//! reference opened from `file://` searches too.

use super::{Entry, Kind, Reference, STD_DIR, Sig, code_span, is_path, page_name, summary, ticks};
use crate::json::Json;

/// The kinds' words, in the order the index numbers them.
const KINDS: [&str; 17] = [
    "effect", "op", "limit", "struct", "field", "enum", "variant", "fn", "extern", "handler",
    "clause", "trait", "method", "impl", "const", "type", "row",
];

/// The text of `search-index.js` for `r`: its own modules, then std's (pages under `STD_DIR`)
/// when it is a package's or a file's reference.
pub fn index(r: &Reference) -> String {
    let mut ix = Items::default();
    ix.add(r, "");
    if let Some(std) = &r.std {
        ix.add(std, &format!("{STD_DIR}/"));
    }
    let json = Json::obj([
        (
            "kinds",
            Json::Arr(KINDS.map(|k| Json::Str(k.into())).to_vec()),
        ),
        ("modules", Json::Arr(ix.modules)),
        ("items", Json::Arr(ix.items)),
    ]);
    format!("self.weirSearchIndex = {json};\n")
}

#[derive(Default)]
struct Items {
    /// Each module as `[path, page]`.
    modules: Vec<Json>,
    /// Each item as `[kind, name, module, parent, anchor, summary, decl, sig]`.
    items: Vec<Json>,
}

impl Items {
    fn add(&mut self, r: &Reference, prefix: &str) {
        for m in &r.modules {
            let at = self.modules.len();
            let page = format!("{prefix}{}.html", page_name(&m.path));
            (self.modules).push(Json::Arr(vec![Json::Str(m.path.clone()), Json::Str(page)]));
            for e in &m.entries {
                self.entry(e, at, None);
            }
        }
    }

    /// Adds `e` of module `m` under item `parent`, then its members under it. An `impl` block is
    /// no item: its methods go under the type it is filed under, or under an `impl` item named
    /// for its type when it is filed under none (`impl Str`).
    fn entry(&mut self, e: &Entry, m: usize, parent: Option<usize>) {
        let at = match (e.kind == Kind::Block, parent, e.members.first()) {
            (false, ..) => Some(self.push(e, &e.name, m, parent)),
            (true, Some(_), _) | (true, None, None) => parent,
            (true, None, Some(first)) => {
                let ty = first.anchor.split('.').nth(1).unwrap_or_default();
                Some(self.push(e, ty, m, None))
            }
        };
        for x in &e.members {
            self.entry(x, m, at);
        }
    }

    /// Adds `e` as an item named `name`, its index.
    fn push(&mut self, e: &Entry, name: &str, m: usize, parent: Option<usize>) -> usize {
        let kind = KINDS.iter().position(|w| *w == e.kind.word());
        let parent = parent.map_or(-1, |p| p as i64);
        self.items.push(Json::Arr(vec![
            Json::Int(kind.expect("every kind's word is in KINDS") as i64),
            Json::Str(name.to_string()),
            Json::Int(m as i64),
            Json::Int(parent),
            Json::Str(e.anchor.clone()),
            Json::Str(plain(&summary(e.doc.as_deref()))),
            Json::Str(head(&e.decl)),
            e.sig.as_ref().map_or(Json::Int(0), sig),
        ]));
        self.items.len() - 1
    }
}

fn sig(s: &Sig) -> Json {
    let names = |v: &[String]| Json::Arr(v.iter().map(|n| Json::Str(n.clone())).collect());
    Json::Arr(vec![
        Json::Arr(s.inputs.iter().map(|t| names(t)).collect()),
        names(&s.output),
        names(&s.row),
        Json::Str(s.handles.clone().unwrap_or_default()),
    ])
}

/// A declaration on one line, cut before a body of members (`pub struct Buf<T>`), without a
/// trailing `;` and with a parameter list broken over lines joined back.
pub(super) fn head(decl: &str) -> String {
    let mut words = Vec::new();
    for line in decl.lines() {
        let line = line.trim();
        if let Some(open) = line.strip_suffix('{') {
            words.extend(open.split_whitespace());
            break;
        }
        words.extend(line.split_whitespace());
    }
    let s = words.join(" ");
    let s = s.replace("( ", "(").replace(", )", ")");
    s.trim_end_matches(';').to_string()
}

/// Doc text with its links' brackets and its `**` removed: `[text](href)` is `text`, ``[`p`]``
/// is `` `p` ``, `[p]` is `p`; code spans are kept whole.
pub(super) fn plain(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(at) = rest.find(['[', '`', '*']) {
        out.push_str(&rest[..at]);
        let r = &rest[at..];
        let skip = if r.starts_with('`') {
            let end = code_span(r).unwrap_or_else(|| ticks(r));
            out.push_str(&r[..end]);
            end
        } else if r.starts_with("**") {
            2
        } else if let Some(close) = r.find(']').filter(|_| r.starts_with('[')) {
            let inner = &r[1..close];
            let tail = &r[close + 1..];
            match tail.strip_prefix('(').and_then(|t| t.find(')')) {
                Some(end) => {
                    out.push_str(&plain(inner));
                    close + 2 + end + 1
                }
                None if is_path(inner.trim_matches('`')) => {
                    out.push_str(inner);
                    close + 1
                }
                None => {
                    out.push('[');
                    1
                }
            }
        } else {
            out.push_str(&r[..1]);
            1
        };
        rest = &r[skip..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heads_and_plain_text() {
        assert_eq!(
            head("pub struct Buf<T> {\n    /* private fields */\n}"),
            "pub struct Buf<T>"
        );
        assert_eq!(
            head("pub fn f(\n    a: Int,\n    b: &{self} Str,\n) -> Int with Alloc"),
            "pub fn f(a: Int, b: &{self} Str) -> Int with Alloc"
        );
        assert_eq!(head("once fn park(w: Waker);"), "once fn park(w: Waker)");
        assert_eq!(
            plain(
                "See [`HashMap::remove`], [the **map**](std.map.html#x) and [std::buf]: `a[0]`, b[i + 1]."
            ),
            "See `HashMap::remove`, the map and std::buf: `a[0]`, b[i + 1]."
        );
    }
}
