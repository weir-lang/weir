//! The Markdown pages of `weir doc`, rendered from the entries (`html.rs` renders the HTML pages
//! from the same entries): an index of the modules, then a page per module with each item, its
//! declaration, doc comment and committed interface, and its members.

use std::fmt::Write as _;

use super::{
    Entry, Facts, Index, Kind, LEGEND, Module, Page, Reference, builtin_note, control_gloss,
    page_name, summary,
};

/// Every page of `r` in Markdown, as `(file name, text)`: the index, then each module's.
pub fn pages(r: &Reference) -> Vec<(String, String)> {
    let ix = Index::new(r);
    let mut out = vec![("index.md".to_string(), index(r, &ix))];
    for m in &r.modules {
        out.push((format!("{}.md", page_name(&m.path)), module(&ix, m)));
    }
    out
}

/// The Markdown text of `weir doc` without `--out`: every page, the index first, as one text.
pub fn concatenated(r: &Reference) -> String {
    let pages = pages(r);
    let texts: Vec<&str> = pages.iter().map(|(_, t)| t.trim_end()).collect();
    let mut s = texts.join("\n\n");
    s.push('\n');
    s
}

/// The index page: its title, one list of the modules, each with its summary, and the legend.
fn index(r: &Reference, ix: &Index<'_>) -> String {
    let page = Page {
        ix,
        here: "index",
        ext: "md",
    };
    let mut s = String::new();
    let _ = writeln!(s, "# API reference: `{}`\n", r.title);
    for m in &r.modules {
        let module = format!("[`{}`]({}.md)", m.path, page_name(&m.path));
        let _ = match page.link(m, &summary(m.doc.as_deref())) {
            sum if sum.is_empty() => writeln!(s, "- {module}"),
            sum => writeln!(s, "- {module}: {sum}"),
        };
    }
    s.push_str(LEGEND);
    s
}

/// The page of `m`.
fn module(ix: &Index<'_>, m: &Module) -> String {
    let here = page_name(&m.path);
    let ext = "md";
    let page = Page {
        ix,
        here: &here,
        ext,
    };
    let mut s = String::new();
    let _ = writeln!(s, "# Module `{}`\n", m.path);
    if let Some(d) = &m.doc {
        let _ = writeln!(s, "{}\n", page.link(m, d));
    }
    let _ = write!(s, "Source: `{}`", m.source);
    if let Some(i) = &m.iface {
        let _ = write!(s, "; committed interface: `{i}`");
    }
    let _ = writeln!(s, ". [Index](index.{ext})\n");
    if !m.entries.is_empty() {
        for e in &m.entries {
            if e.kind == Kind::Block {
                let _ = writeln!(s, "- [`{}`](#{})", e.name, e.anchor);
            } else {
                let _ = write!(s, "- {} [`{}`](#{})", e.kind.word(), e.name, e.anchor);
                let sum = summary(e.doc.as_deref());
                if !sum.is_empty() {
                    let _ = write!(s, ": {}", page.link(m, &sum));
                }
                s.push('\n');
            }
        }
        s.push('\n');
    }
    for e in &m.entries {
        entry(&mut s, &page, m, e, 2);
    }
    s.truncate(s.trim_end().len());
    s.push('\n');
    s
}

/// Entry `e` of module `m`, under a heading of `level`, then its members.
fn entry(s: &mut String, page: &Page<'_>, m: &Module, e: &Entry, level: usize) {
    let hashes = &"######"[..level.min(6)];
    let _ = writeln!(s, "<a id=\"{}\"></a>\n", e.anchor);
    if e.kind == Kind::Block {
        let _ = writeln!(s, "{hashes} `{}`\n", e.name);
    } else {
        let _ = writeln!(s, "{hashes} {} `{}`\n", e.kind.word(), e.name);
        let _ = writeln!(s, "```weir\n{}\n```\n", e.decl);
    }
    if let Some(k) = e.control {
        let _ = writeln!(s, "Control kind `{k}`: {}.\n", control_gloss(k));
    }
    if let Some(d) = &e.doc {
        let _ = writeln!(s, "{}\n", page.link(m, d));
    }
    let iface = m.iface.as_deref().unwrap_or("the module's `.iface`");
    match &e.facts {
        Facts::None => {}
        Facts::Committed(lines) if lines.is_empty() => {
            let _ = writeln!(s, "Committed interface (`{iface}`): the signature alone.\n");
        }
        Facts::Committed(lines) => {
            let _ = writeln!(s, "Committed interface (`{iface}`):\n");
            let _ = writeln!(s, "```text\n{}\n```\n", lines.join("\n"));
        }
        Facts::Unpublished => {
            let _ = writeln!(
                s,
                "Not in the committed interface (`{iface}`): `weir interface --bless` publishes it.\n"
            );
        }
        Facts::Builtin => {
            let _ = writeln!(s, "{}\n", builtin_note(e.kind));
        }
    }
    // Fields, variants and clauses are listed; ops, methods and `impl` blocks get entries.
    let mut listed = (e.members.iter())
        .filter(|x| matches!(x.kind, Kind::Field | Kind::Variant | Kind::Clause))
        .peekable();
    if let Some(first) = listed.peek() {
        let _ = match first.kind {
            Kind::Field => write!(s, "Fields"),
            Kind::Variant => write!(s, "Variants"),
            _ => {
                let effect = (e.decl.split(" for ").nth(1)).and_then(|r| {
                    r.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .next()
                });
                match effect {
                    Some(eff) => match page.href(m, eff) {
                        Some(href) => write!(s, "Handles [`{eff}`]({href}), with clauses"),
                        None => write!(s, "Handles `{eff}`, with clauses"),
                    },
                    None => write!(s, "Clauses"),
                }
            }
        };
        s.push_str(":\n\n");
        for x in listed {
            let _ = write!(s, "- <a id=\"{}\"></a>`{}`", x.anchor, x.decl);
            if let Some(d) = &x.doc {
                let _ = write!(s, ": {}", page.link(m, &d.replace('\n', " ")));
            }
            s.push('\n');
            // A variant's documented fields.
            for f in &x.members {
                let doc = f.doc.as_deref().unwrap_or_default().replace('\n', " ");
                let doc = page.link(m, &doc);
                let _ = writeln!(s, "  - <a id=\"{}\"></a>`{}`: {doc}", f.anchor, f.decl);
            }
        }
        s.push('\n');
    }
    let mut impls = (e.members.iter())
        .filter(|x| x.kind == Kind::Block && x.members.is_empty())
        .peekable();
    if impls.peek().is_some() {
        let _ = writeln!(s, "Implementations:\n");
        for x in impls {
            let _ = writeln!(s, "- `{}`", x.name);
        }
        s.push('\n');
    }
    for x in &e.members {
        match x.kind {
            Kind::Field | Kind::Variant | Kind::Clause => {}
            Kind::Block if x.members.is_empty() => {}
            _ => entry(s, page, m, x, level + 1),
        }
    }
}
