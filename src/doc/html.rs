//! The HTML reference, rendered from the entries (the Markdown pages are rendered from them too,
//! never the HTML from the Markdown): a header with the search box, a menu of the modules and
//! the page's entries, and the page. Each item and member carries its anchor as its id, so a
//! link, the menu and a search result land on it. The pages read without scripts; one colors
//! code with the playground's highlighter, `search.js` adds the search.

use std::fmt::{self, Write as _};

mod markdown;

use self::markdown::Escape;
use super::{
    Entry, Facts, Index, Kind, LEGEND, Module, Page, Reference, builtin_note, control_gloss,
    headed_members, page_name, search, summary,
};

/// The site's theme (colors, type, code colors), then the pages' own rules.
const STYLE: &str = concat!(
    include_str!("../../playground/web/theme.css"),
    include_str!("style.css")
);

/// The site's logo (`playground/web/logo.svg`), in each page's header.
const LOGO: &str = include_str!("../../playground/web/logo.svg");

/// The playground's highlighter (`playground/web/highlight.js`), which colors code blocks.
const HIGHLIGHT: &str = include_str!("../../playground/web/highlight.js");

/// The reference's search (`search.js`): it loads `search-index.js` and ranks its items.
const SEARCH: &str = include_str!("search.js");

/// A page's menu: the reference's modules, and under the one the page is of, its entries.
struct Nav<'a> {
    /// Each module's path and page name, in the index's order.
    modules: &'a [(&'a str, String)],
    /// The page's module, an index into `modules`, and its entries; `None` on the index.
    here: Option<(usize, &'a [Entry])>,
}

/// A module path with its last segment set off: `<span>std::</span>buf`.
struct ModPath<'a>(&'a str);

impl fmt::Display for ModPath<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0.rsplit_once("::") {
            Some((head, last)) => write!(f, "<span>{}::</span>{}", Escape(head), Escape(last)),
            None => write!(f, "{}", Escape(self.0)),
        }
    }
}

/// Every HTML page of `r`, as `(file name, text)`: the index, then each module's; then the
/// stylesheet, the logo, the highlighter, the search script and its index.
pub fn pages(r: &Reference) -> Vec<(String, String)> {
    let ix = &Index::new(r);
    let modules: Vec<(&str, String)> = (r.modules.iter())
        .map(|m| (m.path.as_str(), page_name(&m.path)))
        .collect();
    let title = format!("{} API reference", r.title);
    let nav = Nav {
        modules: &modules,
        here: None,
    };
    let mut out = Vec::with_capacity(r.modules.len() + 6);
    out.push((
        "index.html".to_string(),
        shell(&title, &r.title, &nav, "index", |s| {
            index(s, r, ix, &modules)
        }),
    ));
    for (i, (m, (_, here))) in r.modules.iter().zip(&modules).enumerate() {
        let nav = Nav {
            modules: &modules,
            here: Some((i, &m.entries)),
        };
        let page = Page {
            ix,
            here,
            ext: "html",
        };
        out.push((
            format!("{here}.html"),
            shell(
                &format!("{} — {title}", m.path),
                &r.title,
                &nav,
                "module",
                |s| module(s, &page, m),
            ),
        ));
    }
    out.push(("style.css".to_string(), STYLE.to_string()));
    out.push(("logo.svg".to_string(), LOGO.to_string()));
    out.push(("highlight.js".to_string(), HIGHLIGHT.to_string()));
    out.push(("search.js".to_string(), SEARCH.to_string()));
    out.push(("search-index.js".to_string(), search::index(r)));
    out
}

/// A whole page: what `body` writes, in its `<main>` of class `class`, beside the header and the
/// menu.
fn shell(
    title: &str,
    reference: &str,
    nav: &Nav<'_>,
    class: &str,
    body: impl FnOnce(&mut String),
) -> String {
    let mut s = String::new();
    s.push_str("<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    s.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n");
    let _ = writeln!(s, "<title>{}</title>", Escape(title));
    s.push_str("<link rel=\"icon\" href=\"logo.svg\" type=\"image/svg+xml\">\n");
    s.push_str("<link rel=\"stylesheet\" href=\"style.css\">\n");
    s.push_str("<script src=\"search.js\" defer></script>\n</head>\n<body>\n");
    let r = Escape(reference);
    let _ = writeln!(
        s,
        "<header class=\"top\">\
         <a class=\"brand\" href=\"https://weir-lang.org/\"><img src=\"logo.svg\" alt=\"\" width=\"26\" height=\"20\">Weir</a>\
         <a class=\"ref\" href=\"index.html\"><code>{r}</code> reference</a>\
         <form class=\"search\" role=\"search\" hidden><input id=\"search\" type=\"search\" placeholder=\"Search {r} · try HashMap::get, Str -&gt; String, with Alloc\" autocomplete=\"off\" spellcheck=\"false\" aria-label=\"Search the reference: a name, a path, a signature (Str -&gt; String), an effect (with Alloc) or its handlers (for Alloc)\"><kbd>/</kbd></form>\
         <label for=\"menu\">Menu</label></header>"
    );
    // The checkbox before the menu is the narrow screen's toggle, so it opens without a script.
    s.push_str("<input type=\"checkbox\" id=\"menu\" hidden>\n");
    nav.write(&mut s);
    let _ = writeln!(s, "<main class=\"{class}\">");
    body(&mut s);
    s.push_str("</main>\n");
    s.push_str(SCRIPT);
    s.push_str("</body>\n</html>\n");
    s
}

impl Nav<'_> {
    fn write(&self, s: &mut String) {
        s.push_str("<aside>\n<nav aria-label=\"Modules\">\n<ul>\n");
        let mut members = Vec::new();
        for (i, (path, page)) in self.modules.iter().enumerate() {
            let entries = self.here.filter(|(at, _)| *at == i).map(|(_, e)| e);
            let here = match entries {
                Some(_) => " class=\"here\"",
                None => "",
            };
            let _ = write!(
                s,
                "<li{here}><a href=\"{}.html\">{}</a>",
                Escape(page),
                ModPath(path)
            );
            if let Some(entries) = entries.filter(|e| !e.is_empty()) {
                s.push_str("\n<ul>\n");
                for e in entries {
                    let _ = write!(s, "<li><a href=\"#{}\">", Escape(&e.anchor));
                    if e.kind != Kind::Block {
                        let k = e.kind.word();
                        let _ = write!(s, "<i class=\"k-{k}\">{k}</i> ");
                    }
                    let _ = write!(s, "{}</a>", Escape(&e.name));
                    members.clear();
                    headed_members(e, &mut members);
                    if !members.is_empty() {
                        s.push_str("\n<ul>\n");
                        for x in &members {
                            let _ = writeln!(
                                s,
                                "<li><a href=\"#{}\">{}</a></li>",
                                Escape(&x.anchor),
                                Escape(&x.name)
                            );
                        }
                        s.push_str("</ul>\n");
                    }
                    s.push_str("</li>\n");
                }
                s.push_str("</ul>\n");
            }
            s.push_str("</li>\n");
        }
        s.push_str("</ul>\n</nav>\n</aside>\n");
    }
}

/// Colors each `weir` block with the highlighter, then wraps each type name a link was written
/// around in that link again; and brings the page's module into the menu's view.
const SCRIPT: &str = r#"<script type="module">
import { highlight } from "./highlight.js";
for (const code of document.querySelectorAll("code.language-weir")) {
  const links = new Map([...code.querySelectorAll("a")].map((a) => [a.textContent, a.getAttribute("href")]));
  code.innerHTML = highlight(code.textContent);
  for (const s of code.querySelectorAll("span.ty")) {
    const href = links.get(s.textContent);
    if (href) {
      const a = document.createElement("a");
      a.href = href;
      s.replaceWith(a);
      a.append(s);
    }
  }
}
// Only the menu scrolls: `scrollIntoView` would move the page under a tall module too.
const here = document.querySelector("aside li.here > a");
if (here) here.closest("aside").scrollTop = here.offsetTop - 16;
</script>
"#;

/// The index: the reference's modules, each beside its summary, then the legend.
fn index(s: &mut String, r: &Reference, ix: &Index<'_>, modules: &[(&str, String)]) {
    let page = Page {
        ix,
        here: "index",
        ext: "html",
    };
    s.push_str("<p class=\"eyebrow\">API reference</p>\n");
    let _ = writeln!(s, "<h1>{}</h1>", Escape(&r.title));
    s.push_str("<dl class=\"summary\">\n");
    for (m, (path, name)) in r.modules.iter().zip(modules) {
        let _ = write!(
            s,
            "<dt><a href=\"{}.html\"><code>{}</code></a></dt><dd>",
            Escape(name),
            Escape(path)
        );
        markdown::inline(s, &page.link(m, &summary(m.doc.as_deref())));
        s.push_str("</dd>\n");
    }
    s.push_str("</dl>\n<section class=\"legend\">\n");
    markdown::html(s, LEGEND, &|_| None);
    s.push_str("</section>\n");
}

/// The groups of a module's summary, in order: each one's heading and the kinds it holds.
const GROUPS: [(&str, &[Kind]); 12] = [
    ("Types", &[Kind::Type]),
    ("Effects", &[Kind::Effect]),
    ("Handlers", &[Kind::Handler]),
    ("Traits", &[Kind::Trait]),
    ("Structs", &[Kind::Struct]),
    ("Enums", &[Kind::Enum]),
    ("Functions", &[Kind::Fn]),
    ("Externs", &[Kind::Extern]),
    ("Limits", &[Kind::Limit]),
    ("Named rows", &[Kind::Row]),
    ("Constants", &[Kind::Const]),
    ("Implementations", &[Kind::Impl, Kind::Block]),
];

/// A module's page: its path, source and doc comment, a summary of its items by kind, then each
/// item.
fn module(s: &mut String, page: &Page<'_>, m: &Module) {
    s.push_str("<p class=\"eyebrow\">Module</p>\n");
    let _ = writeln!(s, "<h1>{}</h1>", ModPath(&m.path));
    let _ = write!(
        s,
        "<p class=\"meta\">Source <code>{}</code>",
        Escape(&m.source)
    );
    if let Some(i) = &m.iface {
        let _ = write!(s, " · committed interface <code>{}</code>", Escape(i));
    }
    s.push_str("</p>\n");
    let link = |w: &str| page.type_href(m, w);
    if let Some(d) = &m.doc {
        s.push_str("<div class=\"doc\">");
        markdown::html(s, &page.link(m, d), &link);
        s.push_str("</div>\n");
    }
    for (heading, kinds) in GROUPS {
        let mut of = (m.entries.iter())
            .filter(|e| kinds.contains(&e.kind))
            .peekable();
        if of.peek().is_none() {
            continue;
        }
        let _ = writeln!(
            s,
            "<h2 class=\"group\">{heading}</h2>\n<dl class=\"summary\">"
        );
        for e in of {
            let _ = write!(
                s,
                "<dt><a class=\"k-{}\" href=\"#{}\">",
                e.kind.word(),
                Escape(&e.anchor)
            );
            let _ = match e.kind {
                Kind::Block => write!(s, "<code>{}</code>", Escape(&e.name)),
                _ => write!(s, "{}", Escape(&e.name)),
            };
            s.push_str("</a></dt><dd>");
            markdown::inline(s, &page.link(m, &summary(e.doc.as_deref())));
            s.push_str("</dd>\n");
        }
        s.push_str("</dl>\n");
    }
    for e in &m.entries {
        entry(s, page, m, e, 2, &link);
    }
}

/// Entry `e` of module `m` as a section under a heading of `level`, then its members.
fn entry(
    s: &mut String,
    page: &Page<'_>,
    m: &Module,
    e: &Entry,
    level: usize,
    link: &dyn Fn(&str) -> Option<String>,
) {
    let h = level.min(6);
    let id = Escape(&e.anchor);
    if e.kind == Kind::Block {
        let _ = writeln!(
            s,
            "<section class=\"item impl\" id=\"{id}\">\n<h{h}><a class=\"self\" href=\"#{id}\"><code>{}</code></a></h{h}>",
            Escape(&e.name)
        );
    } else {
        let word = e.kind.word();
        let _ = writeln!(
            s,
            "<section class=\"item\" id=\"{id}\">\n<h{h}><span class=\"badge k-{word}\">{word}</span> <a class=\"self\" href=\"#{id}\">{}</a></h{h}>",
            Escape(&e.name)
        );
        s.push_str("<pre class=\"decl\"><code class=\"language-weir\">");
        markdown::linked(s, &e.decl, link);
        s.push_str("</code></pre>\n");
    }
    if let Some(k) = e.control {
        let _ = write!(s, "<p class=\"control\"><span>{k}</span> ");
        markdown::inline(s, control_gloss(k));
        s.push_str("</p>\n");
    }
    if let Some(d) = &e.doc {
        s.push_str("<div class=\"doc\">");
        markdown::html(s, &page.link(m, d), link);
        s.push_str("</div>\n");
    }
    let iface = Escape(m.iface.as_deref().unwrap_or("the module's .iface"));
    match &e.facts {
        Facts::None => {}
        Facts::Committed(lines) if lines.is_empty() => {
            let _ = writeln!(
                s,
                "<p class=\"iface\">Committed interface (<code>{iface}</code>): the signature alone.</p>"
            );
        }
        Facts::Committed(lines) => {
            let _ = write!(
                s,
                "<details class=\"iface\"><summary>Committed interface (<code>{iface}</code>): {} line{}</summary><pre><code>",
                lines.len(),
                if lines.len() == 1 { "" } else { "s" },
            );
            for (i, l) in lines.iter().enumerate() {
                let nl = if i == 0 { "" } else { "\n" };
                let _ = write!(s, "{nl}{}", Escape(l));
            }
            s.push_str("</code></pre></details>\n");
        }
        Facts::Unpublished => {
            let _ = writeln!(
                s,
                "<p class=\"iface\">Not in the committed interface (<code>{iface}</code>): <code>weir interface --bless</code> publishes it.</p>"
            );
        }
        Facts::Builtin => {
            let _ = writeln!(s, "<p class=\"iface\">{}</p>", Escape(builtin_note(e.kind)));
        }
    }
    let mut listed = (e.members.iter())
        .filter(|x| matches!(x.kind, Kind::Field | Kind::Variant | Kind::Clause))
        .peekable();
    if let Some(first) = listed.peek() {
        s.push_str("<p class=\"sub\">");
        match first.kind {
            Kind::Field => s.push_str("Fields"),
            Kind::Variant => s.push_str("Variants"),
            _ => {
                let effect = (e.decl.split(" for ").nth(1)).and_then(|r| {
                    r.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .next()
                });
                let _ = match effect {
                    Some(eff) => match page.href(m, eff) {
                        Some(href) => write!(
                            s,
                            "Handles <a href=\"{}\"><code>{}</code></a>, with clauses",
                            Escape(&href),
                            Escape(eff)
                        ),
                        None => write!(s, "Handles <code>{}</code>, with clauses", Escape(eff)),
                    },
                    None => write!(s, "Clauses"),
                };
            }
        }
        s.push_str("</p>\n<dl class=\"members\">\n");
        for x in listed {
            let _ = write!(
                s,
                "<dt id=\"{}\"><code class=\"language-weir\">",
                Escape(&x.anchor)
            );
            markdown::linked(s, &x.decl, link);
            s.push_str("</code></dt><dd>");
            if let Some(d) = &x.doc {
                markdown::html(s, &page.link(m, d), link);
            }
            // A variant's documented fields.
            if !x.members.is_empty() {
                s.push_str("\n<dl class=\"members\">\n");
                for f in &x.members {
                    let _ = write!(
                        s,
                        "<dt id=\"{}\"><code class=\"language-weir\">",
                        Escape(&f.anchor)
                    );
                    markdown::linked(s, &f.decl, link);
                    s.push_str("</code></dt><dd>");
                    markdown::html(s, &page.link(m, f.doc.as_deref().unwrap_or_default()), link);
                    s.push_str("</dd>\n");
                }
                s.push_str("</dl>\n");
            }
            s.push_str("</dd>\n");
        }
        s.push_str("</dl>\n");
    }
    let mut impls = (e.members.iter())
        .filter(|x| x.kind == Kind::Block && x.members.is_empty())
        .peekable();
    if impls.peek().is_some() {
        s.push_str("<p class=\"sub\">Implementations</p>\n<ul class=\"impls\">\n");
        for x in impls {
            s.push_str("<li><code class=\"language-weir\">");
            markdown::linked(s, &x.name, link);
            s.push_str("</code></li>\n");
        }
        s.push_str("</ul>\n");
    }
    for x in &e.members {
        match x.kind {
            Kind::Field | Kind::Variant | Kind::Clause => {}
            Kind::Block if x.members.is_empty() => {}
            _ => entry(s, page, m, x, level + 1, link),
        }
    }
    s.push_str("</section>\n");
}
