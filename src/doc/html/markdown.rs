//! The HTML of `weir doc`'s Markdown: the subset its pages and doc comments use (headings,
//! paragraphs, flat lists, tables without alignment, fenced code, inline code, emphasis, links
//! and the `<a id>` anchors the pages write); `html.rs` lays the pages out around it.

use std::fmt::{self, Write as _};

use crate::doc::{code_span, ticks};

/// Text with `&`, `<`, `>` and `"` escaped, as it displays.
pub struct Escape<'a>(pub &'a str);

impl fmt::Display for Escape<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut rest = self.0;
        while let Some(at) = rest.find(['&', '<', '>', '"']) {
            f.write_str(&rest[..at])?;
            f.write_str(match rest.as_bytes()[at] {
                b'&' => "&amp;",
                b'<' => "&lt;",
                b'>' => "&gt;",
                _ => "&quot;",
            })?;
            rest = &rest[at + 1..];
        }
        f.write_str(rest)
    }
}

/// A list item's marker: `- `, `* ` or `1. `; the text after it.
fn item(line: &str) -> Option<(bool, &str)> {
    if let Some(r) = line.strip_prefix("- ").or_else(|| line.strip_prefix("* ")) {
        return Some((false, r));
    }
    let digits = line.len() - line.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    (digits > 0)
        .then(|| line[digits..].strip_prefix(". "))
        .flatten()
        .map(|r| (true, r))
}

/// The cells of table row `row` (`| a | b |`), split at each `|` outside a code span.
fn cells(row: &str) -> Vec<&str> {
    let row = row.trim();
    let row = row.strip_prefix('|').unwrap_or(row);
    let row = row.strip_suffix('|').unwrap_or(row);
    let mut out = Vec::new();
    let (mut start, mut at) = (0, 0);
    while let Some(i) = row[at..].find(['|', '`']) {
        at += i;
        if row[at..].starts_with('`') {
            at += code_span(&row[at..]).unwrap_or_else(|| ticks(&row[at..]));
        } else {
            out.push(row[start..at].trim());
            at += 1;
            start = at;
        }
    }
    out.push(row[start..].trim());
    out
}

/// Whether `row` is a table's delimiter row: `|---|---|`.
fn delimiter(row: &str) -> bool {
    row.trim_start().starts_with('|')
        && cells(row).iter().all(|c| {
            let c = c.strip_prefix(':').unwrap_or(c);
            let c = c.strip_suffix(':').unwrap_or(c);
            !c.is_empty() && c.bytes().all(|b| b == b'-')
        })
}

/// Pushes the HTML of Markdown `md` onto `out`.
pub fn html(out: &mut String, md: &str, link: &dyn Fn(&str) -> Option<String>) {
    let lines: Vec<&str> = md.lines().collect();
    let mut i = 0;
    let mut para: Vec<&str> = Vec::new();
    let flush = |para: &mut Vec<&str>, out: &mut String| {
        if !para.is_empty() {
            out.push_str("<p>");
            inline(out, &para.join("\n"));
            out.push_str("</p>\n");
            para.clear();
        }
    };
    while i < lines.len() {
        let line = lines[i];
        let t = line.trim_start();
        if let Some((ticks, info)) = crate::doc::fence_open(line) {
            flush(&mut para, out);
            // The info string's first word: `weir no_run` and `weir error R-Loan` are Weir
            // (doc::doctest).
            let lang = info.split_whitespace().next().unwrap_or("weir");
            let mut code = Vec::new();
            i += 1;
            while i < lines.len() && !crate::doc::fence_closes(lines[i], ticks) {
                code.push(lines[i]);
                i += 1;
            }
            i += 1;
            let code = code.join("\n");
            let _ = write!(out, "<pre><code class=\"language-{}\">", Escape(lang));
            match lang {
                "weir" => linked(out, &code, link),
                _ => {
                    let _ = write!(out, "{}", Escape(&code));
                }
            }
            out.push_str("</code></pre>\n");
            continue;
        }
        if t.is_empty() {
            flush(&mut para, out);
            i += 1;
            continue;
        }
        if line == t && anchor_at(t).is_some_and(|(_, len)| len == t.len()) {
            flush(&mut para, out);
            let _ = writeln!(out, "{t}");
            i += 1;
            continue;
        }
        let level = t.len() - t.trim_start_matches('#').len();
        if (1..=6).contains(&level) && t[level..].starts_with(' ') && line == t {
            flush(&mut para, out);
            let _ = write!(out, "<h{level}>");
            inline(out, t[level..].trim());
            let _ = writeln!(out, "</h{level}>");
            i += 1;
            continue;
        }
        if t.starts_with('|') && lines.get(i + 1).is_some_and(|d| delimiter(d)) {
            flush(&mut para, out);
            out.push_str("<table>\n<thead><tr>");
            for c in cells(line) {
                out.push_str("<th>");
                inline(out, c);
                out.push_str("</th>");
            }
            out.push_str("</tr></thead>\n<tbody>\n");
            i += 2;
            while i < lines.len() && lines[i].trim_start().starts_with('|') {
                out.push_str("<tr>");
                for c in cells(lines[i]) {
                    out.push_str("<td>");
                    inline(out, c);
                    out.push_str("</td>");
                }
                out.push_str("</tr>\n");
                i += 1;
            }
            out.push_str("</tbody>\n</table>\n");
            continue;
        }
        if line == t
            && let Some((ordered, _)) = item(t)
        {
            flush(&mut para, out);
            let tag = if ordered { "ol" } else { "ul" };
            let _ = writeln!(out, "<{tag}>");
            while i < lines.len() {
                let Some((_, first)) = item(lines[i]).filter(|_| !lines[i].starts_with(' ')) else {
                    break;
                };
                let mut text = vec![first];
                i += 1;
                while i < lines.len() && lines[i].starts_with("  ") && !lines[i].trim().is_empty() {
                    text.push(lines[i].trim());
                    i += 1;
                }
                out.push_str("<li>");
                inline(out, &text.join("\n"));
                out.push_str("</li>\n");
            }
            let _ = writeln!(out, "</{tag}>");
            continue;
        }
        para.push(line);
        i += 1;
    }
    flush(&mut para, out);
}

/// Pushes the HTML of inline Markdown `s` onto `out`: code spans, links, `**strong**`,
/// `*emphasis*` and `<a id>` anchors.
pub(super) fn inline(out: &mut String, s: &str) {
    let (mut strong, mut em) = (false, false);
    let mut rest = s;
    while let Some(at) = rest.find(['`', '<', '[', '*']) {
        let _ = write!(out, "{}", Escape(&rest[..at]));
        rest = &rest[at..];
        let len = if rest.starts_with('`') {
            let open = ticks(rest);
            match code_span(rest) {
                Some(len) => {
                    let code = rest[open..len - open].trim_matches(' ');
                    let _ = write!(out, "<code>{}</code>", Escape(code));
                    len
                }
                None => {
                    out.push_str(&rest[..open]);
                    open
                }
            }
        } else if let Some((id, len)) = anchor_at(rest) {
            let _ = write!(out, "<a id=\"{id}\"></a>");
            len
        } else if let Some((text, href, len)) =
            rest.starts_with('[').then(|| link_at(rest)).flatten()
        {
            if safe_href(href) {
                let _ = write!(out, "<a href=\"{}\">", Escape(href));
                inline(out, text);
                out.push_str("</a>");
            } else {
                let _ = write!(out, "{}", Escape(&rest[..len]));
            }
            len
        } else if let Some(after) = rest.strip_prefix("**") {
            if strong || after.contains("**") {
                out.push_str(if strong { "</strong>" } else { "<strong>" });
                strong = !strong;
            } else {
                out.push_str("**");
            }
            2
        } else if rest.starts_with('*') && (em || rest[1..].contains('*')) {
            out.push_str(if em { "</em>" } else { "<em>" });
            em = !em;
            1
        } else {
            let _ = write!(out, "{}", Escape(&rest[..1]));
            1
        };
        rest = &rest[len..];
    }
    let _ = write!(out, "{}", Escape(rest));
    if em {
        out.push_str("</em>");
    }
    if strong {
        out.push_str("</strong>");
    }
}

/// An empty anchor `<a id="…"></a>` at the start of `s`, its id `[A-Za-z0-9._-]+`: its id and
/// its length. Nothing else a doc comment writes passes through as HTML.
fn anchor_at(s: &str) -> Option<(&str, usize)> {
    let rest = s.strip_prefix("<a id=\"")?;
    let end = rest.find('"')?;
    let id = &rest[..end];
    let ok = |c: char| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-');
    if id.is_empty() || !id.chars().all(ok) || !rest[end..].starts_with("\"></a>") {
        return None;
    }
    Some((id, "<a id=\"".len() + end + "\"></a>".len()))
}

/// Whether a link may point at `href`: `http:`, `https:`, `#fragment` or a relative path, so
/// no `javascript:` or other scheme runs from a doc comment.
fn safe_href(href: &str) -> bool {
    let lower = href.to_ascii_lowercase();
    if lower.starts_with("http:") || lower.starts_with("https:") {
        return true;
    }
    // Browsers drop whitespace and controls anywhere in a URL, so `java\tscript:` is a scheme.
    let path = href.split(['/', '?', '#']).next().unwrap_or("");
    !href.chars().any(|c| c <= ' ' || c == '\u{7f}') && !path.contains(':')
}

/// `[text](href)` at the start of `s`: its text, its href and its length.
fn link_at(s: &str) -> Option<(&str, &str, usize)> {
    let mut depth = 0;
    let mut close = None;
    let mut in_code = false;
    for (k, c) in s.char_indices() {
        match c {
            '`' => in_code = !in_code,
            '[' if !in_code => depth += 1,
            ']' if !in_code => {
                depth -= 1;
                if depth == 0 {
                    close = Some(k);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close?;
    let after = s[close + 1..].strip_prefix('(')?;
    let end = after.find(')')?;
    Some((&s[1..close], &after[..end], close + 2 + end + 1))
}

/// The length of the string or character literal `s` starts with (to its line's end when it
/// does not close), else 0.
fn literal(s: &str) -> usize {
    let mut chars = s.char_indices();
    match chars.next() {
        Some((_, '"')) => {
            let mut escaped = false;
            for (i, c) in chars {
                match c {
                    '\n' => return i,
                    '"' if !escaped => return i + 1,
                    _ => escaped = c == '\\' && !escaped,
                }
            }
            s.len()
        }
        Some((_, '\'')) => match (chars.next(), chars.next(), chars.next()) {
            (Some((_, '\\')), Some(_), Some((i, '\''))) => i + 1,
            (Some((_, c)), Some((i, '\'')), _) if c != '\\' => i + 1,
            _ => 0,
        },
        _ => 0,
    }
}

/// Pushes `weir` code onto `out`, escaped, each uppercase name `link` resolves wrapped in its
/// link; string and character literals and comments are left as they are.
pub(super) fn linked(out: &mut String, code: &str, link: &dyn Fn(&str) -> Option<String>) {
    let mut rest = code;
    let starts = |c: char| matches!(c, '/' | '"' | '\'' | '_') || c.is_ascii_alphabetic();
    while let Some(at) = rest.find(starts) {
        let _ = write!(out, "{}", Escape(&rest[..at]));
        rest = &rest[at..];
        let c = rest.as_bytes()[0];
        let end = if c.is_ascii_alphabetic() || c == b'_' {
            let end = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            let word = &rest[..end];
            match c.is_ascii_uppercase().then(|| link(word)).flatten() {
                Some(href) => {
                    let _ = write!(out, "<a href=\"{}\">{word}</a>", Escape(&href));
                }
                None => out.push_str(word),
            }
            end
        } else {
            let end = match rest.starts_with("//") {
                true => rest.find('\n').unwrap_or(rest.len()),
                false => literal(rest).max(1),
            };
            let _ = write!(out, "{}", Escape(&rest[..end]));
            end
        };
        rest = &rest[end..];
    }
    let _ = write!(out, "{}", Escape(rest));
}

#[cfg(test)]
mod tests {
    fn html(md: &str, link: &dyn Fn(&str) -> Option<String>) -> String {
        let mut out = String::new();
        super::html(&mut out, md, link);
        out
    }

    fn inline(s: &str) -> String {
        let mut out = String::new();
        super::inline(&mut out, s);
        out
    }

    fn linked(code: &str, link: &dyn Fn(&str) -> Option<String>) -> String {
        let mut out = String::new();
        super::linked(&mut out, code, link);
        out
    }

    #[test]
    fn renders_the_subset() {
        let none = |_: &str| None;
        let h = html(
            "# Title `x`\n\nA *b* **c** [d](e.html#f) <a id=\"g\"></a>\n\n- one\n  two\n- three\n\n```weir\nfn f(x: Buf) -> \"<\"\n```\n",
            &none,
        );
        assert_eq!(
            h,
            "<h1>Title <code>x</code></h1>\n<p>A <em>b</em> <strong>c</strong> <a href=\"e.html#f\">d</a> <a id=\"g\"></a></p>\n<ul>\n<li>one\ntwo</li>\n<li>three</li>\n</ul>\n<pre><code class=\"language-weir\">fn f(x: Buf) -&gt; &quot;&lt;&quot;</code></pre>\n"
        );
        let link = |w: &str| (w == "Buf").then(|| "m.html#struct.Buf".to_string());
        assert_eq!(
            linked("x: Buf, y: Bufs // Buf", &link),
            "x: <a href=\"m.html#struct.Buf\">Buf</a>, y: Bufs // Buf"
        );
    }

    /// The constructs std's doc comments write beyond the basics: a code span across lines or
    /// holding backticks, an unclosed backtick, a table, and literals in code holding quotes.
    #[test]
    fn renders_what_std_writes() {
        let none = |_: &str| None;
        assert_eq!(
            inline("a `b\nc` and ``x `y` z`` then `d"),
            "a <code>b\nc</code> and <code>x `y` z</code> then `d"
        );
        assert_eq!(
            html("| a | `b|c` |\n|---|:-:|\n| 1 | **2** |\n\nAfter.\n", &none),
            "<table>\n<thead><tr><th>a</th><th><code>b|c</code></th></tr></thead>\n<tbody>\n<tr><td>1</td><td><strong>2</strong></td></tr>\n</tbody>\n</table>\n<p>After.</p>\n"
        );
        assert_eq!(html("| not a table |\n", &none), "<p>| not a table |</p>\n");
        let link = |w: &str| (w == "Buf").then(|| "b.html".to_string());
        assert_eq!(
            linked("f(\"a\\\" Buf\", '\"', Buf)", &link),
            "f(&quot;a\\&quot; Buf&quot;, '&quot;', <a href=\"b.html\">Buf</a>)"
        );
    }

    /// Decision 10961: only an empty anchor with a plain id passes through, and a link only to
    /// `http:`, `https:`, a relative path or a fragment; anything else is escaped text.
    #[test]
    fn escapes_what_a_doc_comment_could_run() {
        let none = |_: &str| None;
        assert_eq!(
            html("<a id=\"x\"><script>alert(1)</script></a>\n", &none),
            "<p>&lt;a id=&quot;x&quot;&gt;&lt;script&gt;alert(1)&lt;/script&gt;&lt;/a&gt;</p>\n"
        );
        assert_eq!(
            inline("a <a id=\"x\" onclick=\"f()\"></a> <a id=\"y.z-1_\"></a>"),
            "a &lt;a id=&quot;x&quot; onclick=&quot;f()&quot;&gt;&lt;/a&gt; <a id=\"y.z-1_\"></a>"
        );
        assert_eq!(
            inline("[t](javascript:alert(1)) [u](JavaScript:x) [v](data:text/html,x)"),
            "[t](javascript:alert(1)) [u](JavaScript:x) [v](data:text/html,x)"
        );
        assert_eq!(inline("[w](java\tscript:x)"), "[w](java\tscript:x)");
        assert_eq!(
            inline("[a](https://x.org) [b](HTTP://y) [c](m.html#f) [d](#g) [e](../d/p.html?q=a:b)"),
            "<a href=\"https://x.org\">a</a> <a href=\"HTTP://y\">b</a> <a href=\"m.html#f\">c</a> <a href=\"#g\">d</a> <a href=\"../d/p.html?q=a:b\">e</a>"
        );
    }
}
