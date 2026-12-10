// The Markdown docs/tutorial.md uses, and no more: `#`/`##`/`###` headings, paragraphs, `-` lists,
// pipe tables, fenced blocks, inline code (single or double backticks), `**bold**` and `*italic*`,
// and `<details><summary>…</summary>` … `</details>` lines that fold the blocks between them.
// Fences as tests/examples.rs reads them: ```weir is a program (`main.weir`), ```weir <path> a module
// file of every later program in the same lesson, ```text the program's `weir run` output and
// ```text <what> another command's (`shows`).
import { escape, highlight } from "../highlight.js";

function inline(s) {
  let out = "";
  const re = /``(.+?)``|`([^`]+)`|\*\*(.+?)\*\*|\*([^*\s][^*]*)\*/g;
  let last = 0;
  for (const m of s.matchAll(re)) {
    out += escape(s.slice(last, m.index));
    last = m.index + m[0].length;
    if (m[1] !== undefined || m[2] !== undefined) out += `<code>${escape(m[1] ?? m[2])}</code>`;
    else if (m[3] !== undefined) out += `<strong>${inline(m[3])}</strong>`;
    else out += `<em>${inline(m[4])}</em>`;
  }
  return out + escape(s.slice(last));
}

const cells = (row) => row.trim().replace(/^\||\|$/g, "").split("|").map((c) => c.trim());

// The command a ```text <what> block shows the output of, as tests/examples.rs `shows` runs it.
function shows(what) {
  const [cmd, arg] = what.split(" ");
  const coins = arg ? ` --coins ${arg}` : "";
  switch (cmd) {
    case "unchecked": return "weir run --unchecked";
    case "coins": return `weir run${coins}`;
    case "explain": return `weir run${coins} --explain-path`;
    case "trace": return `weir run${coins} --trace-steps`;
    default: return `weir ${what}`;
  }
}

// Lessons: `{title, html, programs}`, one per `##` section, the `#` section's prose as lesson 0.
// Each program maps `main.weir` and its modules to their texts; its block renders as a button
// that loads it.
export function lessons(md) {
  const out = [];
  let cur = null;
  let modules = {};
  const lines = md.split("\n");
  for (let i = 0; i < lines.length; i++) {
    const l = lines[i];
    const h = /^(#{1,3}) (.*)$/.exec(l);
    if (h && h[1].length < 3) {
      cur = { title: h[2], html: "", programs: [] };
      out.push(cur);
      modules = {};
      continue;
    }
    if (!cur || l.trim() === "") continue;
    if (h) {
      cur.html += `<h3>${inline(h[2])}</h3>`;
      continue;
    }
    const fence = /^```(\w*)(?: (.+))?$/.exec(l);
    if (fence) {
      const body = [];
      while (++i < lines.length && lines[i] !== "```") body.push(lines[i]);
      const text = body.join("\n");
      const [lang, info] = [fence[1], fence[2]];
      if (lang === "weir" && info) {
        modules[info] = text + "\n";
        cur.html += `<div class="module"><span class="file">${escape(info)}</span><pre>${highlight(text)}</pre></div>`;
      } else if (lang === "weir") {
        const files = { ...modules, "main.weir": text + "\n" };
        const n = cur.programs.push(files) - 1;
        const label = Object.keys(files).length > 1 ? `<span class="file">main.weir</span>` : "";
        cur.html += `<div class="program">${label}<button class="load" data-program="${n}">Open in editor</button><pre>${highlight(text)}</pre></div>`;
      } else {
        const label = lang === "text" && info ? `<span class="what">${escape(shows(info))}</span>` : "";
        cur.html += `<pre class="expected${info ? " " + info.split(" ")[0] : ""}">${label}${escape(text)}</pre>`;
      }
      continue;
    }
    const fold = /^<details><summary>(.*)<\/summary>$/.exec(l);
    if (fold) {
      cur.html += `<details class="fold"><summary>${inline(fold[1])}</summary>`;
      continue;
    }
    if (l === "</details>") {
      cur.html += "</details>";
      continue;
    }
    if (l.startsWith("|")) {
      const rows = [];
      for (; i < lines.length && lines[i].startsWith("|"); i++) rows.push(lines[i]);
      i--;
      const [head, , ...body] = rows;
      cur.html += `<table><tr>${cells(head).map((c) => `<th>${inline(c)}</th>`).join("")}</tr>` +
        body.map((r) => `<tr>${cells(r).map((c) => `<td>${inline(c)}</td>`).join("")}</tr>`).join("") + "</table>";
      continue;
    }
    if (l.startsWith("- ")) {
      const items = [];
      for (; i < lines.length && lines[i].startsWith("- "); i++) items.push(lines[i].slice(2));
      i--;
      cur.html += `<ul>${items.map((it) => `<li>${inline(it)}</li>`).join("")}</ul>`;
      continue;
    }
    const para = [l];
    while (i + 1 < lines.length && lines[i + 1].trim() !== "" && !/^(#|```|\||- )/.test(lines[i + 1])) para.push(lines[++i]);
    cur.html += `<p>${inline(para.join(" "))}</p>`;
  }
  return out;
}
