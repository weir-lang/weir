// The landing page: web/index.html, from the template (index.html here) and the sample programs
// beside it. Each `<!--sample NAME-->` in the template becomes NAME.weir's code, colored by the
// playground's highlighter, over what `weir` prints for it, with a link that opens the program in
// the playground; `<!--signature NAME FN-->` becomes the signature of `fn FN` in NAME.weir.
//
// A sample is a whole program that ends in a footer: a `//$ <command>` line (`run`, `check`, or
// `explore --stop-on-failure`) and the `//> ` lines `weir <command>` prints for it, which
// tests/examples.rs holds exact. The page shows an excerpt of it, the lines after its `use` lines
// and before its `// ---` line (the fold); the playground opens all of them.
// Usage: node playground/landing/build.mjs   (`just landing`)
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { deflateRawSync } from "node:zlib";
import { escape, highlight } from "../web/highlight.js";
import { b64url } from "../web/play/share.js";

const HERE = new URL(".", import.meta.url);
// The directory a diagnostic names a sample by, as tests/examples.rs runs it from the root.
const DIR = "playground/landing/";
const FOLD = "// ---";

// `{shown, folded, program, command, output}` of a sample's text: the lines the page shows,
// whether the program has others, the program the playground opens, and the footer's command
// and lines.
export function parse(text) {
  const lines = text.trimEnd().split("\n");
  const at = lines.findIndex((l) => l.startsWith("//$ "));
  if (at < 0 || !lines.slice(at + 1).every((l) => l.startsWith("//>")) || at + 1 === lines.length) {
    throw new Error("a sample ends in a `//$ <command>` line and the `//> ` lines it prints");
  }
  const body = lines.slice(0, at).join("\n").trimEnd().split("\n");
  const fold = body.indexOf(FOLD);
  const from = body.findIndex((l) => l !== "" && !l.startsWith("use "));
  return {
    shown: body.slice(from, fold < 0 ? body.length : fold).join("\n").trimEnd(),
    folded: from > 0 || fold >= 0,
    program: `${body.filter((_, i) => i !== fold).join("\n")}\n`,
    command: lines[at].slice(4),
    output: lines.slice(at + 1).map((l) => l.slice(4).replaceAll(DIR, "")),
  };
}

// The playground's link to `program`: play/app.js `linked` inflates what follows `#code=`.
export const link = (program) => `play/#code=${b64url(deflateRawSync(program))}`;

// A line of `weir`'s output: a diagnostic's header (`error[R-X]: …`, `note: …`, `help: …`) and
// the `--> file:line:col` under it colored, a halted outcome marked.
function outputLine(line) {
  const head = /^(error\[[\w-]+\]|warning\[[\w-]+\]|note|help): (.*)$/.exec(line);
  if (head) {
    const [, what, rest] = head;
    const cls = what.startsWith("error") ? "err" : "note";
    return `<span class="${cls}">${escape(what)}</span>: ${escape(rest)}`;
  }
  const arrow = /^(\s*--> )(\S+:\d+:\d+)$/.exec(line);
  if (arrow) return `${escape(arrow[1])}<span class="pos">${escape(arrow[2])}</span>`;
  const halt = /^(outcome: )(halt .*)$/.exec(line);
  return halt ? `${halt[1]}<span class="err">${escape(halt[2])}</span>` : escape(line);
}

function figure(name, s) {
  const rejected = s.output.some((l) => l.startsWith("error["));
  const open = s.folded ? "Open the whole program" : "Open in the playground";
  return [
    `<figure class="sample${rejected ? " rejected" : ""}">`,
    `<figcaption><span>${name}.weir${s.folded ? " <i>excerpt</i>" : ""}</span>` +
      `<a href="${link(s.program)}" aria-label="${open}: ${name}.weir">${open} <span aria-hidden="true">→</span></a></figcaption>`,
    `<pre class="code"><code>${highlight(s.shown)}</code></pre>`,
    `<div class="term"><p><span class="prompt">$</span> weir ${escape(s.command)} ${name}.weir</p>`,
    `<pre>${s.output.map(outputLine).join("\n")}</pre></div>`,
    `</figure>`,
  ].join("\n");
}

function signature(name, s, fn) {
  const line = s.program.split("\n").find((l) => l.startsWith(`fn ${fn}(`));
  if (!line) throw new Error(`${name}.weir has no \`fn ${fn}\``);
  return highlight(line.replace(/ \{$/, ""));
}

// The page: `template` with each slot filled from `samples` (name → text). A slot naming no
// sample, and a sample no slot names, are errors: the page and its programs stay one set.
export function page(template, samples) {
  const parsed = new Map(Object.entries(samples).map(([name, text]) => [name, parse(text)]));
  const used = new Set();
  const sample = (name) => {
    const s = parsed.get(name);
    if (!s) throw new Error(`the template names ${name}.weir, which is not beside it`);
    used.add(name);
    return s;
  };
  const html = template
    .replace(/<!--sample (\w+)-->/g, (_, name) => figure(name, sample(name)))
    .replace(/<!--signature (\w+) (\w+)-->/g, (_, name, fn) => signature(name, sample(name), fn));
  const unused = [...parsed.keys()].filter((n) => !used.has(n));
  if (unused.length) throw new Error(`no slot of the template shows ${unused.map((n) => `${n}.weir`).join(", ")}`);
  return html;
}

// The samples beside the template: name → text.
export function samples() {
  const names = readdirSync(HERE).filter((f) => f.endsWith(".weir"));
  return Object.fromEntries(names.map((f) => [f.slice(0, -5), readFileSync(new URL(f, HERE), "utf8")]));
}

export const template = () => readFileSync(new URL("index.html", HERE), "utf8");

if (import.meta.main) {
  writeFileSync(new URL("../web/index.html", HERE), page(template(), samples()));
}
