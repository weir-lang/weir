// The landing page's build (landing/build.mjs): what a sample shows, and that its link opens the
// program in the playground; and the README's two logos against the site's.
// Usage: node --test playground/   (`just playground-test`)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { link, page, parse, samples, template } from "./landing/build.mjs";
import { unb64url } from "./web/play/share.js";

// play/app.js `linked` on a `#code=` link.
const opened = async (href) => {
  const bytes = unb64url(href.slice(href.indexOf("#code=") + 6));
  return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream("deflate-raw"))).text();
};

test("a sample shows the lines between its imports and its fold; the playground gets all of them", () => {
  const s = parse(
    'use std::buf::Buf;\n\nfn main() {\n    helper()\n}\n\n// ---\nfn helper() {}\n\n//$ check\n//> error[R-X]: no\n//>  --> playground/landing/x.weir:4:5\n//>\n//> note: here\n',
  );
  assert.equal(s.shown, "fn main() {\n    helper()\n}");
  assert.equal(s.folded, true);
  assert.equal(s.program, "use std::buf::Buf;\n\nfn main() {\n    helper()\n}\n\nfn helper() {}\n");
  assert.equal(s.command, "check");
  assert.deepEqual(s.output, ["error[R-X]: no", " --> x.weir:4:5", "", "note: here"]);
  assert.equal(parse("fn main() {}\n\n//$ run\n//> outcome: value ()\n").folded, false);
  assert.throws(() => parse("fn main() {}\n"), /ends in/);
});

test("every sample is on the page, and its link opens its program", async () => {
  const all = samples();
  const html = page(template(), all);
  for (const [name, text] of Object.entries(all)) {
    const { program } = parse(text);
    const href = link(program);
    assert.ok(html.includes(`href="${href}"`), `${name}.weir's link`);
    assert.equal(await opened(href), program, `${name}.weir`);
  }
});

test("a template and its samples are one set", () => {
  const run = "fn main() {}\n\n//$ run\n//> outcome: value ()\n";
  assert.throws(() => page("<!--sample a-->", {}), /a\.weir, which is not beside it/);
  assert.throws(() => page("<!--sample a-->", { a: run, b: run }), /no slot of the template shows b\.weir/);
});

test("the README's logo is the site's logo in its dark colors on the dark background", () => {
  const read = (path) => readFileSync(new URL(path, import.meta.url), "utf8");
  const site = read("./web/logo.svg");
  const svg = read("../docs/logo.svg");
  const paths = (text) => [...text.matchAll(/ d="([^"]+)"/g)].map((m) => m[1]);
  const dark = (css) => css.split("@media (prefers-color-scheme: dark)")[1];
  const bg = dark(read("./web/theme.css")).match(/--bg: (#[0-9a-f]{6})/)[1];
  const fills = [...dark(site).matchAll(/fill: (#[0-9a-f]{6})/g)].map((m) => m[1]);
  assert.deepEqual(paths(svg), paths(site));
  assert.deepEqual([...svg.matchAll(/fill="(#[0-9a-f]{6})"/g)].map((m) => m[1]), [bg, ...fills]);
});
