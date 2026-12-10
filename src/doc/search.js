// The reference's search box: a pure engine over `search-index.js` (`self.weirSearch`, tested by
// playground/doc-search.test.mjs) and the page shell that drives it. A classic script, not a
// module: pages opened from file:// cannot import modules in Chrome.
"use strict";

(() => {
  const KIND_WORDS = new Set(
    "effect op limit struct field enum variant fn extern handler clause trait method impl const type".split(" "),
  );
  const TYPE_KINDS = ["struct", "enum", "type", "effect", "trait", "handler", "limit"];
  const LOW_KINDS = new Set(["field", "variant", "clause", "impl"]);
  // Words of a type's text that name no type (the index drops them too).
  const NOT_TYPES = new Set(["mut", "dyn", "impl", "fn", "held", "self", "Unit"]);
  const WILD = null;

  const EXACT = 0;
  const PREFIX = 1;
  const PATH = 2;
  const SUBSTRING = 3;
  const FUZZY = 4;
  const SUMMARY = 5;

  const words = (s) => s.toLowerCase().match(/[a-z0-9_]+/g) ?? [];

  function prepare(index) {
    const { kinds, modules, items: raw } = index;
    const byPath = modules.map((_, m) => m).sort((a, b) => (modules[a][0] < modules[b][0] ? -1 : modules[a][0] > modules[b][0] ? 1 : a - b));
    const modRank = new Array(modules.length);
    byPath.forEach((m, rank) => (modRank[m] = rank));
    const vocab = new Set();
    const low = (list) => list.map((t) => t.toLowerCase());
    const items = raw.map(([k, name, m, parent, , summary, , sig], i) => {
      const kind = kinds[k];
      const path = modules[m][0].toLowerCase().split("::");
      if (parent >= 0) path.push(raw[parent][1].toLowerCase());
      if (TYPE_KINDS.includes(kind)) vocab.add(name.toLowerCase());
      let s = null;
      if (sig) {
        const [inputs, output, row, handles] = sig;
        s = { inputs: inputs.map(low), output: low(output), row: low(row), handles: handles.toLowerCase() };
        for (const t of [...s.inputs, s.output, s.row]) for (const n of t) if (n !== "_") vocab.add(n);
        if (s.handles) vocab.add(s.handles);
      }
      return {
        i,
        kind,
        name: name.toLowerCase(),
        path,
        member: parent >= 0 ? 1 : 0,
        low: LOW_KINDS.has(kind) ? 1 : 0,
        mod: modRank[m],
        summary: words(summary),
        sig: s,
      };
    });
    return { index, items, vocab };
  }

  // The index of the first depth-0 match of `re` (sticky) in `s`, -1 when none.
  function topLevel(s, re) {
    let depth = 0;
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if ("<([{".includes(c)) depth++;
      else if (">)]}".includes(c) && !(c === ">" && s[i - 1] === "-")) depth = Math.max(0, depth - 1);
      else if (depth === 0) {
        re.lastIndex = i;
        if (re.test(s)) return i;
      }
    }
    return -1;
  }

  function splitTop(s) {
    const parts = [];
    let rest = s;
    for (let at; (at = topLevel(rest, /,/y)) >= 0; rest = rest.slice(at + 1)) parts.push(rest.slice(0, at));
    parts.push(rest);
    return parts;
  }

  // Whether `s` is one parenthesized group: `(A, B)` but not `(A) -> (B)`.
  function wrapped(s) {
    if (s[0] !== "(" || s.at(-1) !== ")") return false;
    let depth = 0;
    for (let i = 0; i < s.length - 1; i++) {
      if (s[i] === "(") depth++;
      else if (s[i] === ")" && --depth === 0) return false;
    }
    return true;
  }

  // A type's text as the index flattens it: its type names in preorder.
  function flatten(text) {
    const s = text.replace(/\{[^{}]*\}/g, " ").replace(/'\w+/g, " ").replace(/(?:[A-Za-z_]\w*\s*::\s*)+/g, "");
    const out = [];
    const ids = s.match(/[A-Za-z_]\w*/g) ?? [];
    for (let i = 0; i < ids.length; i++) {
      if (ids[i] === "in") i++;
      else if (!NOT_TYPES.has(ids[i])) out.push(ids[i]);
    }
    return out;
  }

  function parse(query) {
    let text = String(query ?? "").trim();
    let kind = null;
    const k = /^([A-Za-z]+)\s*:(?!:)\s*/.exec(text);
    if (k && KIND_WORDS.has(k[1].toLowerCase())) {
      kind = k[1].toLowerCase();
      text = text.slice(k[0].length);
    }
    if (/->/.test(text) || /(?:^|\s)with(?:\s|$)/.test(text) || /^for(?:\s|$)/.test(text)) {
      const q = { mode: "type", kind, text, inputs: [], output: null, effects: [], handles: "" };
      if (/^for(?:\s|$)/.test(text)) {
        q.handles = (text.slice(3).match(/[A-Za-z_]\w*/) ?? [""])[0];
        return q;
      }
      let rest = text;
      const w = topLevel(rest, /(?:^|(?<=\s))with(?:\s|$)/y);
      if (w >= 0) {
        q.effects = rest.slice(w + 4).replace(/<[^<>]*>/g, " ").match(/[A-Za-z_]\w*/g) ?? [];
        rest = rest.slice(0, w);
      }
      const a = topLevel(rest, /->/y);
      if (a >= 0) {
        const out = rest.slice(a + 2).trim();
        if (out) q.output = flatten(out);
        rest = rest.slice(0, a);
      }
      rest = rest.trim();
      if (wrapped(rest)) rest = rest.slice(1, -1);
      q.inputs = splitTop(rest).map(flatten).filter((t) => t.length);
      return q;
    }
    const lower = text.toLowerCase();
    const segs = lower.split("::").map((s) => s.trim());
    const last = segs.pop();
    return { mode: "name", kind, text, last, quals: segs.filter(Boolean), path: segs.length > 0, words: words(lower) };
  }

  // Optimal string alignment distance, or `max + 1` once it must exceed `max`.
  function distance(a, b, max) {
    if (Math.abs(a.length - b.length) > max) return max + 1;
    let prev2 = null;
    let prev = Array.from({ length: b.length + 1 }, (_, j) => j);
    for (let i = 1; i <= a.length; i++) {
      const row = [i];
      let best = i;
      for (let j = 1; j <= b.length; j++) {
        const cost = a[i - 1] === b[j - 1] ? 0 : 1;
        let d = Math.min(prev[j] + 1, row[j - 1] + 1, prev[j - 1] + cost);
        if (prev2 && i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) d = Math.min(d, prev2[j - 2] + 1);
        row.push(d);
        best = Math.min(best, d);
      }
      if (best > max) return max + 1;
      prev2 = prev;
      prev = row;
    }
    return prev[b.length];
  }

  // How the qualifiers of `map::get` sit in an item's path: 0 ending it, 1 in order with gaps, -1 not.
  function qualified(path, quals) {
    if (!quals.length) return 0;
    const tail = path.slice(path.length - quals.length);
    if (tail.length === quals.length && tail.every((s, i) => s === quals[i])) return 0;
    let i = 0;
    for (const s of path) if (s === quals[i]) i++;
    return i === quals.length ? 1 : -1;
  }

  function rankName(p, q) {
    const fit = qualified(p.path, q.quals);
    if (fit >= 0) {
      const name = p.name;
      const last = q.last;
      let tier = -1;
      let sub = 0;
      if (name === last) tier = EXACT;
      else if (name.startsWith(last)) tier = PREFIX;
      else if (last && name.includes(last)) tier = SUBSTRING;
      else if (last.length >= 4 && !/\s/.test(last)) {
        const d = distance(last, name, last.length >= 8 ? 2 : 1);
        if (d <= (last.length >= 8 ? 2 : 1)) [tier, sub] = [FUZZY, d];
      }
      if (fit === 1 && (tier === EXACT || tier === PREFIX)) [tier, sub] = [PATH, tier];
      if (tier >= 0) return [tier, sub];
    }
    if (!q.path && q.words.length && q.words.every((w) => p.summary.some((s) => (w.length >= 3 ? s.startsWith(w) : s === w)))) return [SUMMARY, 0];
    return null;
  }

  // The cost of finding query type `q` inside item type `t` (a subsequence, a wildcard matching any
  // one name), or -1: each name of `t` left unmatched costs 1, a generic one nothing, so `HashMap`
  // finds `HashMap<K, V>` at no cost. An item generic takes a concrete name only at the same
  // position, and a head name only as the whole type (`T`), so `fn(E) -> T` does not absorb
  // `Buf<u8>`; it costs more than a concrete match so fully generic items sink below them.
  function fits(q, t) {
    let cost = 0;
    let j = 0;
    for (let i = 0; i < q.length; i++) {
      for (;; j++) {
        if (j === t.length) return -1;
        if (q[i] === WILD) {
          cost += 1;
          break;
        }
        if (t[j] === q[i]) break;
        if (t[j] === "_" && j === i && (i > 0 || t.length === 1)) {
          cost += 2;
          break;
        }
        if (t[j] !== "_") cost += 1;
      }
      j++;
    }
    for (; j < t.length; j++) if (t[j] !== "_") cost += 1;
    return cost;
  }

  // The cheapest-first assignment of every query input to a distinct item input, its cost or -1.
  function assign(qs, ts) {
    const options = qs.map((q) => ts.map((t, j) => [fits(q, t), j]).filter(([c]) => c >= 0).sort((a, b) => a[0] - b[0]));
    const used = new Array(ts.length).fill(false);
    const go = (i) => {
      if (i === qs.length) return 0;
      for (const [c, j] of options[i]) {
        if (used[j]) continue;
        used[j] = true;
        const rest = go(i + 1);
        used[j] = false;
        if (rest >= 0) return c + rest;
      }
      return -1;
    };
    return go(0);
  }

  function rankType(p, q) {
    const s = p.sig;
    if (!s) return null;
    if (q.handles) return s.handles === q.handles ? 0 : null;
    if (!q.effects.every((e) => s.row.includes(e))) return null;
    let cost = 0;
    if (q.output) {
      const c = q.output.length ? fits(q.output, s.output) : s.output.length ? -1 : 0;
      if (c < 0) return null;
      cost += c;
    }
    const c = assign(q.inputs, s.inputs);
    if (c < 0) return null;
    // A query without inputs leaves them open: a method's receiver costs nothing then.
    return cost + c + (q.inputs.length ? 3 * (s.inputs.length - q.inputs.length) : 0);
  }

  function kindFilter(kind) {
    if (!kind) return () => true;
    const set = new Set(kind === "type" ? TYPE_KINDS : [kind]);
    return (p) => set.has(p.kind);
  }

  function search(prepared, query, limit = Infinity) {
    const q = parse(query);
    const keep = kindFilter(q.kind);
    const hits = [];
    if (q.mode === "type") {
      const resolve = (n) => (n === "_" || /^[A-Z]$/.test(n) || !prepared.vocab.has(n.toLowerCase()) ? WILD : n.toLowerCase());
      const tq = {
        inputs: q.inputs.map((t) => t.map(resolve)),
        output: q.output && q.output.map(resolve),
        effects: q.effects.map((e) => e.toLowerCase()),
        handles: q.handles.toLowerCase(),
      };
      if (!tq.handles && !tq.effects.length && !tq.inputs.length && !tq.output) return [];
      for (const p of prepared.items) {
        if (!keep(p)) continue;
        const cost = rankType(p, tq);
        if (cost !== null) hits.push({ p, key: [cost, p.name.length, p.mod, p.i], score: -cost });
      }
    } else {
      if (!q.kind && !q.last && !q.quals.length) return [];
      for (const p of prepared.items) {
        if (!keep(p)) continue;
        const r = rankName(p, q);
        if (r) hits.push({ p, key: [r[0], r[1], p.low, p.member, p.name.length, p.mod, p.i], score: 100 - 10 * r[0] - r[1] });
      }
    }
    hits.sort((a, b) => {
      for (let i = 0; i < a.key.length; i++) if (a.key[i] !== b.key[i]) return a.key[i] - b.key[i];
      return 0;
    });
    return hits.slice(0, limit).map((h) => ({ item: h.p.i, score: h.score }));
  }

  self.weirSearch = { prepare, parse, search };

  if (typeof document === "undefined") return;

  const here = document.currentScript?.src || location.href;
  const form = document.querySelector("form.search");
  const box = document.getElementById("search");
  const main = document.querySelector("main");
  if (!form || !box || !main) return;
  form.hidden = false;
  form.addEventListener("submit", (e) => e.preventDefault());

  const LIMIT = 200;
  let prepared = null;
  let loading = null;
  let results = null;
  let selected = 0;

  const escape = (s) => s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  // A code span closes at the first run of exactly as many backticks as open it (CommonMark).
  const prose = (s) => escape(s).replace(/(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)/g, (_, _ticks, code) => `<code>${code.trim()}</code>`);

  function load() {
    loading ??= new Promise((resolve, reject) => {
      const s = document.createElement("script");
      s.src = new URL("search-index.js", here).href;
      s.onload = () => (self.weirSearchIndex ? resolve(prepare(self.weirSearchIndex)) : reject(new Error("empty index")));
      s.onerror = () => reject(new Error("no search-index.js"));
      document.head.append(s);
    }).then(
      (p) => {
        prepared = p;
        run();
      },
      () => {
        if (box.value.trim()) show(`<p class="results-head">The search index did not load.</p>`);
      },
    );
    return loading;
  }

  function section() {
    if (!results) {
      results = document.createElement("section");
      results.id = "search-results";
      results.setAttribute("aria-live", "polite");
      results.addEventListener("click", (e) => {
        const a = e.target.closest?.("a");
        if (a && a.pathname === location.pathname) leave();
      });
      main.after(results);
    }
    return results;
  }

  // `body.searching` shows the results in place of the page (style.css).
  function show(html) {
    section().innerHTML = html;
    document.body.classList.add("searching");
  }

  function remember(q) {
    const url = new URL(location.href);
    if ((url.searchParams.get("search") ?? "") === q) return;
    url.hash = "";
    if (q) url.searchParams.set("search", q);
    else url.searchParams.delete("search");
    history.replaceState(history.state, "", url);
  }

  function leave() {
    box.value = "";
    remember("");
    document.body.classList.remove("searching");
  }

  function reading(q) {
    if (q.mode !== "type") return "";
    const parts = [];
    if (q.handles) parts.push(`handlers for <code>${escape(q.handles)}</code>`);
    if (q.inputs.length) parts.push(`taking ${q.inputs.map((t) => `<code>${escape(t.join(" "))}</code>`).join(", ")}`);
    if (q.output) parts.push(q.output.length ? `returning <code>${escape(q.output.join(" "))}</code>` : "returning nothing");
    if (q.effects.length) parts.push(`with ${q.effects.map((e) => `<code>${escape(e)}</code>`).join(", ")}`);
    if (!parts.length) parts.push("a signature: <code>T, U -&gt; R with E</code> or <code>for E</code>");
    return `<p class="results-hint">Searched for ${parts.join(", ")}; single capitals and names the reference never mentions match any type.</p>`;
  }

  function run() {
    const q = box.value.trim();
    remember(q);
    if (!q) {
      document.body.classList.remove("searching");
      return;
    }
    if (!prepared) {
      load();
      return;
    }
    const { index } = prepared;
    const hits = search(prepared, q);
    selected = 0;
    if (!hits.length) {
      show(`<p class="results-head">No results for <code>${escape(q)}</code></p>${reading(parse(q))}`);
      return;
    }
    const rows = hits.slice(0, LIMIT).map(({ item }, n) => {
      const [k, name, m, parent, anchor, summary, decl] = index.items[item];
      const [path, href] = index.modules[m];
      const kind = index.kinds[k];
      const owner = parent >= 0 ? `${escape(index.items[parent][1])}::` : "";
      return (
        `<li class="result${n === 0 ? " selected" : ""}"><a href="${escape(href)}#${escape(anchor)}">` +
        `<span class="badge k-${kind}">${kind}</span>` +
        `<span class="path"><span class="mod">${escape(path)}::</span>${owner}<b>${escape(name)}</b></span>` +
        `<code class="decl">${escape(decl)}</code>` +
        `<span class="summary">${prose(summary)}</span></a></li>`
      );
    });
    const count = `${hits.length} result${hits.length === 1 ? "" : "s"}`;
    show(`<p class="results-head">${count} for <code>${escape(q)}</code></p><ol class="results">${rows.join("")}</ol>`);
  }

  function select(step) {
    const items = results ? results.querySelectorAll("li.result") : [];
    if (!items.length) return;
    items[selected]?.classList.remove("selected");
    selected = Math.max(0, Math.min(items.length - 1, selected + step));
    items[selected].classList.add("selected");
    items[selected].scrollIntoView({ block: "nearest" });
  }

  box.addEventListener("focus", load);
  box.addEventListener("input", run);
  box.addEventListener("keydown", (e) => {
    if (e.key === "Escape") {
      e.preventDefault();
      box.value = "";
      run();
    } else if (e.key === "ArrowDown" || e.key === "ArrowUp") {
      e.preventDefault();
      select(e.key === "ArrowDown" ? 1 : -1);
    } else if (e.key === "Enter") {
      e.preventDefault();
      if (document.body.classList.contains("searching")) results.querySelectorAll("li.result a")[selected]?.click();
    }
  });
  document.addEventListener("keydown", (e) => {
    if ((e.key !== "/" && e.key !== "s") || e.ctrlKey || e.metaKey || e.altKey) return;
    const t = e.target;
    if (t instanceof Element && (t.closest("input, textarea, select") || t.isContentEditable)) return;
    e.preventDefault();
    box.focus();
    box.select();
  });

  const initial = new URLSearchParams(location.search).get("search");
  if (initial) {
    box.value = initial;
    load();
  }
})();
