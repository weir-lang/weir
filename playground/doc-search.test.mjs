// The reference's search engine (src/doc/search.js) without a page: name ranking tiers, paths,
// kind filters, typos, summary words, type and effect queries, and a parser that never throws.
// Usage: node --test playground/   (just playground-test)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import vm from "node:vm";

const source = readFileSync(new URL("../src/doc/search.js", import.meta.url), "utf8");

function load() {
  const context = {};
  context.self = context;
  vm.runInNewContext(source, context, { filename: "search.js" });
  return context;
}

const { weirSearch } = load();

// Three modules shaped as `weir doc` writes them; sigs as the index flattens them.
const index = {
  kinds: ["effect", "op", "limit", "struct", "field", "enum", "variant", "fn", "extern", "handler", "clause", "trait", "method", "impl", "const"],
  modules: [
    ["std::alloc", "std.alloc.html"],
    ["std::map", "std.map.html"],
    ["std::text", "std.text.html"],
  ],
  items: [
    [3, "HashMap", 1, -1, "struct.HashMap", "A hash map from `K` to `V`.", "pub struct HashMap<K, V>", 0],
    [12, "new", 1, 0, "method.HashMap.new", "Creates an empty map.", "pub fn new() -> HashMap<K, V>", [[], ["HashMap", "_", "_"], [], ""]],
    [12, "get", 1, 0, "method.HashMap.get", "Returns the value stored under `k`.", "pub fn get(&self, k: &K) -> Option<&V>", [[["HashMap", "_", "_"], ["_"]], ["Option", "_"], [], ""]],
    [12, "get_mut", 1, 0, "method.HashMap.get_mut", "Returns the value under `k`, to change it.", "pub fn get_mut(&mut self, k: &K) -> Option<&mut V>", [[["HashMap", "_", "_"], ["_"]], ["Option", "_"], [], ""]],
    [12, "insert", 1, 0, "method.HashMap.insert", "Inserts `v` under `k`, returning the value it replaces.", "pub fn insert(&mut self, k: K, v: V) -> Option<V> with Alloc", [[["HashMap", "_", "_"], ["_"], ["_"]], ["Option", "_"], ["Alloc"], ""]],
    [12, "insert_all", 1, 0, "method.HashMap.insert_all", "Inserts every pair of `it`.", "pub fn insert_all(&mut self, it: Iter<(K, V)>) with Alloc", [[["HashMap", "_", "_"], ["Iter", "_", "_"]], [], ["Alloc"], ""]],
    [12, "try_get", 1, 0, "method.HashMap.try_get", "Returns the value under `k` or says it is missing.", "pub fn try_get(&self, k: &K) -> Result<&V, Missing>", [[["HashMap", "_", "_"], ["_"]], ["Result", "_", "Missing"], [], ""]],
    [12, "len", 1, 0, "method.HashMap.len", "Counts the entries.", "pub fn len(&self) -> usize", [[["HashMap", "_", "_"]], ["usize"], [], ""]],
    [5, "Entry", 1, -1, "enum.Entry", "A slot in a map, occupied or vacant.", "pub enum Entry<K, V>", 0],
    [6, "Occupied", 1, 8, "variant.Entry.Occupied", "The key is present.", "Occupied(K, V)", 0],
    [6, "Vacant", 1, 8, "variant.Entry.Vacant", "The key is absent.", "Vacant(K)", 0],
    [7, "reinsert", 1, -1, "fn.reinsert", "Moves every entry of `m` into a fresh table.", "pub fn reinsert<K, V>(m: HashMap<K, V>) -> HashMap<K, V> with Alloc", [[["HashMap", "_", "_"]], ["HashMap", "_", "_"], ["Alloc"], ""]],
    [7, "inset", 2, -1, "fn.inset", "Pads `s` with `n` spaces on the left.", "pub fn inset(s: &Str, n: usize) -> Str with Alloc", [[["Str"], ["usize"]], ["Str"], ["Alloc"], ""]],
    [7, "parse", 2, -1, "fn.parse", "Reads a decimal integer.", "pub fn parse(s: &Str) -> Result<Int, ParseError> with Throw", [[["Str"]], ["Result", "Int", "ParseError"], ["Throw"], ""]],
    [3, "ParseError", 2, -1, "struct.ParseError", "Why `parse` refused its input.", "pub struct ParseError", 0],
    [4, "at", 2, 14, "field.ParseError.at", "Byte offset of the first bad character.", "pub at: usize", 0],
    [7, "repeat", 2, -1, "fn.repeat", "Concatenates `n` copies of `s`.", "pub fn repeat(s: &Str, n: usize) -> Str with Alloc", [[["Str"], ["usize"]], ["Str"], ["Alloc"], ""]],
    [7, "get", 2, -1, "fn.get", "Returns the `i`th character of `s`.", "pub fn get(s: &Str, i: usize) -> Option<char>", [[["Str"], ["usize"]], ["Option", "char"], [], ""]],
    [0, "Alloc", 0, -1, "effect.Alloc", "Allocates memory.", "pub effect Alloc", 0],
    [1, "alloc", 0, 18, "op.Alloc.alloc", "Returns `n` fresh bytes.", "fn alloc(n: usize) -> Ptr<u8>;", [[["usize"]], ["Ptr", "u8"], ["Alloc"], ""]],
    [1, "free", 0, 18, "op.Alloc.free", "Gives back the block at `p`.", "fn free(p: Ptr<u8>);", [[["Ptr", "u8"]], [], ["Alloc"], ""]],
    [9, "Bump", 0, -1, "handler.Bump", "Allocates by bumping a pointer through `buf`; frees nothing.", "pub handler Bump(buf: Buf<u8>) for Alloc", [[["Buf", "u8"]], [], [], "Alloc"]],
    [10, "alloc", 0, 21, "clause.Bump.alloc", "Takes the next `n` bytes of `buf`.", "alloc(n)", 0],
    [3, "Buf", 0, -1, "struct.Buf", "A growable byte buffer.", "pub struct Buf<T>", 0],
    [14, "PAGE", 0, -1, "const.PAGE", "Bytes in one page.", "pub const PAGE: usize", 0],
    [7, "pick", 2, -1, "fn.pick", "Chooses `a` or `b`.", "pub fn pick<T>(a: T, b: T) -> Choice<T>", [[["_"], ["_"]], ["Choice", "_"], [], ""]],
  ],
};

const prepared = weirSearch.prepare(index);

// The display paths of a query's results, best first.
function find(query, limit) {
  return Array.from(weirSearch.search(prepared, query, limit), ({ item }) => {
    const [, name, m, parent] = index.items[item];
    return `${index.modules[m][0]}::${parent >= 0 ? `${index.items[parent][1]}::` : ""}${name}`;
  });
}

test("the script runs without a page and defines only the engine", () => {
  const context = load();
  assert.deepEqual(Object.keys(context).sort(), ["self", "weirSearch"]);
  assert.deepEqual(Object.keys(context.weirSearch).sort(), ["parse", "prepare", "search"]);
});

test("exact names rank above prefixes, substrings and typos", () => {
  assert.deepEqual(find("insert"), [
    "std::map::HashMap::insert",
    "std::map::HashMap::insert_all",
    "std::map::reinsert",
    "std::text::inset",
  ]);
});

test("names match whatever their case", () => {
  assert.deepEqual(find("INSERT"), find("insert"));
  assert.equal(find("hashmap")[0], "std::map::HashMap");
});

test("a top-level item ranks above a member of the same name, fields and clauses last", () => {
  assert.deepEqual(find("get").slice(0, 3), ["std::text::get", "std::map::HashMap::get", "std::map::HashMap::get_mut"]);
  assert.deepEqual(find("alloc").slice(0, 3), ["std::alloc::Alloc", "std::alloc::Alloc::alloc", "std::alloc::Bump::alloc"]);
});

test("an owner-qualified name finds the method, exact before prefix", () => {
  assert.deepEqual(find("HashMap::get"), ["std::map::HashMap::get", "std::map::HashMap::get_mut", "std::map::HashMap::try_get"]);
  assert.deepEqual(find("text::get"), ["std::text::get"]);
});

test("a module-qualified name finds the members inside it", () => {
  assert.deepEqual(find("map::insert"), ["std::map::HashMap::insert", "std::map::HashMap::insert_all", "std::map::reinsert"]);
  assert.equal(find("std::map::HashMap")[0], "std::map::HashMap");
  assert.deepEqual(find("alloc::free"), ["std::alloc::Alloc::free"]);
  assert.deepEqual(find("nowhere::get"), []);
});

test("a kind prefix filters the results", () => {
  assert.deepEqual(find("fn:get"), ["std::text::get"]);
  assert.deepEqual(find("method:get"), ["std::map::HashMap::get", "std::map::HashMap::get_mut", "std::map::HashMap::try_get"]);
  assert.deepEqual(find("type:parse"), ["std::text::ParseError"]);
  assert.deepEqual(find("op:"), ["std::alloc::Alloc::free", "std::alloc::Alloc::alloc"]);
  assert.equal(find("fn:").length, 6);
});

test("a typo still finds the name", () => {
  assert.ok(find("insrt").includes("std::map::HashMap::insert"));
  assert.deepEqual(find("inesrt"), ["std::map::HashMap::insert"]);
  assert.deepEqual(find("hashmpa"), ["std::map::HashMap"]);
  // Short words are too easily one edit from anything.
  assert.deepEqual(find("gt"), []);
});

test("words of the summary match when no name does, below every name", () => {
  assert.deepEqual(find("decimal integer"), ["std::text::parse"]);
  assert.deepEqual(find("fresh bytes"), ["std::alloc::Alloc::alloc"]);
  assert.equal(find("alloc").at(-1), "std::alloc::Bump");
  assert.deepEqual(find("decimal giraffe"), []);
});

test("a result list honours its limit and an empty query finds nothing", () => {
  assert.deepEqual(find("get", 1), ["std::text::get"]);
  assert.deepEqual(find(""), []);
  assert.deepEqual(find("   "), []);
});

test("a result's type may be found with a wildcard", () => {
  const out = find("-> Option<T>");
  assert.deepEqual(new Set(out), new Set(["std::map::HashMap::get", "std::map::HashMap::get_mut", "std::map::HashMap::insert", "std::text::get"]));
  assert.deepEqual(find("-> Option<Whatever>"), out);
  assert.deepEqual(find("-> Ptr<u8>"), ["std::alloc::Alloc::alloc"]);
});

test("inputs and output narrow the match, the closest first", () => {
  assert.equal(find("Str -> Result")[0], "std::text::parse");
  assert.deepEqual(find("&Str -> Result<Int, ParseError>"), ["std::text::parse"]);
  assert.deepEqual(find("HashMap<K, V>, K -> Option<V>").slice(0, 2), ["std::map::HashMap::get", "std::map::HashMap::get_mut"]);
  assert.deepEqual(find("-> Int"), ["std::text::parse"]);
  assert.deepEqual(find("-> ()"), ["std::alloc::Alloc::free", "std::alloc::Bump", "std::map::HashMap::insert_all"]);
  assert.deepEqual(find("-> Unit"), find("-> ()"));
});

test("inputs match in any order", () => {
  const out = find("usize, Str -> Str");
  assert.deepEqual(new Set(out), new Set(["std::text::inset", "std::text::repeat"]));
  assert.deepEqual(find("Str, usize -> Str"), out);
  assert.deepEqual(find("(usize, &mut Str) -> Str"), out);
});

test("an item's generic matches a concrete name only where the query's structure lines up", () => {
  // `Str` is no key of `HashMap<K, V>`: nothing with a bare `HashMap` receiver and no other input.
  assert.ok(!find("Str -> usize").includes("std::map::HashMap::len"));
  // A bare generic input does take `Str`, below the item whose input is `Str` itself.
  assert.deepEqual(find("Str -> Option"), ["std::text::get", "std::map::HashMap::get", "std::map::HashMap::get_mut", "std::map::HashMap::insert"]);
  // A bare `HashMap` is `HashMap<K, V>` whole: a generic that absorbs it ranks below.
  assert.deepEqual(find("HashMap, K ->").slice(0, 5), [
    "std::map::HashMap::get",
    "std::map::HashMap::get_mut",
    "std::map::HashMap::try_get",
    "std::map::HashMap::insert_all",
    "std::text::pick",
  ]);
});

test("an effect row lists exactly the items that perform it", () => {
  assert.deepEqual(new Set(find("with Alloc")), new Set([
    "std::map::HashMap::insert",
    "std::map::HashMap::insert_all",
    "std::map::reinsert",
    "std::text::inset",
    "std::text::repeat",
    "std::alloc::Alloc::alloc",
    "std::alloc::Alloc::free",
  ]));
  assert.deepEqual(find("with alloc"), find("with Alloc"));
  assert.deepEqual(find("Str -> Result with Throw"), ["std::text::parse"]);
  assert.deepEqual(find("with Alloc, Throw"), []);
  assert.deepEqual(new Set(find("fn: with Alloc")), new Set(["std::map::reinsert", "std::text::inset", "std::text::repeat"]));
});

test("a handled effect finds its handlers", () => {
  assert.deepEqual(find("for Alloc"), ["std::alloc::Bump"]);
  assert.deepEqual(find("for alloc"), ["std::alloc::Bump"]);
  assert.deepEqual(find("for Throw"), []);
});

test("parse reads the query's parts", () => {
  const plain = (v) => JSON.parse(JSON.stringify(v));
  assert.deepEqual(plain(weirSearch.parse("fn: &{s} mut Buf<u8>, [Str; 4] -> Option<std::map::Entry<K, V>> with Alloc, Throw<E>")), {
    mode: "type",
    kind: "fn",
    text: "&{s} mut Buf<u8>, [Str; 4] -> Option<std::map::Entry<K, V>> with Alloc, Throw<E>",
    inputs: [["Buf", "u8"], ["Str"]],
    output: ["Option", "Entry", "K", "V"],
    effects: ["Alloc", "Throw"],
    handles: "",
  });
  assert.equal(weirSearch.parse("std::map::get").mode, "name");
  assert.equal(weirSearch.parse("std::map::get").kind, null);
  assert.equal(weirSearch.parse("Type:Entry").kind, "type");
  assert.equal(weirSearch.parse("fn(T) -> U").mode, "type");
  assert.deepEqual(plain(weirSearch.parse("fn(T) -> U").inputs), [["T"]]);
});

test("parse and search never throw, whatever the query", () => {
  const odd = ["", "->", "with", "for", "<<<", ">>>", "fn:", "type:", "::", ":::", "a::::b", "-> ->", "with with", "for for", "((", "))", "{", "}", ",,,", "&", "'", "fn: ->", "->)", "(-> )", "\u0000", "🦀", "x".repeat(500), null, undefined, 42];
  const alphabet = "ab:<>()[]{},&-> withfor_T'\"\\";
  let seed = 7;
  for (let n = 0; n < 2000; n++) {
    let s = "";
    for (let len = n % 12; len > 0; len--) {
      seed = (seed * 1103515245 + 12345) % 2147483648;
      s += alphabet[seed % alphabet.length];
    }
    odd.push(s);
  }
  for (const q of odd) {
    assert.doesNotThrow(() => weirSearch.parse(q), `parse(${JSON.stringify(q)})`);
    assert.doesNotThrow(() => weirSearch.search(prepared, q), `search(${JSON.stringify(q)})`);
  }
  for (const q of ["->", "with", "with ", "for", "-> ", "fn:->"]) assert.deepEqual(find(q), [], q);
});
