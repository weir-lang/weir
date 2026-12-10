// Share names (web/play/share.js), which playground/api.js gives stored programs and the page
// checks, and the links that carry a program when it cannot be stored.
// Usage: node --test playground/   (`just playground-test`)
import { test } from "node:test";
import assert from "node:assert/strict";
import { b64url, digest, name, names, sha256, unb64url } from "./web/play/share.js";

test("a hash whose prefix another program holds is named longer; each name keeps its program", async () => {
  const held = new Map();
  const claim = (hash) => async (id) => {
    if (!held.has(id)) held.set(id, hash);
    return held.get(id);
  };
  const a = "AAAAAAAAAAxa" + "0".repeat(31);
  const b = "AAAAAAAAAAxb" + "0".repeat(31);
  assert.equal(await name(a, claim(a)), "AAAAAAAAAA");
  assert.equal(await name(b, claim(b)), "AAAAAAAAAAx");
  assert.equal(await name(a, claim(a)), "AAAAAAAAAA");
  assert.equal(await name(b, claim(b)), "AAAAAAAAAAx");
  assert.deepEqual([...held], [["AAAAAAAAAA", a], ["AAAAAAAAAAx", b]]);
});

test("fetched bytes open a link only if they hash to its name", async () => {
  const program = new TextEncoder().encode('{"main.weir":"fn main() {}"}');
  const id = digest(program).slice(0, 10);
  assert.equal(names(id, program), true);
  assert.equal(names(id, new TextEncoder().encode('{"main.weir":"fn main() { }"}')), false);
});

test("sha256 is crypto.subtle's SHA-256 at every padding boundary", async () => {
  const seeded = (n) => Uint8Array.from({ length: n }, (_, i) => (i * 2654435761) >>> 24);
  for (const n of [0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 128, 1000, 65536]) {
    const bytes = seeded(n);
    assert.deepEqual(sha256(bytes), new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)), `${n} bytes`);
  }
});

test("a link carrying a program too large to store round-trips", () => {
  const bytes = Uint8Array.from({ length: 200_000 }, (_, i) => (i * 2654435761) >>> 24);
  const link = b64url(bytes);
  assert.match(link, /^[A-Za-z0-9_-]+$/);
  assert.deepEqual(unb64url(link), bytes);
});
