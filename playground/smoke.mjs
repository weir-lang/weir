// The wasm engine prints what the CLI prints: every `examples/*.weir`, `examples/bugs`,
// `playground/landing` (the landing page's samples), `tests/surface` and `tests/std` file,
// against `target/release/weir`. Every file: `run` (`--unchecked` too for a rejected one);
// accepted ones also `explore`, `interface` and the replay of every path `explore` found.
// The CLI runs with `WEIR_DEVICE=sim`, the simulated world the wasm engine has (an empty file
// tree, no arguments, no environment; decision 4186), so the comparison is like for like.
// Files go one at a time to a worker thread per core, each with its own engine instance; each
// CLI call runs beside its wasm call. A trap is a failure naming the command, the file and the
// panic's message (`TRAP explore examples/hello.weir: unreachable: panicked at …`), and the
// worker goes on with a fresh instance.
// Usage: node playground/smoke.mjs [--self] [file.weir…]   (after `just playground` and `cargo build
// --release`). `--self` judges the toolchain written in Weir (web/play/weir.js, after `just
// playground-self`) in the engine's place, and counts apart what it says it does not have yet.
// `WEIR` names the CLI to compare with, `WEIR_SMOKE_JOBS` the number of workers.
import { closeSync, mkdtempSync, openSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { spawn } from "node:child_process";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import * as rust from "./web/play/engine.js";
import * as weir from "./web/play/weir.js";

const root = new URL("..", import.meta.url).pathname;
const given = isMainThread ? process.argv.slice(2) : workerData.given;
const self = given.includes("--self");
const ABSENT = /not in this toolchain yet/;

if (isMainThread) {
  // tests/std first: its explorations are the longest, so none of them starts last.
  const named = given.filter((a) => a !== "--self");
  const files = named.length ? named : [
    ...readdirSync(join(root, "tests/std")).filter((f) => f.endsWith(".weir")).map((f) => `tests/std/${f}`),
    ...["examples", "examples/bugs", "playground/landing"].flatMap((d) =>
      readdirSync(join(root, d)).filter((f) => f.endsWith(".weir")).map((f) => `${d}/${f}`)),
    ...["accept", "reject"].flatMap((d) =>
      readdirSync(join(root, "tests/surface", d)).filter((f) => f.endsWith(".weir")).map((f) => `tests/surface/${d}/${f}`)),
  ];
  const failures = new Array(files.length);
  let compared = 0;
  let absent = 0;
  let next = 0;
  const scratch = mkdtempSync(join(tmpdir(), "weir-smoke-"));
  await Promise.all(Array.from({ length: Math.min(+(process.env.WEIR_SMOKE_JOBS ?? availableParallelism()), files.length) }, (_, k) =>
    new Promise((resolve, reject) => {
      const w = new Worker(new URL(import.meta.url), { workerData: { given, printed: join(scratch, `${k}`) } });
      const give = () => (next < files.length ? w.postMessage({ i: next, path: files[next++] }) : w.terminate().then(resolve));
      w.on("message", (r) => {
        compared += r.compared;
        absent += r.absent;
        failures[r.i] = r.failures;
        give();
      });
      w.on("error", reject);
      w.once("online", give);
    })));
  rmSync(scratch, { recursive: true });
  // In file order, whichever worker finished first.
  const fails = failures.flat();
  for (const f of fails) console.log(f);
  console.log(`${files.length} files, ${compared} comparisons, ${fails.length} mismatches${self ? `, ${absent} not in the toolchain yet` : ""}`);
  process.exit(fails.length ? 1 : 0);
} else {
  const play = join(root, "playground/web/play");
  const module = await WebAssembly.compile(readFileSync(join(play, self ? "weir_self.wasm" : "weir_playground.wasm")));
  const load = self ? () => weir.load({ module, std: readFileSync(join(play, "std.pack")) }) : () => rust.load(module);
  let evaluate = await load();
  const cli = (args, path) => new Promise((resolve) => {
    // stdout and stderr into one file, in the order the CLI wrote them, as a terminal shows
    // them and the engine's one text holds them; stdin empty, as the engine's simulated world's.
    const fd = openSync(workerData.printed, "w");
    const env = { ...process.env, WEIR_DEVICE: "sim" };
    spawn(process.env.WEIR ?? join(root, "target/release/weir"), [...args, path], { cwd: root, env, stdio: ["ignore", fd, fd] })
      .on("close", (exit) => resolve({ exit, text: readFileSync(workerData.printed, "utf8") }));
    closeSync(fd);
  });
  parentPort.on("message", async ({ i, path }) => {
    const failures = [];
    let compared = 0;
    let absent = 0;
    // A trap is a failure naming the file, the command and the panic (engine.js), and leaves the
    // instance unusable: the next request gets a fresh one, as the page's worker does.
    const ask = async (label, req) => {
      try {
        return evaluate(req);
      } catch (e) {
        failures.push(`TRAP ${label} ${path}: ${e.message}`);
        evaluate = await load();
        return null;
      }
    };
    const compare = async (label, args, req, src) => {
      const pending = cli(args, path);
      const got = await ask(label, { ...req, files: { "main.weir": src } });
      const want = await pending;
      if (self && got && ABSENT.test(got.text)) {
        absent++;
        return got;
      }
      const norm = (s) => s.split(path).join("main.weir").trimEnd();
      compared++;
      if (got && (want.exit !== got.exit || norm(want.text) !== got.text.trimEnd())) {
        failures.push(`FAIL ${label} ${path}: exit ${want.exit} vs ${got.exit}\n--- cli\n${norm(want.text)}\n--- wasm\n${got.text}`);
      }
      return got;
    };
    const check = async () => {
      const src = readFileSync(join(root, path), "utf8");
      // Modules beside the file: tests/examples.rs runs the tutorial's. The engine embeds std.
      if (/^use (?!std::)/m.test(src)) return;
      // The playground runs on `Limits::DEFAULT`'s fuel, not `weir run`'s `Limits::RUN_FUEL`
      // (decision 9050): the CLI is given the same, as `explore` below.
      const fuel = ["--max-fuel", "1000000"];
      const run = await compare("run", ["run", ...fuel], { cmd: "run" }, src);
      if (run?.exit === 1) {
        // The page's Explain is `weir check --explain`: for a program that does not parse or
        // elaborate, its diagnostics in the CLI's layout.
        await compare("explain", ["check", "--explain", "1"], { cmd: "explain", line: 1 }, src);
        await compare("run --unchecked", ["run", "--unchecked", ...fuel], { cmd: "run", unchecked: true }, src);
        return;
      }
      if (run?.exit !== 0) return;
      await compare("interface", ["interface"], { cmd: "interface" }, src);
      // The playground explores on `ExploreBudget::SMALL` (decision 4312): the CLI is given the same.
      const ex = await compare("explore", ["explore", "--max-paths", "4096", "--total-fuel", "64000000"], { cmd: "explore" }, src);
      for (const p of ex?.paths ?? []) {
        // A replay ends with the run's result line, then its `trace:` line; the result holds the label.
        const t = await ask(`trace [${p.coins}|${p.pauses}]`, { cmd: "trace", coins: p.coins, pauses: p.pauses, weak: p.weak, files: { "main.weir": src } });
        if (!t) continue;
        const result = t.text.trimEnd().split("\n").at(-2) ?? "";
        compared++;
        if (!result.includes(p.label)) failures.push(`FAIL trace ${path} [${p.coins}|${p.pauses}]: expected ${p.label}, got ${result}`);
      }
    };
    await check();
    parentPort.postMessage({ i, compared, absent, failures });
  });
}
