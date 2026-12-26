// The page's engine answers what `weir` prints: every `examples/*.weir`, `examples/bugs`,
// `playground/landing` (the landing page's samples), `tests/surface` and `tests/std` file, against
// the `weir` that `WEIR` names, else target/selfhost/weir, the same toolchain made for this machine.
// Every file: `run`, and what `weir check --format json` lists. A rejected one: `run --unchecked` and
// `check --explain` of the first line an error is on. An accepted one: `fmt`, `interface`,
// `elaborate`, `explore`, and the replay of every path `explore` found, which ends as `explore` said.
// Each is asked by the arguments the engine takes (weir.js `asked`), so the comparison is like for
// like; `weir` runs with `WEIR_DEVICE=sim`, the world that the page has (decision 4186).
// Files go one at a time to a worker thread per core; `weir` runs beside the engine. A trap is a
// failure naming the command and the file, as is a file with no answer in `WEIR_SMOKE_LIMIT` seconds.
// Usage: node playground/smoke.mjs [file.weir…]   (`just playground-smoke`)
// `WEIR_SMOKE_JOBS` is the number of workers; `WEIR_SMOKE_STEP=<n>` takes every `n`th file, from
// `WEIR_SMOKE_FROM` on.
import { closeSync, mkdtempSync, openSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { spawn } from "node:child_process";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { asked, load } from "./web/play/weir.js";

const root = new URL("..", import.meta.url).pathname;
const LIMIT = 1000 * +(process.env.WEIR_SMOKE_LIMIT ?? 300);

if (isMainThread) {
  const named = process.argv.slice(2);
  const step = +(process.env.WEIR_SMOKE_STEP ?? 1);
  const from = +(process.env.WEIR_SMOKE_FROM ?? 0);
  // tests/std first: its explorations are the longest, so none of them starts last.
  const files = named.length ? named : ["tests/std", "examples", "examples/bugs", "playground/landing", "tests/surface/accept", "tests/surface/reject"]
    .flatMap((d) => readdirSync(join(root, d)).filter((f) => f.endsWith(".weir")).map((f) => `${d}/${f}`))
    .filter((_, i) => i % step === from);
  const failures = new Array(files.length);
  let compared = 0;
  let next = 0;
  const scratch = mkdtempSync(join(tmpdir(), "weir-smoke-"));
  const jobs = Math.min(+(process.env.WEIR_SMOKE_JOBS ?? availableParallelism()), files.length);
  await Promise.all(Array.from({ length: jobs }, async (_, k) => {
    let w = null;
    while (next < files.length) {
      const i = next++;
      w ??= new Worker(new URL(import.meta.url), { workerData: { printed: join(scratch, `${k}`) } });
      const r = await new Promise((resolve, reject) => {
        const late = setTimeout(() => {
          w.terminate();
          w = null;
          resolve({ compared: 0, failures: [`LATE ${files[i]}: no answer in ${LIMIT / 1000} s`] });
        }, LIMIT);
        w.removeAllListeners("message").removeAllListeners("error");
        w.on("error", reject).on("message", (r) => {
          clearTimeout(late);
          resolve(r);
        });
        w.postMessage(files[i]);
      });
      compared += r.compared;
      failures[i] = r.failures;
    }
    await w?.terminate();
  }));
  rmSync(scratch, { recursive: true });
  // In file order, whichever worker finished first.
  const fails = failures.flat();
  for (const f of fails) console.log(f);
  console.log(`${files.length} files, ${compared} comparisons, ${fails.length} mismatches`);
  process.exit(fails.length ? 1 : 0);
} else {
  const evaluate = await load(await WebAssembly.compile(readFileSync(join(root, "playground/web/play/weir.wasm"))));
  const weir = (args) => new Promise((resolve, reject) => {
    // stdout and stderr into one file, in the order they were written, as a terminal shows them and
    // the engine's one text holds them; stdin empty, as the page's.
    const fd = openSync(workerData.printed, "w");
    const env = { ...process.env, WEIR_ROOT: root, WEIR_DEVICE: "sim" };
    spawn(process.env.WEIR ?? join(root, "target/selfhost/weir"), args, { cwd: root, env, stdio: ["ignore", fd, fd] })
      .on("error", reject)
      .on("close", (exit) => resolve({ exit, text: readFileSync(workerData.printed, "utf8") }));
    closeSync(fd);
  });
  parentPort.on("message", async (path) => {
    const src = readFileSync(join(root, path), "utf8");
    const failures = [];
    let compared = 0;
    const norm = (s) => s.split(path).join("main.weir").trimEnd();
    const differ = (label, want, got) => {
      compared++;
      if (want.exit !== got.exit || want.text !== got.text) {
        failures.push(`FAIL ${label} ${path}: exit ${want.exit} vs ${got.exit}\n--- weir\n${want.text}\n--- page\n${got.text}`);
      }
    };
    const ask = async (label, req) => {
      try {
        return evaluate({ ...req, files: { "main.weir": src } });
      } catch (e) {
        failures.push(`TRAP ${label} ${path}: ${e.message}`);
        return null;
      }
    };
    const compare = async (label, req, head = "") => {
      const pending = weir(asked(req).map((a) => (a === "main.weir" ? path : a)));
      const got = await ask(label, req);
      const want = await pending;
      if (got) differ(label, { exit: want.exit, text: norm(head + want.text) }, { exit: got.exit, text: norm(got.text) });
      return got;
    };
    // The modules beside a file are none of the page's here; std is.
    if (!/^use (?!std::)/m.test(src)) {
      const run = await compare("run", { cmd: "run" });
      const json = JSON.parse((await weir(["check", "--format", "json", path])).text).diagnostics;
      const errors = json.filter((d) => d.severity === "error");
      if (run) differ("diagnostics", { exit: 0, text: norm(JSON.stringify(json)) }, { exit: 0, text: JSON.stringify(run.diagnostics) });
      if (errors.length) {
        await compare("explain", { cmd: "explain", line: errors[0].primary.line });
        await compare("run --unchecked", { cmd: "run", unchecked: true });
      } else {
        for (const cmd of ["fmt", "interface", "elaborate"]) await compare(cmd, { cmd });
        const ex = await compare("explore", { cmd: "explore" });
        for (const p of ex?.paths ?? []) {
          // A replay ends with the run's result line, then its `trace:` line; the result holds the label.
          const t = await ask(`trace ${p.label}`, { cmd: "trace", ...p });
          if (!t) continue;
          const result = t.text.trimEnd().split("\n").findLast((l) => /^(outcome|violation|ill-formed)/.test(l)) ?? "";
          compared++;
          if (!result.includes(p.label)) failures.push(`FAIL trace ${path}: expected ${p.label}, got ${result}`);
        }
      }
    }
    parentPort.postMessage({ compared, failures });
  });
}
