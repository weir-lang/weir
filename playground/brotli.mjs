// Writes `<file>.br` beside a file, brotli at quality 11, for api.js to serve in its place.
// Cloudflare compresses assets on the fly at a low level: before stripping, the engine went out
// as 2.9 MB of zstd; stripped, `gzip -9` makes it 2.6 MB and this 1.9 MB.
// Usage: node playground/brotli.mjs <file>   (`just playground-site`)
import { readFileSync, renameSync, writeFileSync } from "node:fs";
import { brotliCompressSync, constants as c } from "node:zlib";

const [file] = process.argv.slice(2);
const bytes = readFileSync(file);
// The default 4 MiB window: the largest, 16 MiB, saves 9 KB of the engine's 1.9 MB and doubles the time.
const br = brotliCompressSync(bytes, {
  params: { [c.BROTLI_PARAM_QUALITY]: c.BROTLI_MAX_QUALITY, [c.BROTLI_PARAM_SIZE_HINT]: bytes.length },
});
// Renamed into place, so an interrupted run never leaves a truncated copy to be served.
writeFileSync(`${file}.br.tmp`, br);
renameSync(`${file}.br.tmp`, `${file}.br`);
console.log(`${file}.br: ${bytes.length} -> ${br.length} bytes`);
