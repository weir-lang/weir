# std::regex against the regex crate, on rebar's workloads

`std::regex` follows the `regex` crate (`regex::bytes::Regex`, 1.13) in syntax, semantics and engine design (std/regex.weir's module comment). This bench sets the two side by side on workloads neither side's authors chose: fourteen benchmarks taken from [rebar](https://github.com/BurntSushi/rebar), the regex crate author's regex barometer, mostly from its curated set, run as rebar's own models define them, with the crate a Rust user would reach for at its default features.

    cargo build --release
    bench/regex/run.sh            # WEIR=… WEIR_COMMIT=… for another weir binary, OUT=…, LOAD_MAX=4
    ONLY="letters-ru url" CPUS=native bench/regex/run.sh

One command fetches the inputs, builds both sides in both configurations, checks every count and measures. It needs `curl`, `cargo`, `clang`, `perf` (with `perf_event_paranoid` at 2 or lower), `hyperfine`, `taskset` and `python3`; the first run downloads the crates `rust/Cargo.lock` pins.

## What was taken from rebar, and under which terms

rebar is released into the public domain under the [Unlicense](https://github.com/BurntSushi/rebar/blob/master/UNLICENSE). From it, at commit `463d00f3` (2026-06-27), this bench takes:

- the benchmark definitions it names, row by row, in `benchmarks.tsv`: each pattern, its flags, its haystack (with rebar's line range), its model and its expected count. The short patterns are written into that file; the long ones (`wild/date.txt`, `wild/url.txt`, `wild/ucd-parse.txt`) are fetched.
- its haystacks, which are not committed here: `fetch.sh` downloads them from the pinned commit into `data/` (gitignored) and checks each one's sha256, as bench/serde does json-benchmark's. They are data rebar's author assembled from other sources and their terms are those sources': OpenSubtitles extracts (`opensubtitles/*`, from the [OPUS](https://opus.nlpl.eu/OpenSubtitles-v2018.php) corpus), the Rust compiler's source (`rust-src-tools-3b0d4813.txt`, MIT or Apache-2.0), the Unicode Character Database (`wild/UnicodeData-15.0.0.txt`, the Unicode licence) and Project Gutenberg's *Adventures of Sherlock Holmes* (`sherlock.txt`, public domain in the US). Fetching them for a local run is what rebar itself does; redistributing them is not this repository's to decide, so it does not.
- its measurement models (rebar's MODELS.md): `count` (the matches), `count-spans` (the sum of their lengths), `grep` (the lines with a match), `grep-captures` (the capture groups that took part, over every match of every line) and `compile` (building the regex, then counting its matches in a few dozen bytes).

## The benchmarks

| name | rebar benchmark | model | pattern | haystack |
|---|---|---|---|---|
| literal-en | curated/01-literal sherlock-en | count | `Sherlock Holmes`, ASCII | English subtitles, 899 KB |
| literal-casei-ru | curated/01-literal sherlock-casei-ru | count | `Шерлок Холмс`, case-insensitive | Russian subtitles, 1.57 MB |
| alternate-en | curated/02-literal-alternate sherlock-en | count | five names, ASCII | English subtitles |
| alternate-casei-ru | curated/02-literal-alternate sherlock-casei-ru | count | five names, case-insensitive | Russian subtitles |
| date-ascii | curated/03-date ascii | count-spans | datefinder's 6 KB date tokenizer, case-insensitive, ASCII | Rust source, lines 190000–200000 |
| date-compile-unicode | curated/03-date compile-unicode | compile | the same, Unicode | `۲۰۱۰-۰۳-۱۴` |
| url | wild/url search | count-spans | a 10 KB URL pattern, case-insensitive, ASCII | Rust source, 7.4 MB |
| ucd-parse-line | curated/07-unicode-character-data parse-line | grep-captures | `^([A-Z0-9]+);([^;]+);…$`, 15 groups | UnicodeData.txt, 1.9 MB |
| ucd-compile | curated/07-unicode-character-data compile | compile | the same | one line of it |
| words-all-russian | curated/08-words all-russian | count-spans | `\b\w+\b`, Unicode | Russian subtitles, 2,500 lines |
| words-long-english | curated/08-words long-english | count-spans | `\b[0-9A-Za-z_]{12,}\b`, ASCII | English subtitles, 2,500 lines |
| letters-ru | curated/10-bounded-repeat letters-ru | count | `\p{L}{8,13}`, Unicode | Russian subtitles, 5,000 lines |
| context | curated/10-bounded-repeat context | count | `[A-Za-z]{10}\s+[\s\S]{0,100}Result[\s\S]{0,100}\s+[A-Za-z]{10}` | Rust source |
| no-match | imported/sherlock no-match-uncommon | count-spans | `zqj` | sherlock.txt, 595 KB |

They cover the classes rebar curates: a literal, a literal alternation, both case-insensitive over Cyrillic, date and URL patterns, Unicode classes and Unicode word boundaries, bounded repeats, a capture-group extraction, a scan that finds nothing, and two compile times. Before choosing, every single-pattern benchmark of rebar's curated set (and `wild/url`) was compiled by both sides: `std::regex` compiles every one. Four curated benchmarks take many patterns at once (`05-lexer-veryl/multi`, `12-dictionary/multi` and `compile-multi`, `13-noseyparker/multi` and `compile-multi`), which the crate does through `regex-automata`'s `meta::Regex::new_many` and `std::regex` has no counterpart of (no `RegexSet`): they are left out as unsupported, not replaced.

rebar runs an engine with Unicode off unless a benchmark says otherwise, and its flags as builder options; here they are written into the pattern (`(?-u)`, `(?i)`), the same bytes for both sides, which both read from one file.

## The programs

`regex.weir` and its Rust twin `rust/src/main.rs` take the same arguments, `<model> <n> <pattern file> <haystack file>`: they read both files, compile the regex once (Weir's with one `Cache`, `re.cache()`, that every round's searches take), run `n` rounds of the model over the haystack and print `count <c>`, failing if two rounds counted differently. `run.sh` first runs each side for two rounds and compares both counts with rebar's; a benchmark that disagrees is reported and not measured, and the script exits 1.

- Weir: `Matches::count` for `count` (as the crate's `find_iter(..).count()`, it finds where each match ends and never searches back for its start), `Matches::next` for `count-spans`, `std::bytes::lines` and `is_match` for `grep`, `Matches::next_captures` into one `CaptureLocations` for `grep-captures`, `Regex::new` and `Regex::cache` per round for `compile`. Built with `weir build -O` (the x86-64 baseline) and `weir build -O --target-cpu native`.
- Rust: `regex::bytes::Regex` 1.13.2 with the crate's default features (`perf` and `unicode` among them), pinned in the committed `rust/Cargo.lock`; `find_iter(..).count()`, `find_iter(..).map(|m| m.len()).sum()`, `is_match` per line, and for `grep-captures` `captures_read_at` into one `CaptureLocations`, as rebar's runner does with `meta::Regex::search_captures`. Built with cargo's own `--release` profile (opt-level 3, no LTO, panic unwinding), what a user gets: `run.sh` restates the profile keys a config file could change, and builds once with an empty `RUSTFLAGS` and once with `-C target-cpu=native`. bench/serde and bench/kernels build their twins at `-O2` with one codegen unit to match `weir build -O`; here the twin is the library as shipped.

## Fairness, each rule and how it is kept

- **Same bytes**: `run.sh` writes each benchmark's pattern and haystack once, into `OUT/prep/`, and both programs read those files.
- **Same counts**: every benchmark's count is checked on both sides against rebar's before anything is measured.
- **Same number of iterations**: both sides run the `n` of `benchmarks.tsv`, and are measured at `n` and at 1.
- **Input read before the timed region**: the measured quantity is a run of `n` rounds less a run of one, over `n − 1`, so reading the files, compiling the regex once, process start and exit cancel.
- **No allocation in the timed loop unless both sides allocate**: neither side allocates in a search round (the Rust twin uses `find_iter`, `is_match` and `captures_read_at`, none of which allocate after the regex's cache is warm, and Weir's searches never allocate); both allocate in a `compile` round, where building the regex is the work.
- **Regex compiled once outside the loop** except in the `compile` model.
- **Counts printed and compared**: each program prints `count <c>`, and the script compares the two and rebar's.
- **The Rust twin as a Rust user writes it**: the crate's default features and build, its iterators; `captures_read_at` rather than `captures_iter` so that neither side allocates per match, which favours the crate.
- **The Weir program as the tutorial writes it**: one driver for every benchmark, std's API as documented, no per-benchmark code.

## What is measured

The primary column is user-space instructions per haystack byte (thousands per compile for `compile`): `perf stat -e instructions:u` of a run of `n` rounds less a run of one, over `n − 1`, each program pinned with `taskset` to one cpu (`PIN`, default the lowest the script may use), the median of `RUNS` (3) such pairs with their spread. Instruction counts hold on a loaded host. Wall time is a second column, hyperfine medians of 10 runs after 2 warm-ups at `n` and at 1, taken only when the one-minute load average is below `LOAD_MAX` (4); otherwise each cell says `not measured (load N)`. The script prints the host, the load, the weir binary and its commit, every tool's version and the crates' versions with the tables.

The crate's lazy DFA runs as its `meta` strategy configures regex-automata 0.4.19's hybrid cache: `cache_capacity` 2 MiB, `minimum_cache_clear_count` Some(3), `minimum_bytes_per_state` Some(10), with `try_clear_cache` counting the bytes searched since the last clear across searches plus the current search's progress; `std::regex`'s DFA keeps the same budget and policy, so a row where both give way to a Pike VM compares like with like. A literal kernel's cost is measured on a haystack that stays in cache (rebar's are 76 KB to 7.4 MB, most under 2 MB): past the last-level cache a count is memory-bound (about 0.22 cycles a byte on a Ryzen 9 5950X over 50 MB), and every kernel measures the same there.

`results.md` holds the runs and what explains each loss.
