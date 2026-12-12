# A grep in Weir against ripgrep, bgrep and GNU grep

`wgrep.weir` is a small recursive grep written in Weir with std as documented: `wgrep [-c] [-l] [-n] [-i] [-F] [-j N] [--no-ignore] [--hidden] [--stats] PATTERN [PATH…]` and `wgrep --files [-j N] [--no-ignore] [--hidden] [--stats] [PATH…]`. This bench measures it beside three real tools on the same corpora, cases and host:

- [ripgrep](https://github.com/BurntSushi/ripgrep) 16.0.0, the release's static x86-64 binary;
- [bgrep](https://blood-lang.org/bgrep.md) 0.1.6, a ripgrep-compatible searcher written in Blood, its x86-64-v3 release binary;
- GNU grep, the host's.

```
cargo build --release
bench/grep/run.sh > results-new.md        # OUT=… (default target/grep, about 3.5 GB), CPUSET=14-15,30-31, THREADS="2 4", ONLY="literal count", CORPORA="linux"
```

One command fetches what it needs, builds wgrep, checks every output and measures. It needs `curl`, `cc`, `perf` (with `perf_event_paranoid` at 2 or lower), `hyperfine` 2.0 or later (`-S` with no shell argument), `taskset`, `git` and `python3`, and uses `strace` when it is there. ripgrep, bgrep and the Linux tarball are downloaded into `OUT` and checked against pinned sha256 sums; `RG`, `BGREP`, `GREP` and `LINUX` name others. bgrep is another project's binary: the script runs it as downloaded, as the invoking user, on the corpora only. Run it from a plain shell: see "The open penalty" below.

## Corpora

| name | what | size |
|---|---|---|
| `linux` | the Linux 6.12 source tree, from kernel.org's tarball | 86,618 files, 1.48 GB |
| `weir` | this repository at the measured commit (`git archive`: no build output, no ignored file) | about 11,800 files, 58 MB |
| `big` | `linux-c.txt`, every `.c` and `.h` file of the Linux tree in path order, one file past the last-level cache | 1.32 GB |
| `rust-src` | rebar's Rust source haystack (bench/regex/fetch.sh) | 7.4 MB |

## Cases

| case | flags | pattern (`linux`, `big`) | pattern (`weir`) | pattern (`rust-src`) |
|---|---|---|---|---|
| literal | | `fn ` | `fn ` | `fn ` |
| rare | | `PM_SUSPEND_MAX` | `R-FrameAlloc` | `PhantomData` |
| no-match | | `zqjxwv` | `zqjxwv` | `zqjxwv` |
| count | `-c` | `fn ` | `fn ` | `fn ` |
| files-with-matches | `-l` | `fn ` (trees only) | `fn ` | |
| alternation | | `TODO\|FIXME\|XXX` | the same | the same |
| case-insensitive | `-i` | `spinlock_t` | `handler` | `result` |
| regex | | `\w+_probe\(` | `\w+_at\(` | `\w+_at\(` |
| regex-dense | `-c` | `\w+\(` | `\w+\(` | `\w+\(` |
| files | `--files` | (trees only, no pattern) | | |
| ignoring | ignore files read, hidden names skipped | `fn ` (trees only) | `fn ` | |
| ignoring-files | `--files`, ignore files read, hidden names skipped | (trees only, no pattern) | | |

GNU grep takes `-E` for the alternation and the regexes, `-r` for a tree, and has no `--files` and no ignore files. Every case but the two `ignoring` ones searches every file: each tool gets `--no-ignore --hidden`.

## wgrep

It reads each file as blocks of whole lines (`std::fs::LineBlocks`, 128 KiB a read, each read placed in its buffer at the file offset's position in a page) and searches each block whole with `std::regex`, finding a line's bounds only around a match: ripgrep's design, never splitting a block into lines first. A pattern whose match could hold a `\n` (a negated class, `\s`, `(?s)`, …) is searched a line at a time instead. A file with a NUL byte is binary, as it is to ripgrep: the lines before the byte are searched, `-c` and `-l` leave the file out, and a printed match is followed by ripgrep's warning. `weir test bench/grep/wgrep.weir` (and `--native`) runs its tests.

A file named on the command line of 1 MiB or more is mapped instead (`std::fs::Dir::map`, R-Path clause 6, decision 14225), as ripgrep maps the files it is given, and searched in blocks of about 128 KiB cut after a newline, each searched before it is checked for a NUL byte so its bytes come from memory once; a file the device will not map (one open for writing, one the user may not lease, one on a network or FUSE file system) is read as above. A file a walk finds is always read: a mapping's set-up and page tables cost more than the copy of a small file. Where wgrep and ripgrep differ on a mapped file: none in what is printed; ripgrep's map is `unsafe` (a truncation under it aborts the search with `SIGBUS`), wgrep's view keeps the bytes of the map whatever is written to the file.

The walk holds each directory it lists open and opens what is in it by name, a file to search or a subdirectory to list and push on the thread's stack of directories, so `std::fs` opens each with one `openat(O_NOFOLLOW)` (decision 14135); the operating system lists a directory once however often its listing doubles (decision 14195). `-j N` runs N threads of a `std::task::Pool`. While a thread waits for work with no job queued for it, another hands it the latter half of the entries left in the shallowest directory on its stack that has two left or one directory, with that directory still open (an `Arc<Dir>`): the one that takes them opens each by its name too, so no directory is opened again by its path (decision 14196). `--stats` prints how often a thread waited for work and how many jobs were handed over. Each thread has its own compiled pattern, block buffer and output, which it writes whole files at a time.

Ignore files are read as ripgrep 16 reads them with `--no-require-git --no-ignore-global --no-ignore-parent`: each directory's `.gitignore`, `.ignore` and `.rgignore`, and the `.git/info/exclude` of a directory with a `.git`, whether or not the tree is a git repository, none from above the working directory or from git's configuration. A `.rgignore` above an entry decides before a `.ignore`, which decides before a `.gitignore`, which decides before a `.git/info/exclude`; within a kind the nearest directory's file decides, and within a file its last matching line. A line is a gitignore glob as globset reads it: `!` keeps, a leading `/` or a `/` inside anchors it to its file's directory, a trailing `/` matches only directories, `*`, `?` (one byte) and `[…]` never match `/`, `**` alone in a component matches whole components and any other run of stars is one `*`, `{a,b}` is either (nested groups too, an empty alternative left out unless all are), `\` escapes, and a line with an unclosed `{` or a stray `}` is no rule; a hidden name (one that starts with `.`) is left out unless a `!` line keeps it or `--hidden` is given. `--no-ignore` reads none. `parity.sh` holds this to ripgrep on three fixture trees, in `--files`, `--files --hidden`, `--files --no-ignore` and `-c .`, and `run.sh` runs it first (decision 14197).

What it prints for its flags is what ripgrep prints with the same flags and those three, in another order (threads finish files in any order; so do ripgrep's). It has no colour, no context lines and no `--sort`; it does not follow links, as ripgrep does not by default; a file it cannot open is reported on stderr and makes its status 2. `std::fs` reaches only what is beneath the working directory, so a PATH is relative and stays beneath it.

## Fairness, each rule and how it is kept

- **The same work**: every case but `ignoring` runs every tool with `--no-ignore --hidden`, so every tool searches every file of a tree; GNU grep `-r` does too, and skips links as the others do. The `ignoring` cases run ripgrep and bgrep with `--no-require-git --no-ignore-global --no-ignore-parent` and wgrep with its defaults, so all three read the tree's ignore files the same way (the corpora are no git repositories) and nothing outside it.
- **The same output**: for each corpus and case, each tool's output is sorted bytewise and hashed (sha256), and the table gives ripgrep's hash and line count and names any tool that differs. wgrep must match it: a difference makes `run.sh` exit 1. GNU grep is timed but not compared (it reports a binary file's match in its own words).
- **The output is consumed, not discarded**: every timed run pipes the tool's output to `wc -c` on another cpu, so a tool cannot skip formatting for `/dev/null`.
- **Pinned and interleaved**: one-thread runs use one cpu (`PIN`) and count output on a cpu of another core (`PIPE`); a run of `k` threads uses the first `k` cpus of the cpu set (`CPUSET`, whole cores first), every tool given `-j k`. Each case's tools run one after another, the order turned every round, so a change of the host's load falls on all of them; the wall cell is the median of every run and its spread.
- **Warm page cache**: the first round of each case begins with a warm-up run; the corpora fit in memory.
- **Each tool as its users run it**: release binaries, default settings but the flags above; wgrep built `-O` (x86-64 baseline) and `-O --target-cpu native`, both measured.

## What is measured

The primary columns are `perf stat` counts of a one-thread run, which a loaded host moves little: user-space instructions and cycles, kernel cycles and context switches, the median of `PERF_RUNS` (3). Beside them the peak resident set (hyperfine's, over the wall-time runs: the largest of the shell's children, so a floor of about 4 MiB) and wall time, the median of `ROUNDS` × `RUNS` (5 × 3) hyperfine runs with their spread, (max − min) / median. The many-thread table has a row for each count of `THREADS` (2, 4 and 8 below the cpu count, and `JOBS`): wall times, wgrep-native's `openat2` calls in one run, its threads' waits for work and jobs handed over (`--stats`, one run), and `ratio`, wgrep-native's median over the faster of ripgrep's and bgrep's. The output hashes are taken at `JOBS` threads.

Counts are read by `bench/perf_counted.sh`, which sums each event's counted lines: a hybrid CPU prints one per core type's PMU, the one the pinned program did not run on `<not counted>` (scripts/perf_counted_test.sh).

## The open penalty

`std::fs` keeps a program beneath its directory: it opens a path of more than one name with `openat2(…, RESOLVE_BENEATH)`, and a single name beneath a directory it holds with `openat(…, O_NOFOLLOW)`, retrying a link with `openat2`; the other three tools open with `openat`. On a plain kernel the two calls cost about the same. A sandbox can make them differ: a seccomp filter that hands `openat2` to a supervisor in user space (an agent harness does) makes each call a round trip through another process, a voluntary context switch each. So `run.sh` first measures both calls on every file and directory of the Linux tree (`opens.c`, at one thread and at `CPUSET`'s count) and prints the difference per open; each one-thread wgrep row then states the `openat2` calls one run made (`strace -f -c`: on a tree, a `.git/info/exclude`; on one file, its metadata), their open penalty, that difference times the calls, and its wall time less it, and each many-thread row its `openat2` calls, none on these corpora since directories are handed between threads open. The kernel cycles and context switches of a wgrep row include the penalty; its user instructions and cycles do not. A run outside any sandbox shows a penalty near zero.

`results.md` holds the runs, what each tool is bound by, and where wgrep loses.
