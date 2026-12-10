# std::regex against the regex crate: results

What the bench is and how it measures: README.md. Instructions are user space, per haystack byte (thousands per compile for `compile`): a run of `n` rounds less a run of one, over `n − 1`, each program pinned to one cpu.

## 2026-12-01, master 3e6c8fcf0, instructions and wall time

`bench/regex/run.sh` (as fixed in 542ad604c) with `WEIR` a release build of 3e6c8fcf0, the programs on cpu 0. Its output follows as it printed it.

- Host: AMD Ryzen 9 5950X (16 cores, 32 threads), Linux 7.3.6-3-cachyos; one-minute load 1.13 at the start.
- weir: a release build of 3e6c8fcf0 (`weir 0.1.0`), clang 23.1.5. Rust: rustc 1.101.0-nightly (3e92e1a2d 2026-11-01), cargo's `--release` profile; regex 1.13.2, regex-automata 0.4.19, regex-syntax 0.8.12, aho-corasick 1.1.5, memchr 2.8.3 (`rust/Cargo.lock`, default features). perf 7.3.6-1, hyperfine 2.0.0.
- Workloads: rebar 463d00f31887e84c38467805b9e3122c314b9521. Every benchmark printed rebar's count on both sides, in both configurations.
- Instructions: `perf stat -e instructions:u` of n rounds less one round, over n − 1, per haystack byte (thousands per compile for `compile`); median of 3 runs, spread = (max − min) / median: 0.0% for every cell but the twin's `ucd-compile` (0.1% at the baseline, 0.2% at the host CPU).
- Wall time: hyperfine medians of 10 runs after 2 warm-ups, n rounds less one, as MB/s of haystack (compiles per second for `compile`), printed as whole numbers, so the slowest rows carry their rounding (`letters-ru`'s 2 MB/s lies between 1.5 and 2.5).
- The run of 2026-11-30 on the base 0604ababd (load 17.37, instructions only) gave every instruction ratio below the same to the hundredth but `letters-ru` at the host CPU (676.56 there); std/regex.weir did not change between the two commits.

### CPU=baseline

| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| literal-en | count | 899232 | 500 | 1.007 | 0.596 | 1.69 | 0.0% | 0.0% | 22467 | 38756 | 513 both |
| literal-casei-ru | count | 1570556 | 100 | 5.907 | 1.685 | 3.51 | 0.0% | 0.0% | 3128 | 8169 | 746 both |
| alternate-en | count | 899232 | 200 | 6.635 | 1.323 | 5.02 | 0.0% | 0.0% | 3626 | 13283 | 714 both |
| alternate-casei-ru | count | 1570556 | 20 | 276.714 | 5.729 | 48.30 | 0.0% | 0.0% | 83 | 1518 | 971 both |
| date-ascii | count-spans | 268796 | 10 | 353.061 | 115.196 | 3.06 | 0.0% | 0.0% | 48 | 119 | 111817 both |
| date-compile-unicode | compile | 18 | 10 | 138525.278 k | 77439.537 k | 1.79 | 0.0% | 0.0% | 123 | 154 | 5 both |
| url | count-spans | 7384531 | 2 | 2443.339 | 197.578 | 12.37 | 0.0% | 0.0% | 8 | 74 | 234965 both |
| ucd-parse-line | grep-captures | 1913704 | 3 | 2070.183 | 54.412 | 38.05 | 0.0% | 0.0% | 9 | 320 | 558784 both |
| ucd-compile | compile | 80 | 400 | 177.145 k | 503.236 k | 0.35 | 0.0% | 0.1% | 90526 | 25212 | 1 both |
| words-all-russian | count-spans | 123942 | 5 | 1842.640 | 933.381 | 1.97 | 0.0% | 0.0% | 12 | 17 | 107391 both |
| words-long-english | count-spans | 76401 | 300 | 25.827 | 8.292 | 3.11 | 0.0% | 0.0% | 413 | 761 | 839 both |
| letters-ru | count | 248919 | 10 | 8957.831 | 12.862 | 696.46 | 0.0% | 0.0% | 2 | 599 | 3475 both |
| context | count | 7384531 | 3 | 1292.079 | 164.453 | 7.86 | 0.0% | 0.0% | 15 | 79 | 53 both |
| no-match | count-spans | 594933 | 1000 | 0.875 | 0.313 | 2.80 | 0.0% | 0.0% | 29171 | 71361 | 0 both |

### CPU=native

| benchmark | model | bytes | n | weir instr | rust instr | weir/rust | weir spread | rust spread | weir MB/s | rust MB/s | count |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| literal-en | count | 899232 | 500 | 0.780 | 0.491 | 1.59 | 0.0% | 0.0% | 27128 | 40044 | 513 both |
| literal-casei-ru | count | 1570556 | 100 | 2.904 | 1.678 | 1.73 | 0.0% | 0.0% | 5885 | 8134 | 746 both |
| alternate-en | count | 899232 | 200 | 2.216 | 1.321 | 1.68 | 0.0% | 0.0% | 9672 | 13148 | 714 both |
| alternate-casei-ru | count | 1570556 | 20 | 273.596 | 5.649 | 48.43 | 0.0% | 0.0% | 86 | 1526 | 971 both |
| date-ascii | count-spans | 268796 | 10 | 357.526 | 113.819 | 3.14 | 0.0% | 0.0% | 48 | 119 | 111817 both |
| date-compile-unicode | compile | 18 | 10 | 136610.288 k | 76991.683 k | 1.77 | 0.0% | 0.0% | 123 | 153 | 5 both |
| url | count-spans | 7384531 | 2 | 2461.793 | 196.532 | 12.53 | 0.0% | 0.0% | 8 | 74 | 234965 both |
| ucd-parse-line | grep-captures | 1913704 | 3 | 1949.501 | 59.490 | 32.77 | 0.0% | 0.0% | 8 | 291 | 558784 both |
| ucd-compile | compile | 80 | 400 | 177.972 k | 487.441 k | 0.37 | 0.0% | 0.2% | 90920 | 24797 | 1 both |
| words-all-russian | count-spans | 123942 | 5 | 1842.794 | 926.542 | 1.99 | 0.0% | 0.0% | 12 | 17 | 107391 both |
| words-long-english | count-spans | 76401 | 300 | 26.828 | 8.285 | 3.24 | 0.0% | 0.0% | 414 | 758 | 839 both |
| letters-ru | count | 248919 | 10 | 8654.579 | 12.793 | 676.51 | 0.0% | 0.0% | 2 | 594 | 3475 both |
| context | count | 7384531 | 3 | 1309.169 | 163.603 | 8.00 | 0.0% | 0.0% | 15 | 81 | 53 both |
| no-match | count-spans | 594933 | 1000 | 0.657 | 0.313 | 2.10 | 0.0% | 0.0% | 35982 | 70808 | 0 both |

Instructions are per haystack byte, and thousands per compile (`k`) for `compile`, whose wall-time cells are compiles per second.

| program | weir bytes | rust bytes |
|---|---:|---:|
| baseline | 504328 | 2745480 |
| native | 508424 | 2758184 |

Weir executes fewer instructions than the crate on one benchmark of fourteen: compiling the UnicodeData line parser (0.35× at the baseline, 0.37× at the host CPU). On every other one it executes more. At the host CPU: 1.6× to 2.1× on the literal and no-match rows, 1.8× to 3.2× on the word, date and compile rows, 8× to 48× on four (`context`, `url`, `ucd-parse-line`, `alternate-casei-ru`), and 677× on `\p{L}{8,13}`. The default build costs the literal rows most: without `--target-cpu`, `std::regex`'s literal search runs on SSE2 and `literal-casei-ru` goes from 1.73× to 3.51×, `alternate-en` from 1.68× to 5.02×. The crate's rows move less between the two builds (within 3% on eleven of fourteen; `literal-en` −18%, `ucd-parse-line` +9%, `ucd-compile` −3.1%), since memchr and aho-corasick's Teddy pick AVX2 when they first run [INFERENCE: from those crates' run-time detection, not traced here]. That is the roadmap's known issue on vector code at the default build: std's callers do not pick by CPU. The profiles below were taken on the base 0604ababd, whose instruction counts these match.

In wall time (the crate's MB/s over Weir's: how many times as long Weir takes), at the host CPU: Weir compiles the UnicodeData line parser 3.7 times as fast (90,920 against 24,797 compiles a second); it takes 1.4× to 2.0× on the literal and no-match rows, 1.2× to 2.5× on the word, date and compile rows, 5.4× to 36× on the same four (`context` 5.4×, `url` 9.3×, `alternate-casei-ru` 18×, `ucd-parse-line` 36×), and 297× on `\p{L}{8,13}` (594 against 2 MB/s). At the default build the literal rows take 1.7× (`literal-en`), 2.6× (`literal-casei-ru`) and 3.7× (`alternate-en`).

Where the two ratios disagree by more than 1.3×, Weir's loss in time is the smaller one, at the host CPU: `letters-ru` 677× in instructions against 297× in time, `alternate-casei-ru` 48× against 18×, `url` 12.5× against 9.3×, `context` 8.0× against 5.4×, `words-long-english` 3.2× against 1.8×, `words-all-russian` 2.0× against 1.4×, `date-compile-unicode` 1.8× against 1.2×, and `ucd-compile` 0.37× against 0.27×; at the baseline also `literal-casei-ru` 3.5× against 2.6× and `alternate-en` 5.0× against 3.7×. On the other rows (`literal-en`, the host CPU's `literal-casei-ru` and `alternate-en`, `date-ascii`, `ucd-parse-line`, `no-match`) they agree within 1.3×. So the instruction ratios, the only evidence before this run, overstate Weir's loss in time on most of the rows where it is large.

### The largest loss: `letters-ru`, `\p{L}{8,13}` over Russian text

    weir build -O -g -o prof/weir bench/regex/regex.weir     # base 0604ababd
    perf record -e instructions:u ./prof/weir count 3 prep/letters-ru.pat prep/letters-ru.hay
    perf report --no-children --stdio

92.2% of the instructions are in `Dfa::compute` and 6.2% in `Dfa::intern`, both building lazy-DFA transitions; the search loops (`find_fwd` 0.7%, `find_rev` 0.6%) are the rest. A copy of std/regex.weir built as a local module with counters added (a probe under the round's scratch, not committed) counted, in one round over the 248,919 bytes, 763 transitions computed by the forward DFA and 50,073 by the reverse one, whose cache was cleared 327 times. The reverse NFA has 16,630 states (the forward 4,033; regex-automata's reverse NFA for the same pattern, built as `meta` builds it, has 16,052), its byte classes make a 107-column row, and std's fixed 64 KiB of transitions per DFA hold 153 states of it: a reverse search, run back from each match's end over at most 13 letters of two bytes, needs more states than that, so the cache fills, is cleared, and the next transitions are computed again, about 40,000 instructions each (the closure over kernels of a large NFA). regex-automata's hybrid reverse DFA, measured the same way, used 754 KB of its 2 MiB cache and never cleared it. Raising std's budget to 2 MiB in the probe (`DFA_TRANS_BYTES`, and the 1,024-state cap to 65,536) cut the row only 36%, to 5,727 instructions a byte: the cache was then still cleared 99 times a round, now when the kernel store (`kcap`, four entries a state plus one per NFA state) filled. So the loss is the DFA cache's sizing, both its transition budget and its kernel store, not the search loop.

### The other large losses, by profile (baseline build, one round)

- `alternate-casei-ru` (48×): 96% in `Lits::find`. Its literal search probes up to three byte positions of each candidate 64 bytes at a time, then checks each candidate against every literal of the set in turn (`Lits::at`); case folding makes the set of the five Cyrillic names large, and [INFERENCE] the probed bytes, UTF-8 lead bytes among them, pass at most positions of Russian text. rebar's analysis of this group credits the crate's speed to Teddy, which verifies candidates by buckets of literals. The host-CPU build does not change it (273.6 against 276.7).
- `ucd-parse-line` (33× to 38×): 94% in the Pike VM (`closure` 68.6%, `pike_step` 25.0%). Every line matches, and every match's groups go through the Pike VM; the crate answers an anchored pattern's groups with its one-pass DFA.
- `url` (12×): 81% in `Dfa::compute`, the forward DFA's cache cleared 2,467 times a round (cap 184 states), the same sizing as `letters-ru`.
- `context` (8×): 94% in the Pike VM (`closure` 52.8%, `pike_step` 41.1%): the forward DFA, its cache cleared 156 times a round, gives way to the Pike VM by the 10-bytes-per-state rule. rebar's analysis of this group says the crate's lazy DFA clears its cache here too, but slowly enough to stay in use, with a 2 MiB cache against std's 64 KiB of transitions.

## What this does not show

- Wall time beyond one quiet run: each MB/s cell is hyperfine's median of 10 runs on one cpu at load 1.13, with no spread printed, and its whole-number rounding matters on the slowest rows (2 to 15 MB/s).
- Other hosts. One AMD Zen 3 machine with AVX2 and no AVX-512; the crate's run-time CPU detection and std's build-time choice would split differently elsewhere.
- Every class of rebar. Fourteen benchmarks, chosen across rebar's curated classes; the multi-pattern ones have no `std::regex` counterpart and are not here, and rebar's other several hundred are not run.
- Latency of one search. Every model here repeats searches over a large haystack or a compile; a program that matches one short string a few times is dominated by what each search sets up, which `compile` and `grep` touch only partly.
- Memory. Neither side's peak memory or cache size was recorded beyond the probe above.
- The regex crate's best case. The twin uses the crate's defaults; `regex-automata` directly, a `RegexSet`, or a tuned cache would do better on some rows.
