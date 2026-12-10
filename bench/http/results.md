# HTTP bench results

Generated from `run.sh` output on this host. Method and reproduction are in `README.md`. The ab history is in `results-comparators.md`; it does not separate the servers because ab saturated near 430k req/s.

## axum added (round r11349), measured on a quiet host at 3e6c8fcf0 (2026-12-01; median of 3, 10 s)

`axum/` joins the weir, tokio and C servers (README.md). On 2026-11-30 the round's builds kept the one-minute load at 16 to 26 on this host, so run.sh's gate refused a measurement (`QUIET_WAIT=10 bench/http/run.sh` exits 2: `one-minute load average 16.73, not under QUIET=4 after 10 s: not measuring`). The tables below were measured on 2026-12-01 with these commands, the four servers built from master 3e6c8fcf0 (`WEIR=…` its release build, the binary build-weir.sh uses; tokio 1.53.1, and axum 0.8.9 with tokio 1.54.1 and hyper 1.13.0, both ThinLTO; oha 1.17.0, perf 7.3.6-1, Linux 7.3.6-3-cachyos). The one-minute load before each server's throughput runs was 3.55 to 3.93 on two CPUs and 3.70 to 3.99 on eight cores, under run.sh's gate of 4; each cell is the median of 3 runs of 10 s after a 2 s warm-up, with the report's spread where it is 10% or more. Raw output: `/var/tmp/r11349/Integrator/quiet/http{2,8}` on the host.

    make -C bench/http CC=/usr/bin/gcc WEIR=target/release/weir
    bench/http/run.sh -o DIR2 > two-cpus.md        # weir-evented-uring, tokio, axum, uring-2t; SERVER_CPUS=0-1 LOAD_CPUS=4-15
    EVENTED_WORKERS=8 WEIR=target/release/weir bench/http/build-weir.sh
    SERVER_CPUS=0-7 LOAD_CPUS=8-15,24-31 bench/http/run.sh -o DIR8 \
        'weir-evented-uring@18101=env WEIR_DEVICE=uring bench/http/weir/bin/evented-w8' \
        'tokio=env WORKERS=8 bench/http/tokio/target/release/server' \
        'axum=env WORKERS=8 bench/http/axum/target/release/server' \
        'uring-8t=bench/http/uring/server -t 8' > eight-cores.md

**Eight cores:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p99 µs | nka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 1,328,005 | 1,495,020 | 261,872 | 76 | 307 | 1.30 | 20,993 | 23,725 | 6.2 |
| tokio | 1,159,306 | 1,466,413 | 203,700 | 164 (spread 12%) | 680 | 2.20 | 19,699 | 20,448 | 6.1 |
| axum | 952,850 | 1,170,784 | 233,456 | 126 (spread 16%) | 472 | 2.24 | 28,659 | 28,115 | 18.4 |
| uring-8t | 1,331,834 | 1,451,482 | 260,908 | 75 | 308 | 0.33 | 18,628 | 20,136 | 5.2 |

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p99 µs | nka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 622,506 | 576,418 | 183,419 | 145 (spread 10%) | 660 (spread 270%) | 1.08 | 18,828 | 12,816 | 6.2 |
| tokio | 601,282 (spread 31%) | 602,951 | 170,309 | 170 | 2,633 (spread 15%) | 2.08 | 18,566 | 13,966 | 6.0 |
| axum | 439,937 | 443,524 | 120,132 | 227 (spread 10%) | 1,568 (spread 22%) | 2.13 | 28,316 | 19,578 | 18.1 |
| uring-2t | 717,711 | 790,430 | 184,206 | 118 (spread 18%) | 2,153 (spread 103%) | 0.11 | 17,238 | 12,469 | 5.1 |

On eight cores Weir on io_uring is level with the C liburing server, the ceiling here (0.997× to 1.03× its requests per second), and ahead of tokio by 1.02× (255 connections) to 1.29× (no keep-alive) and of axum by 1.12× to 1.39×. On two CPUs the C server is ahead of Weir (Weir 0.87× at 64 connections, 0.73× at 255, 1.00× without keep-alive), and Weir is 0.96× to 1.08× tokio (whose 64-connection cell spread 31%) and 1.30× to 1.53× axum. axum spends 28,316 instructions per keep-alive request on two CPUs and 28,659 on eight, 1.53× and 1.45× tokio's 18,566 and 19,699 and against Weir's 18,828 and 20,993, and 18.1 and 18.4 KiB per connection against 5.1 to 6.2 for the other three.

What these do not show: another host than this one, a network rather than loopback, a reply larger than the 12-byte body (axum's headers make its reply 113 bytes to the others' 51, README.md "Fairness notes"), or a load generator on a machine of its own: oha ran on the same host's other cores.

**Smoke run of 2026-11-30**, kept as history: it showed that the four servers answer and every number parses, and is not a measurement:

    make -C bench/http CC=/usr/bin/gcc WEIR=/var/tmp/r11349/base/weir uring tokio axum weir
    SMOKE=1 SERVER_CPUS=14 LOAD_CPUS=30 taskset -c 14,30 bench/http/run.sh -o /var/tmp/r11349/Evidence/http-smoke2

Host AMD Ryzen 9 5950X, Linux 7.3.6-3-cachyos, TSC clocksource, `performance` governor, one-minute load 21.4 to 26.0 before each server's runs. weir 0604ababd's release build (`weir build -O`, clang 23.1.5); tokio comparator tokio 1.53.1, axum 0.8.9 with tokio 1.54.1 and hyper 1.13.0, both ThinLTO (rustc 1.101.0-nightly 3e92e1a2d 2026-11-01); liburing 2.15 with gcc 16.2.1; oha 1.17.0, perf 7.3.6-1. Each server ran on cpu 14 alone (its two workers sharing it) and oha on its SMT sibling 30, one run of each step: every server passed run.sh's route and keep-alive checks, every oha, strace and perf file parsed, and the report printed `not measured (smoke)` in each of the twelve throughput rows. Its per-request counters, taken at that saturation on one logical cpu rather than the two cores of the table above, and so not comparable with it:

| server | instr/req | cycles/req | syscalls/req (ka64) | KiB/conn |
|---|---:|---:|---:|---:|
| weir-evented-uring | 23,481 | 34,417 | 1.21 | 6.3 |
| tokio | 22,425 | 31,486 | 2.29 | 6.1 |
| axum | 30,543 | 45,467 | 2.35 | 18.2 |
| uring-2t | 22,196 | 33,185 | 0.62 | 5.1 |

Over 20,000 keep-alive requests, axum spent 1.36× tokio's instructions per request and 1.30× Weir's (a first smoke run gave 30,687 against tokio's 22,432 and Weir's 23,313: the same ratios to 0.02), and 18.2 KiB per idle connection against 6.1 to 6.3.

What the smoke run did not show: any throughput or latency, which a loaded host does not give; the two-core and eight-core configurations, where axum's per-request cost may differ from one shared cpu's (measured above); axum's numbers on the shared reply bytes, since it sends 113 bytes to the others' 51 (README.md "Fairness notes"); and anything over TLS or HTTP/2, which none of these servers speaks.

## Release pass at a348fd881 (2026-11-28; median of 3, 10 s; two passes)

`run.sh` with the commands of `README.md` (two CPUs: its "Run" block; eight cores: `EVENTED_WORKERS=8`, `SERVER_CPUS=0-7 LOAD_CPUS=8-15,24-31`), servers built from master a348fd881 (`cargo build --release --locked`, `RUSTC_WRAPPER=`, not incremental; `weir build -O` with `/usr/bin/clang` 23.1.5), tokio 1.53.1 ThinLTO (rustc 1.101.0-nightly 3e92e1a2d 2026-11-01, cargo 31d3246e0), liburing 2.15 with gcc 16.2.1, oha 1.17.0, perf 7.3.6, Linux 7.3.6-3-cachyos, TSC clocksource, `performance` governor. Each pass waited for run.sh's gate (one-minute load under 4) and nothing else of the round ran; the load the bench itself makes (oha on 12 or 16 CPUs) brings the average to 10–20 during a pass. Every pass was run twice, back to back; cells read "pass 1 / pass 2". The two-CPU keep-alive-64 configuration was also run alone with `REPS=5` (`CFGS=ka64`), twice: Weir 657,299 / 662,240, tokio 590,447 (spread 9%) / 587,794 (spread 41%), uring-2t 710,906 / 719,596. Raw output: `/var/tmp/r10817/BenchTables/http{2,8,2ka}-p{1,2}` on the host.

**Eight cores:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 1,336,984 / 1,335,991 | 1,484,263 / 1,486,910 | 264,066 / 263,129 | 46 / 46 | 77 / 77 | 1.32 / 1.29 | 21,095 / 20,986 | 23,677 / 23,440 | 6.8 |
| weir-blocking | 1,104,511 / 1,093,987 | 1,138,764 / 1,131,478 | 257,832 / 257,051 | 51 / 52 | 147 / 148 | 2.06 / 2.05 | 23,782 / 23,737 | 30,218 / 30,239 | 10.2 |
| tokio-w8 | 1,158,683 / 1,166,060 | 1,465,197 / 1,468,909 | 204,562 / 203,824 | 50 / 50 | 232 (spread 24%) / 187 (15%) | 2.19 / 2.19 | 19,515 / 19,505 | 20,021 / 19,996 | 6.1 |
| uring-8t | 1,328,990 / 1,320,199 | 1,442,898 / 1,451,402 | 259,459 / 259,978 | 46 / 47 | 76 / 78 | 0.33 / 0.37 | 18,678 / 18,737 | 19,966 / 20,195 | 5.2 / 5.1 |

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p99 µs | nka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 667,685 / 666,233 | 607,898 / 608,224 (21%) | 176,743 / 182,354 | 176 / 175 | 4,481 / 3,525 (36%) | 1.07 / 1.09 | 18,407 / 18,463 | 14,081 / 14,091 | 6.8 |
| weir-evented-epoll | 583,706 / 599,130 | 566,050 / 576,984 (32%) | 190,874 (8%) / 194,788 | 139 / 138 | 3,290 (45%) / 2,733 (31%) | 2.14 / 2.14 | 19,291 / 19,347 | 16,067 / 15,891 | 6.8 / 6.9 |
| weir-blocking | 425,075 / 432,935 | 417,018 / 413,835 | 183,676 / 184,071 | 529 / 503 | 952 / 946 | 2.05 / 2.05 | 23,206 / 23,233 | 21,384 / 20,793 | 8.4 / 10.2 |
| tokio | 591,420 / 591,614 | 610,831 / 609,664 (32%) | 170,877 / 172,038 | 172 / 172 | 2,490 / 2,496 | 2.08 / 2.08 | 18,388 / 18,368 | 14,180 / 14,392 | 6.0 |
| uring-1t | 519,992 / 519,707 | 457,800 (52%) / 359,248 (65%) | 133,845 / 133,661 | 177 / 173 | 673 / 665 | 0.04 / 0.04 | 16,965 / 16,800 | 9,236 / 10,443 | 5.2 |
| uring-2t | 716,231 / 757,570 | 797,686 / 799,109 | 186,817 / 189,404 | 116 / 124 | 1,423 (134%) / 1,807 (43%) | 0.09 / 0.09 | 16,838 / 16,764 | 12,689 / 12,643 | 5.1 / 5.2 |

- **Eight cores:** evented-uring is 1.15× tokio-w8 at 64 connections (both passes), 1.01× at 255 and 1.29× without keep-alive, and level with liburing (1.01×, 1.02–1.03×, 1.01–1.02×), with liburing's p99 (77 µs against 76–78) where tokio's is 187–232 µs. The two passes agree within 1% on every throughput cell. Against 2026-11-08 every server is 2–6% faster (another kernel, 7.3.6 against 7.3.1); the ratios moved by at most 0.02 except no-keep-alive against tokio (1.31× → 1.29×).
- **Two CPUs:** evented-uring is 1.13× tokio at 64 connections (1.11×, 1.13× in the five-run passes; 1.09× on 2026-11-08), level at 255 (0.99–1.00×) and 1.03–1.06× without keep-alive; evented-epoll, tokio's interface, is 0.99× and 1.01× at 64 connections. Without keep-alive Weir's p99 is 3.5–4.5 ms to tokio's 2.5 ms (4.6 against 2.3 on 2026-11-08). At saturation Weir and tokio spend the same per request (18,407 against 18,388 instructions, 14,081 against 14,180 cycles).
- **Against 2026-11-08:** every two-CPU server gained 20–35% throughput at keep-alive (tokio 452,141 → 591,420, Weir 494,462 → 667,685) and per-request cycles fell 20–45%: the kernel and host changed, not only the servers, so only the ratios carry over. weir-blocking's KiB/conn read 8.4 in one pass, 10.2 in the other.

## Idle-host pass after the launch round (2026-11-08; median of 3, 10 s)

`run.sh` with its default settings, both configurations of the 2026-11-05 pass, servers built from master 1d4c7d06 (weir with `/usr/bin/clang` 23.1.4; tokio 1.53.1 ThinLTO and liburing unchanged), on a fresh boot whose kernel keeps the TSC clocksource (no `read_hpet` in any profile), load 0.2 at the start. The two-CPU keep-alive-64 row is a second run of that configuration alone with `REPS=5` (`CFGS=ka64`), because tokio's three runs in the full pass spread 58%: its five runs here still spread 20%, Weir's 6%.

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 494,462 (5 runs) | 461,792 | 169,148 | 128 | 174 | 1.13 | 18,879 | 17,537 | 6.8 |
| weir-evented-epoll | 446,704 | 427,783 | 185,703 | 144 | 178 | 2.13 | 19,709 | 19,752 | 6.8 |
| weir-blocking | 314,532 | 299,814 | 179,944 | 193 | 656 | 2.22 | 24,687 | 31,396 | 10.3 |
| tokio | 452,141 (5 runs, spread 20%) | 464,385 | 163,533 (spread 15%) | 138 | 266 | 2.10 | 19,170 | 19,228 | 6.0 |
| uring-1t | 278,085 | 297,163 | 107,563 | 230 | 248 | 0.08 | 17,636 | 16,506 | 5.2 |
| uring-2t | 548,578 (5 runs, spread 22%) | 561,342 (spread 11%) | 177,456 (spread 16%) | 116 | 148 | 0.14 | 17,786 | 16,407 | 5.1 |

**Eight cores** (evented weir, tokio and liburing with 8 workers; blocking weir with its 256 threads):

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 1,285,753 | 1,412,009 | 254,130 | 48 | 79 | 1.46 | 21,633 | 24,299 | 6.8 |
| weir-blocking | 1,065,580 | 1,102,608 | 249,331 | 53 | 152 | 2.06 | 24,630 | 31,114 | 10.2 |
| tokio-w8 | 1,126,033 | 1,403,540 | 193,755 | 51 | 194 | 2.32 | 20,525 | 20,924 | 6.1 |
| uring-8t | 1,277,334 | 1,380,307 | 253,351 | 48 | 79 | 0.54 | 19,589 | 20,771 | 5.3 |

- **Two CPUs, keep-alive:** evented-uring is 1.09× tokio at 64 connections (1.12× on 2026-11-05) and level at 255 (0.99×), at 0.98× its instructions and 0.91× its cycles per request; `uring-2t` leads it by 11% and 22%.
- **Two CPUs, no keep-alive:** evented-uring 1.03× tokio, epoll 1.14×, blocking 1.10×; Weir's p99 here is 4.6 ms with a 33% spread (tokio's 2.3 ms, 75%): accept bursts on two CPUs, as in earlier passes.
- **Eight cores:** evented-uring is 1.14× tokio-w8 at 64 connections, 1.01× at 255 and 1.31× without keep-alive, and level with liburing (1.01×, 1.02×, 1.00×), with liburing's p99 (79 µs) against tokio's 194. tokio-w8 gained 19% at ka64 since 2026-11-05 (946,609 → 1,126,033) with the same binary, so the ratio moved from 1.30× by tokio's run, not Weir's (1,233,168 → 1,285,753).
- **Per request, against 2026-11-05:** Weir's instructions fell 1% on two CPUs (19,060 → 18,879) and 2% on eight (21,997 → 21,633); the 6% rise the HPET pass showed was the clocksource. The launch round's runtime changes (node labels, close tracking, `WEIR_RT`, trap sites) cost nothing measurable on this path. Memory per connection is unchanged.

## Pass on an HPET clocksource (2026-11-08, before a reboot; median of 3, 10 s): not comparable to the other passes, replaced by the one above

`run.sh` with its default settings, both configurations of the 2026-11-05 pass, servers built from master f7df674f (weir with `/usr/bin/clang` 23.1.4; tokio, liburing unchanged), started at load 1.4. **This boot's kernel runs on the HPET clocksource**: at boot (2026-11-07 11:47) it measured a 680-cycle TSC warp between CPUs, marked the TSC unstable and switched (`journalctl -k`; `tsc` is not among `available_clocksource`). Every kernel timestamp then reads HPET: `read_hpet` is 28% of weir-evented-uring's profile and 45% of tokio's, from the TCP stack and io_uring rather than the servers' own calls (strace shows no `clock_gettime` from weir). Every server lost 30–40% of its 2026-11-05 throughput, so only ratios within this pass mean anything; the README keeps the 2026-11-05 numbers until a boot with the TSC.

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 303,586 | 293,016 | 116,983 | 196 | 405 | 1.07 | 20,250 | 30,426 | 6.8 |
| weir-evented-epoll | 298,707 (spread 11%) | 277,839 | 118,141 | 219 | 307 | 2.16 | 20,983 | 32,051 | 6.9 |
| weir-blocking | 203,962 | 199,263 | 101,661 | 280 | 1,145 | 2.05 | 26,074 | 46,145 | 10.2 |
| tokio | 273,042 (spread 19%) | 286,434 | 93,920 | 232 | 441 | 2.31 | 20,741 | 33,011 | 5.9 |
| uring-1t | 159,011 | 158,188 | 60,732 | 402 | 430 | 0.06 | 18,632 | 28,171 | 5.2 |
| uring-2t | 318,777 | 323,586 (spread 11%) | 93,342 | 194 | 293 | 0.11 | 19,023 | 29,197 | 5.1 |

**Eight cores:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 794,162 | 905,086 | 172,206 | 77 | 122 | 1.35 | 23,435 | 38,254 | 6.8 |
| weir-blocking | 726,104 | 744,193 | 169,248 | 82 | 179 | 2.05 | 26,931 | 47,386 | 10.2 |
| tokio-w8 | 588,580 | 870,849 | 145,154 | 90 | 463 | 3.48 | 22,815 | 44,249 | 6.1 |
| uring-8t | 782,596 | 876,790 | 169,949 | 77 | 124 | 0.55 | 21,132 | 35,339 | 5.3 |

- **Ratios agree with 2026-11-05.** Two CPUs, ka64: evented-uring 1.11× tokio (1.12× then); eight cores, ka64: 1.35× tokio-w8 (1.30×) and 1.01× liburing (1.01×), p99 122 µs against tokio's 463. Per request on two CPUs, 0.98× tokio's instructions (0.98×) and 0.92× its cycles.
- **What the round changed is not visible here.** Instructions per request rose 6% on two CPUs (19,060 → 20,250) and on eight (21,997 → 23,435); with the clocksource moving every kernel path, which part is weir's (the launch round's runtime: node labels, close tracking, `WEIR_RT`) is not separable in this pass. A TSC boot reruns it.

## Idle-host pass (2026-11-05; median of 3, 10 s)

`run.sh` with its default settings, as the 2026-10-29 pass: once pinned to two CPUs (servers 0–1, load 4–15), then the 8-core configuration (servers 0–7, load 8–15 and 24–31), on a host running nothing else (load average below 1.0 at the start of each; the bench's own oha after). Every server built fresh: `weir` at 8207c83d with `/usr/bin/clang` (clang 23.1.4), tokio 1.53.1 with ThinLTO (rustc 1.101.0-nightly 3e92e1a2d), liburing with gcc; Linux 7.3.1. Every run had success rate 1.0. Raw output: a scratch directory, not committed.

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 484,821 | 452,793 | 171,223 | 130 | 174 | 1.11 | 19,060 | 17,059 | 6.8 |
| weir-evented-epoll | 424,644 (spread 35%) | 423,166 | 184,370 | 148 (spread 34%) | 183 | 2.16 | 19,902 | 21,314 | 6.9 |
| weir-blocking | 292,897 | 287,416 | 172,020 | 212 | 656 | 2.05 | 25,031 | 32,945 | 10.2 |
| tokio | 431,689 | 459,394 (spread 7%) | 157,597 | 146 | 279 | 2.10 | 19,513 | 19,733 | 6.0 |
| uring-1t | 258,180 | 272,123 | 103,815 | 248 | 264 | 0.07 | 17,924 | 15,683 | 5.2 |
| uring-2t | 521,547 (spread 21%) | 533,983 | 167,856 | 121 (spread 17%) | 146 (spread 7%) | 0.15 | 18,061 | 17,048 | 5.2 |

**Eight cores** (evented weir, tokio and liburing with 8 workers; blocking weir with its 256 threads):

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 1,233,168 | 1,364,920 | 246,623 | 50 | 87 | 1.61 | 21,997 | 24,477 | 6.8 |
| weir-evented-epoll-w8 | 1,150,504 | 1,287,496 | 222,569 | 53 | 88 | 2.74 | 22,753 | 28,553 | 6.9 |
| weir-blocking | 1,038,017 | 1,074,371 | 240,784 | 55 | 146 | 2.13 | 25,107 | 32,744 | 10.2 |
| tokio-w8 | 946,609 | 1,327,307 | 189,239 | 53 | 311 | 2.33 | 21,070 | 21,913 | 6.1 |
| uring-8t | 1,219,579 | 1,339,133 | 241,799 | 50 | 88 | 0.76 | 19,988 | 22,097 | 5.3 |

- **Two CPUs, keep-alive:** weir-evented-uring leads tokio by 12% at 64 connections and is 1% behind at 255, at 0.98× its instructions and 0.86× its cycles per request; `uring-2t` leads it by 8% and 18%. No ka64 outlier this time (the 2026-10-29 pass had one run at 753k); epoll's 35% spread is one run. epoll is 2% behind tokio at 64 connections, 8% at 255.
- **Two CPUs, no keep-alive:** evented-uring 1.09× tokio and level with `uring-2t` (1.02×); epoll 1.17× tokio. The uring p99 spread is 76% across the three runs (2,389 µs median).
- **Eight cores:** evented-uring is 1.30× tokio-w8 at 64 connections, 1.03× at 255 and 1.30× without keep-alive, and level with liburing (1.01×, 1.02×, 1.02×). Per request, 1.04× tokio's instructions and 1.12× its cycles, as in the earlier passes. p99 at 64 connections is 87 µs against tokio-w8's 311.
- **Against the 2026-10-29 pass:** every Weir and liburing throughput is within 7% of it; the largest moves are on two CPUs, evented-uring without keep-alive 182.5k → 171.2k and blocking at ka64 313.1k → 292.9k. tokio's ka64 moved 445.6k → 431.7k (two CPUs) and 972.9k → 946.6k (eight). Memory per connection is unchanged: 6.8 KiB evented against tokio's 6.0–6.1.

## Idle-host pass after the runtime round (2026-10-29; median of 3, 10 s)

`run.sh` with its default settings, as decision 1670's pass: once pinned to two CPUs (servers 0–1, load 4–15), once in the 8-core configuration (servers 0–7, load 8–15 and 24–31), then `bench/pool/run.sh`, one after another on a host running nothing else (load average 0.15 at the start; the bench's own oha after). Every server built fresh from `weir` at 5669f083 (decisions 1740–1743's runtime) with `/usr/bin/clang`, tokio 1.53.1 with ThinLTO, liburing with gcc. The kernel moved since decision 1670's pass (7.2.9 → 7.3.0-4-cachyos), and the comparators moved with it (tokio ka64 490k → 446k, uring-2t 573k → 508k, uring-1t cycles per request 16.4k → 14.7k), so ratios within this pass are the comparison, not req/s across passes. Every run had success rate 1.0. Raw output: `target/bench-idle2/{pin2,core8}`.

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 484,971 (spread 56%) | 462,871 | 182,543 | 130 (spread 39%) | 174 (spread 9%) | 1.06 | 19,037 | 18,477 | 6.8 |
| weir-evented-epoll | 419,562 | 422,668 | 185,035 | 149 | 184 | 2.15 | 19,901 | 21,435 | 6.8 |
| weir-blocking | 313,097 | 302,426 | 174,170 | 189 (spread 10%) | 656 (spread 7%) | 2.21 | 24,376 | 30,693 | 10.4 |
| tokio | 445,569 | 459,889 | 158,407 | 143 | 271 | 2.13 | 19,527 | 19,354 | 6.0 |
| uring-1t | 259,035 | 267,685 | 107,045 | 247 | 265 | 0.08 | 18,040 | 14,707 | 5.2 |
| uring-2t | 507,879 | 534,567 | 168,212 (spread 5%) | 125 (spread 13%) | 157 (spread 8%) | 0.08 | 18,034 | 17,758 | 5.1 |

**Eight cores** (evented weir, tokio and liburing with 8 workers; blocking weir with its 256 threads):

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 1,225,844 | 1,362,571 | 243,237 | 50 | 87 | 1.53 | 21,784 | 24,379 | 6.8 |
| weir-evented-epoll-w8 | 1,135,815 | 1,276,099 | 221,481 | 54 | 89 | 2.55 | 22,544 | 27,989 | 7.2 |
| weir-blocking | 1,056,430 | 1,090,632 | 238,606 | 55 | 141 | 2.05 | 24,644 | 31,223 | 10.4 |
| tokio-w8 | 972,930 | 1,333,672 | 190,539 | 52 | 308 | 2.38 | 21,014 | 21,991 | 6.0 |
| uring-8t | 1,207,984 | 1,327,846 | 239,345 | 51 | 90 (spread 12%) | 0.55 | 19,952 | 21,809 | 5.1 |

- **Without keep-alive the evented server now scales with workers (decision 1740):** 95.5k → 182.5k req/s on two workers and 91k → 243k on eight, io_uring; 1.15× tokio on two CPUs and 1.28× tokio-w8 on eight, level with liburing (`uring-2t` 168k, `uring-8t` 239k), with a p99 of 329 µs against tokio-w8's 733. The eight-worker runs agree within 1%; decision 1740's shared-host 127–201k was load.
- **Keep-alive, two CPUs:** weir-evented-uring leads tokio by 9% at 64 connections and 1% at 255, at 0.97× its instructions and 0.95× its cycles per request; `uring-2t` leads it by 5% and 15%. The ka64 spread is one run: 480k, 485k, then 753k (r3), above every other server's runs in this configuration; not traced. epoll is 6% behind tokio at 64 connections, 8% at 255.
- **Keep-alive, eight cores:** level with liburing (1.01× at 64, 1.03× at 255), 1.26× tokio-w8 at 64 and 1.02× at 255, every configuration's three runs within 2%. Per request, 1.04× tokio's instructions and 1.11× its cycles, as in decision 1670's pass (21,635 / 24,220 there).
- **Per keep-alive request against decision 1670's pass** (two CPUs; user and kernel instructions together): evented-uring 18,637 → 19,037 instructions and tokio 19,177 → 19,527, both about +2% [INFERENCE: the kernel update, since tokio's code did not change], syscalls 1.12 → 1.06.
- **Memory per connection rose** for the weir servers, comparators level: evented 6.2 → 6.8 KiB (7.2 for epoll on eight workers), blocking 5.8 → 10.4 KiB in both configurations; one `holdconns.py` reading each, cause not traced.

## Task frames from per-thread magazines (decision 1742)

Measured on 2026-10-29 under the other tracks' load (load average named per line; decision 1670's idle tables stay the reference). Not a `run.sh` pass: as decision 1740's section, `oha -c 64` for 5 s after a 2 s warm-up (`--disable-keepalive` for `nka64`), the server (`examples/http/evented.weir` by `build-weir.sh`, `WEIR_DEVICE=uring`) pinned to CPUs 0–1 (`w2`) or 0–7 (`w8`), oha on 8–15 and 24–31, `perf stat -p` on the server; futex calls from `strace -f -c -e trace=futex -p` on the server over `oha -n 20000`. `base` is `weir` at 93316709, `new` this decision's runtime, interleaved. A connection's task frame is 6,152 bytes (class 6,656): the acceptor's thread allocates it and the worker that serves the connection frees it.

| server | config | load | instr/req | context switches/req | futex calls/req (load) |
|---|---|---:|---:|---:|---|
| base w2 | ka64 | 19, 22, 92 | 18,885, 18,720, 19,181 | 0.00–0.01 | |
| new w2 | ka64 | 25, 73, 99 | 18,717, 19,011, 19,166 | 0.00–0.02 | |
| base w2 | nka64 | 24, 21, 82 | 57,609, 56,803, 57,024 | 0.32–0.36 | 0.022 (177), 0.025 (149) |
| new w2 | nka64 | 24, 201, 95 | 56,714, 54,767, 57,964 | 0.14–0.59 | 0.002 (167), 0.000 (138) |
| base w8 | nka64 | 26, 23, 77 | 65,991, 66,010, 65,919 | 1.07–1.22 | 0.026 (177), 0.019 (138) |
| new w8 | nka64 | 24, 223, 94 | 65,454, 63,040, 61,116 | 0.65–1.15 | 0.003 (156), 0.002 (128) |

- Keep-alive allocates no frame per request; its instructions per request are level. Without keep-alive each connection's frame went back to glibc on another thread than the one that allocated it, a lock of the main arena: the futex calls per request fall about tenfold. Instructions per request move within the spread the load gives them (base 56.8–57.6k on two workers, new 54.8–58.0k; eight workers 65.9–66.0k against 61.1–65.5k), and throughput moved with the host's load (75k–440k req/s keep-alive in the same hour), so neither is a comparison here.

## Connection-per-request load across workers (decision 1740)

Measured on 2026-10-29 with the other tracks' builds sharing the host: each line names the load average at its end, and the runs at load 7–14 are the ones to read; decision 1670's idle-host tables stay the reference. Not a `run.sh` pass: `oha --disable-keepalive -c 64` for 5 s after a 2 s warm-up, the server pinned to CPUs 0–1 (`w2`, `examples/http/evented.weir` as built by `build-weir.sh`) or 0–7 (`w8`, `EVENTED_WORKERS=8`), oha on 8–15 and 24–31, `perf stat -p` on the server for CPUs used (task-clock over wall), context switches and instructions per request, and each thread's CPU ticks from `/proc/<pid>/task/*/stat` after the run; `base` is `weir` at c22309cb, `new` this decision's runtime before decision 1741's two shard changes (adaptive shard locks, the finisher's own shard read first), interleaved. The committed runtime, measured once the load had risen to 22–40, serves the same way: w2 75k req/s on 1.42 CPUs, w8 105k on 2.87 CPUs with 1.18 context switches and 66,303 instructions per request, all eight threads busy (105–284 ticks).

| server | load | req/s | CPUs used | context switches/req | instr/req | p50 µs | p99 µs | threads busy (ticks per thread) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| base w2 | 12 | 91,481 | 0.98 | 0.00 | 53,250 | 682 | 902 | 1 of 2 (8, 402) |
| base w8 | 12 | 90,828 | 0.99 | 0.00 | 53,703 | 686 | 935 | 1 of 8 (1, 404; six threads gone) |
| new w2 | 12 | 116,233 | 1.75 | 0.35 | 57,860 | 415 | 1,831 | 2 of 2 (382, 382) |
| new w8 | 14 | 126,700 | 4.01 | 1.18 | 66,759 | 386 | 2,359 | 8 of 8 (118–360) |
| new w2 | 9 | 130,223 | 1.79 | 0.30 | 56,973 | 409 | 1,437 | 2 of 2 (399, 396) |
| new w8 | 11 | 161,720 | 4.09 | 1.21 | 66,708 | 299 | 1,719 | 8 of 8 (115–369) |
| new w8 | 20 | 201,129 | 4.42 | 1.17 | 66,477 | 271 | 693 | 8 of 8 (123–378) |

- **Cause, traced (decision 1740).** After one second of this load the eight-worker server had two threads left (`ls /proc/<pid>/task`): a worker leaves `Evented`'s loop on `slot_next` false and `slot_inflight` zero, read one after the other, and an accept completion applied by the acceptor's thread between the two (its continuation queued, then the entry counted out of flight) showed the first read a quiet table and the second nothing in flight. Each such worker's `par` branch ended for good, so the acceptor's thread served every connection: 0.99 CPUs whatever the worker count, as decision 1670 measured. A second cause kept the survivors idle: a spawned connection task was queued on the acceptor's own shard and one sleeper woken to steal it, but the acceptor's thread resubmitted its accept and took the task back in about a microsecond, before the sleeper was running.
- **After.** The "none" answer carries the in-flight count read under the same locks to the thread's next `slot_inflight`, so the loop's exit test is one view of the table (`tests/native.rs` `http_evented_keeps_its_workers_real_backends`: 4,096 closing connections from eight client threads against four workers, all four threads still there; the base runtime loses one or two); a spawned task is handed to a sleeping worker's own shard and that worker woken; a thread with a ring waits in `slot_reap` napping on its own ring as it does in `slot_next`, and a quiet table with ops in flight wakes nobody (the finisher reaps for it). Every worker then serves: eight workers use 4.0–4.4 CPUs and reach 127–201k req/s against the one thread's 91k, with p50 271–386 µs against 682; two workers use 1.75 CPUs for 116–130k.
- **What it costs.** A hand-off is a wake: 1.2 context switches per request on eight workers (0.3 on two, where the second worker is mostly busy and the task stays local), and 66.7k instructions per request against the single thread's 53.7k (eventfd writes, kernel wake-ups and the nap bookkeeping around them); keep-alive is unaffected (64 connections on two CPUs: 18.8k instructions per request, base and new, decision 1670's 18.6k). tokio-w8 pays the same kind of cost in decision 1670's idle tables: 198k req/s on 3.09 CPUs against its two-worker 161k on about 2. **Tried and rejected:** spinning up to 50 µs before the kernel wait, polling the ring every 5 µs (an `io_uring_enter` each under `DEFER_TASKRUN`): context switches fell to 0.01–0.07 per request but instructions per request rose to 95k (w2) and 143–153k (w8) and throughput fell (w2 130k → 80k, w8 162k → 146k at load 8–14). **Open:** the acceptor accepts one connection per scheduler round trip (`accept` always parks), so under this load the server's rate is bound by the client's closed loop over 64 connections (p50 271 µs ≈ 64/201k) and by the per-connection wake; a `sys_try` accept as `send` has (decision 603) would let the acceptor's thread accept a backlog in one step, batching the hand-offs.

## Idle-host pass (2026-10-28 evening; median of 3, 10 s)

`run.sh` with its default settings, once pinned to two CPUs (servers 0–1, load 4–15) and once in the 8-core configuration (servers 0–7, load 8–15 and 24–31), on a host running nothing else: load average 0.4–2.2 before each pass, the bench's own oha after. Every server was built fresh before the passes: the weir servers by `build-weir.sh` from `weir` at 11d48774 with `/usr/bin/clang` 23.1.1, tokio 1.53.1 with ThinLTO (the Makefile now sets it in the environment, since this repository's `.cargo/config.toml` sets `lto = false` over any manifest), liburing 2.15 with gcc 16.2.1. Raw output: `target/bench-idle/{pin2,core8}`.

**Two CPUs:**

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 520,422 | 505,401 | 95,481 | 121 | 172 | 1.12 | 18,637 | 17,203 | 6.2 |
| weir-evented-epoll | 488,027 | 466,878 | 95,556 | 131 | 166 | 2.20 | 19,458 | 19,029 | 6.2 |
| weir-blocking | 340,866 | 328,585 | 126,065 | 166 (spread 15%) | 666 (spread 12%) | 2.06 | 24,245 | 31,023 | 5.8 |
| tokio | 490,331 | 497,758 | 161,277 | 129 | 250 | 2.09 | 19,177 | 17,614 | 6.0 |
| uring-1t | 269,103 | 271,399 | 107,951 | 240 | 255 | 0.08 | 17,632 | 16,403 | 5.2 |
| uring-2t | 573,377 (spread 13%) | 577,552 | 167,109 (spread 15%) | 110 (spread 15%) | 131 (spread 9%) | 0.30 | 17,670 | 15,698 | 5.2 |

**Eight cores** (evented weir, tokio and liburing with 8 workers; blocking weir with its 256 threads):

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 1,242,017 | 1,365,972 | 91,053 | 49 | 92 | 1.56 | 21,635 | 24,220 | 5.9 |
| weir-evented-epoll-w8 | 1,162,785 | 1,288,530 | 91,317 | 52 | 94 | 2.80 | 22,553 | 28,360 | 7.0 |
| weir-blocking | 1,078,843 | 1,111,382 | 210,840 | 54 | 137 | 2.08 | 24,307 | 30,218 | 5.6 |
| tokio-w8 | 922,089 | 1,308,302 | 198,278 | 52 | 302 | 2.36 | 20,841 | 21,606 | 6.1 |
| uring-8t | 1,232,364 | 1,346,793 | 255,185 | 49 | 93 (spread 5%) | 0.56 | 19,751 | 21,337 | 5.4 |

- **Two CPUs, keep-alive: weir-evented-uring leads tokio** by 6% at 64 connections and 2% at 255, at 0.97× its instructions and 0.98× its cycles per request, with a p99 of 172 against 250 µs; the C liburing server (`uring-2t`) leads it by 10% and tokio by 17%. Against the decision 601–604 pass the per-request counters are level (18,821 → 18,637 instructions, 17,123 → 17,203 cycles) and ka64 moved 544,610 → 520,422 while tokio moved 485,348 → 490,331. The epoll backend is level with tokio at 64 connections, 6% behind at 255.
- **Eight cores, keep-alive: weir-evented-uring-w8 is level with liburing** (1.01× at 64 connections, 1.01× at 255) and ahead of tokio-w8 (1.35× at 64, 1.04× at 255), though it spends 1.04× tokio's instructions and 1.12× its cycles per request. tokio-w8 makes 0.27 `futex` calls per request, weir 0.04. Earlier 8-core tables (decisions 626, 1240) ran at load averages 20–340 and rank nothing against these.
- **Without keep-alive the evented server does not scale with workers:** 95.5k req/s on two workers, 91k on eight, io_uring and epoll alike, while the blocking server goes 126k → 211k and tokio 161k → 198k. Under `oha --disable-keepalive -c 64` for 5 s, `perf stat -p` puts evented-w8 at 0.99 CPUs (io_uring; 655 context switches) and 1.09 (epoll), blocking at 4.52 and tokio-w8 at 3.09, and `perf record` puts every evented-w8 sample, kernel and user, in one thread: one thread accepts and serves every connection. Why the other workers take none of those tasks is not traced; it is the open item for connection-per-request load.
- **The blocking server** makes 2.06 system calls per keep-alive request (2.37 in the decision 601–604 pass; decision 626 took the runtime lock off its system calls) and, on eight cores, 1.08M req/s at 64 connections.

## The idle path off the runtime lock (decision 1240)

Measured on 2026-10-28 with other tracks' builds sharing the host (load average 20–60). Not a `run.sh` pass: the 8-worker evented server (`EVENTED_WORKERS=8 bench/http/build-weir.sh`) pinned to CPUs 24–31, oha on 0–7 and 16–23, `base` the runtime of 53f0e439 and `new` this decision's, interleaved; `tokio` is `WORKERS=8` in the same passes. Throughput spread 30–80% between runs of one binary, so the per-request columns carry the result.

| measure (64 keep-alive connections unless noted) | base | new |
|---|---:|---:|
| `rt_lock` acquisitions per request (scratch counters by call site) | 0.70–0.84 | 0.016–0.08 |
| `rt_lock` contended / held of wall time | 41–44% / 27–31% | 1.5–4.7% / 0.5–3.1% |
| syscalls per request, `strace -f -c`, 20,000 requests (64 / 255) | 1.59–1.60 / 1.51–1.56 | 1.26 / 1.24–1.28 |
| `futex` per request (64 / 255) | 0.315–0.318 / 0.267–0.297 | 0.013–0.018 / 0.027–0.039 |
| mutex and futex symbols, `perf record` share of cycles | ~2.7% | ~0.7% |
| cycles per request, median of 5 pairs (64 / 255) | 36,547 / 33,958 | 35,536 / 32,928 |
| instructions per request (64) | 20,727 | 20,342 |
| context switches per request (64 / 255) | 0.052 / 0.020 | 0.023 / 0.006 |
| oha p50 µs, median (64 / 255) | 68 / 221 | 61 / 204 |
| req/s, median of 5 (64 / 255) | 749k / 669k | 762k / 704k |

tokio-w8 in the same passes: 224k (64) and 576k (255) req/s, 32,462 and 31,529 cycles per request.

## The demo on `std::net` (decision 1291)

Measured on 2026-10-28 with the default `run.sh` settings (3 runs of 10 s, 2 s warm-up), servers pinned to CPUs 16–17 and the load to 18–23, on a shared host: load average 18 at the start and 128 at the end. The `base-*` rows are the binaries of `examples/http` at cc2eb99f (its own `Net`, `Workers` and `Blocking`), the `weir-*` rows the demo on `std::net` (`Evented`, `Blocking`), both built by the same `weir` in the same pass. The per-request columns are what this section rests on; req/s moves within its spread.

| server | ka64 req/s | ka255 req/s | nka64 req/s | syscalls/req | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|
| base-evented-uring | 525,643 (spread 26%) | 656,675 (spread 12%) | 129,206 (spread 7%) | 1.14 | 19,640 | 12,451 | 8.0 |
| weir-evented-uring | 664,991 (spread 22%) | 666,336 | 124,346 (spread 12%) | 1.17 | 19,531 | 12,190 | 8.1 |
| base-blocking | 483,227 | 460,387 | 105,502 | 2.06 | 23,635 | 17,917 | 5.8 |
| weir-blocking | 479,227 | 460,654 | 115,172 | 2.11 | 23,611 | 17,795 | 4.1 |

- **No regression.** Instructions per keep-alive request are level (−0.6% evented, −0.1% blocking), as are syscalls; the evented server's extra 0.03 per request are `io_uring_enter` (0.04 → 0.06) and `write` (0.03 → 0.05), within the run-to-run range of the tables below (1.14–1.15).
- **KiB/conn** is the median of three separate measurements per server (`holdconns.py`, 64 connections); `run.sh`'s single reading gave base-evented 5.9, then 8.0 in all three repeats. The blocking server holds less per connection [INFERENCE: a connection's thread now runs the connection's own task, not an acceptor that also served].

## A `Mutex` off the runtime lock, and an 8-core configuration (decision 626)

Measured on 2026-10-22 while twelve other build and test jobs shared the host: load average 115–340 on 32 logical CPUs throughout (the run's start and end load is in each raw directory). Wall-clock throughput is therefore far below the idle-host tables further down (tokio ka64: 77k pinned, 85k on 8 cores, against 485k idle) and spreads of 30–100% are common, so these tables rank nothing on their own. The per-request columns (syscalls, instructions) and the interleaved A/B pairs are what this section rests on. Raw output: `target/tmp/http2` (pinned) and `target/tmp/http8` (8 cores) in the rt-lock worktree; the `base-*` rows are the binaries of 7ef1f534, built from the same sources in the same pass. The pinned `weir-*` rows and the mutex probe ran a build of the decision without its side lists (change (3)), which touch only parking and waking (a contended release finds its word's waiters in a bucket instead of the whole registry); the 8-core rows ran the final build.

**Mutex probe** (the review's `plock_P`: P `par` branches, each adding 1 to its own mutex 2×10⁷/P times; `shared_P`: P branches, one mutex, 4×10⁶ increments in total; median of 5 wall-clock runs, CPU seconds summed over threads, futex calls by `strace -f -c`; `pthread` is a C program with the same loop on a glibc mutex, for reference):

| P | plock base wall / CPU / futex | plock new wall / CPU / futex | pthread own wall / CPU | shared base wall / CPU | shared new wall / CPU / futex | pthread shared wall / CPU |
|---:|---|---|---|---|---|---|
| 1 | 2.39 / 0.52 / 0 | 0.38 / 0.09 / 0 | 0.67 / 0.17 | 0.24 / 0.11 | 0.044 / 0.021 / 0 | 0.13 / 0.03 |
| 2 | 1.77 / 0.79 / 1,955 | 0.23 / 0.09 / 0 | 0.42 / 0.20 | 0.21 / 0.15 | 0.064 / 0.052 / 35 | 0.11 / 0.05 |
| 4 | 1.40 / 0.80 / 4,292 | 0.076 / 0.10 / 0 | 0.21 / 0.20 | 0.33 / 0.32 | 0.089 / 0.079 / 257 | 0.11 / 0.10 |
| 8 | 1.45 / 2.45 / 7,962 | 0.057 / 0.10 / 3 | 0.10 / 0.21 | 0.88 / 0.86 | 0.115 / 0.17 / 1,410 | 0.12 / 0.26 |
| 16 | 1.57 / 5.54 / 16,805 | 0.041 / 0.10 / 8 | 0.057 / 0.21 | 1.65 / 1.77 | 0.123 / 0.15 / 394 | 0.13 / 0.36 |

- **Independent mutexes scale.** The same work costs the same 0.09–0.10 CPU seconds at every thread count and makes no futex call, so wall time falls with threads (0.38 → 0.041 s here; 0.20 → 0.025 s in an earlier run at load 30–100). At base the CPU grew tenfold from 1 to 16 threads and every count above one was slower than one thread. Under `--sequential-par` the probe takes 0.20–0.33 s against 1.2–2.0 s at base.
- **One shared mutex** does not scale, as no lock does, but no longer collapses: 0.12 s on 16 threads against 1.65 s at base, level with a glibc mutex's wall time at less than half its CPU (the spin before parking avoids most system calls).
- **An uncontended pair** costs half a glibc mutex's: 0.09 against 0.17–0.21 CPU seconds for 2×10⁷.

**HTTP, pinned to 2 CPUs** (`SERVER_CPUS=0-1`, the configuration of every table below; same binaries, default `run.sh` settings):

| server | ka64 req/s | ka255 req/s | nka64 req/s | syscalls/req | futex/req | instr/req |
|---|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 89,463 (spread 53%) | 60,031 (spread 118%) | 28,801 | 1.14 | 0.05 | 20,586 |
| base-evented-uring | 102,863 (spread 24%) | 91,964 (spread 47%) | 26,946 | 1.14 | 0.06 | 20,228 |
| weir-blocking-uring | 158,415 (spread 12%) | 227,922 (spread 23%) | 34,929 (spread 107%) | 2.10 | 0.04 | 24,946 |
| base-blocking-uring | 169,794 | 170,335 (spread 16%) | 28,400 (spread 31%) | 2.68 | 0.32 | 24,749 |
| tokio | 77,227 (spread 76%) | 70,578 (spread 60%) | 17,661 (spread 108%) | 2.08 | 0.01 | 19,934 |
| uring-2t | 120,068 (spread 24%) | 111,567 (spread 32%) | 34,890 (spread 40%) | 0.18 | 0 | 18,339 |

**HTTP, 8 cores** (README.md "8-core configuration": servers on CPUs 0–7, load on 8–15 and 24–31; evented weir, tokio and liburing with 8 workers, blocking weir with its 256 threads):

| server | ka64 req/s | ka255 req/s | nka64 req/s | syscalls/req | futex/req | instr/req |
|---|---:|---:|---:|---:|---:|---:|
| weir-evented-uring-w8 | 108,240 (spread 8%) | 131,635 (spread 34%) | 24,325 (spread 24%) | 1.69 | 0.37 | 22,600 |
| base-evented-uring-w8 | 171,578 (spread 28%) | 231,979 (spread 42%) | 29,285 (spread 63%) | 1.64 | 0.34 | 23,010 |
| weir-blocking-uring | 167,107 (spread 107%) | 147,227 (spread 94%) | 31,782 | 2.28 | 0.05 | 25,837 |
| base-blocking-uring | 206,184 (spread 58%) | 232,158 (spread 57%) | 24,329 (spread 32%) | 2.50 | 0.34 | 25,695 |
| tokio-w8 | 85,017 (spread 34%) | 110,012 (spread 78%) | 17,399 (spread 38%) | 2.18 | 0.11 | 19,248 |
| uring-8t | 197,258 (spread 86%) | 279,038 (spread 30%) | 51,165 (spread 13%) | 0.37 | 0 | 20,617 |

- **The blocking server** no longer takes the runtime lock per system call: futex calls per keep-alive request fall from 0.32–0.34 to 0.04–0.05 in both configurations, and syscalls per request from 2.68 to 2.10 pinned.
- **The evented server** is unchanged per request on 2 cores (1.14 syscalls, 0.05 futex). On 8 workers it makes 0.37 futex calls per request, new and base alike, against 0.05 on 2: the runtime lock still serialises its idle path. `strace -f -k` over 20,000 requests puts the futex calls in `slot_next`'s sleep (taking the lock to count itself and register in `block_on`) and in `dev_pump` retaking it after the kernel wait; that is the next split (roadmap M5 Phase 3).
- **The 8-core ka64 gap between weir-evented-w8 and base is load, not the change**: four interleaved 4-second runs of the two binaries (`oha -c 64`, same CPU sets, load 140–161) gave new/base 133k/127k, 121k/102k, 89k/88k, 98k/72k: the new runtime at least level in every pair.

## After the runtime round (decisions 601–604; median of 3, 10 s)

Raw output is in `/tmp/bench-final2`: eight servers in one pass. The `master-*` rows are the binaries of a216a315, the commit before the round, built from the same sources at the time. The round changed four things:

- **The runtime (601):** one eventfd write per sleep, the slot table sharded per thread with stealing and targeted wakes, and the comm lookup inlined.
- **`http.weir`'s scans (602):** one bound compare per byte.
- **`sys_try` (603):** the evented `send` completes in its clause.
- **The epoll backend (604):** edge-triggered registrations with a readiness cache.

Results against tokio:

- **evented-uring:** above tokio at both keep-alive loads, +12% at 64 connections (544,610 vs 485,348) and +5% at 255. Instructions per request are 18,821 (tokio 19,489), cycles 17,123 (17,981), and syscalls 1.15 per request. Against master it gains 26% at 64 connections, and instructions per request fall from 23,288.
- **evented-epoll:** level with tokio at 64 connections, 5% below at 255.
- **The C liburing server (uring-2t):** still ahead, by 5% at 64 connections.
- **Blocking server:** keep-alive unchanged. Without keep-alive it gains 11% (134,684 vs 120,825). Its futex calls per request fall from 2.03 to 0.35, since a push now wakes one sleeping thread instead of broadcasting to all 255.
- **nka64, evented rows:** these spread 38–55% from run to run, so they are not a comparison.

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | cycles/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 544,610 (spread 6%) | 520,990 | 164,317 (spread 38%) | 111 | 228 (spread 8%) | 1.15 | 18,821 | 17,123 | 6.0 |
| weir-evented-epoll | 483,678 | 470,006 | 107,917 (spread 55%) | 128 | 180 | 2.22 | 19,573 | 18,293 | 6.0 |
| weir-blocking-uring | 329,246 | 312,939 | 134,684 | 184 | 662 | 2.37 | 24,345 | 28,466 | 5.8 |
| master-evented-uring | 432,853 | 439,215 | 100,021 | 148 | 224 | 2.00 | 23,288 | 20,338 | 6.1 |
| master-evented-epoll | 446,787 | 439,542 | 97,503 (spread 6%) | 140 | 247 | 3.11 | 21,484 | 19,009 | 6.3 |
| master-blocking-uring | 330,528 | 314,956 | 120,825 (spread 8%) | 183 | 664 | 4.06 | 24,682 | 29,518 | 7.3 |
| tokio | 485,348 | 497,254 | 138,495 (spread 9%) | 131 | 257 | 2.08 | 19,489 | 17,981 | 6.0 |
| uring-2t | 569,401 | 591,650 | 153,386 | 110 | 165 (spread 8%) | 0.13 | 17,811 | 15,810 | 5.1 |

Per keep-alive request, from `perf stat` on user and kernel instructions separately and from callgrind (`/tmp/weir-bench`, 200k requests, server on 2 cores):

- **Kernel:** about 15.1–15.5k instructions for every server; that is the TCP stack.
- **Runtime lock:** weir-evented-uring's user instructions went from 5,812 to 3,568, against tokio's 4,143. Callgrind attributes 647 of master's 5,885 to `pthread_mutex_lock`/`unlock`, before contention spin.
- **`weir_rt_comm`:** 322 instructions in master.
- **`serve`:** 2,521 in master. The byte loops left in it, 1,428 instructions, are what a SIMD byte search could take (decision 602).

### Where the margin over tokio comes from

Under keep-alive saturation every server here is cycle-bound: requests per second are the cores used times the clock divided by cycles per request, within 1% for each row. The table is from `perf stat` on user and kernel events separately, 8 s at 64 connections, two runs each (the second shown; they agree within 2%). `tokio-nofmt` is a scratch copy of the comparator, not committed, whose `reply` writes the head with byte copies and a hand-rolled decimal instead of `write!`, the way `http.weir` writes it; its replies are byte-identical.

| server | req/s | CPUs used | user cycles | kernel cycles | user instr | kernel instr | user IPC |
|---|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 518,153 | 2.00 | 2,096 | 15,152 | 3,554 | 15,232 | 1.70 |
| weir-evented-epoll | 488,923 | 2.00 | 2,402 | 15,899 | 4,031 | 15,577 | 1.68 |
| tokio | 477,306 | 1.92 | 2,095 | 15,678 | 4,145 | 15,422 | 1.98 |
| tokio-nofmt | 481,146 | 1.92 | 1,901 | 15,746 | 3,536 | 15,423 | 1.86 |

- **User space is even.** weir-evented-uring and tokio spend the same user cycles per request. Weir's 590 fewer instructions are tokio's `core::fmt` (`write!` of the head: 597 per request in callgrind), which runs at high IPC. With the head written directly, tokio's user instructions equal weir's (3,536 vs 3,554), and it saves 194 user cycles but no throughput.
- **The kernel is the margin.** io_uring takes about 550 kernel cycles per request off tokio's epoll path for the same kernel instructions: one `io_uring_enter` per 16 requests reaps the receives, so the request costs one `sendto` instead of `recvfrom` plus `sendto` and a share of `epoll_wait`.
- **tokio leaves 4% of its two cores idle.** It uses 1.92 CPUs at saturation, against 2.00 for both weir backends. That is why weir-evented-epoll, at 1–3% more kernel and 15% more user cycles per request than tokio, still matches or passes it here.
- By callgrind (20,000 requests), weir's user instructions are `serve` and the head writers 2,162, the slot runtime 416, the Weir-written executor loop and task step functions 290, the device path 674 (including `sys_try` and `send`). tokio's are the request code 2,179, formatting 597, its I/O driver and `recv`/`send` 730, task harness and scheduler 427, and unnamed libc 200.

### Latency below saturation, and io_uring against epoll

Keep-alive latency from oha at a fixed offered rate (`-q`, 64 connections) or closed-loop (one connection: unloaded; 64: saturated), 8 s after a 2 s warm-up, with the server's CPU from `perf stat` task-clock (`/tmp/weir-bench/lat.sh`). Each cell spans 2–3 runs. Every server here is cycle-bound only at saturation; below it the rate is offered, so CPU per request is the efficiency column. At a 400k target oha delivered about 300k over 64 connections, and every server's p50 is the same there, so those rows measure the load generator as much as the servers.

| load | weir-evented-uring | weir-evented-epoll | tokio |
|---|---|---|---|
| 1 connection | p50 10.0–10.3 µs, p99 17.1–17.3, 7.2–7.5 µs CPU/req | p50 10.1, p99 18.7–18.9, 7.5–7.7 | p50 9.1–13.2, p99 17.2–26.1, 4.3–4.7 |
| 50k req/s | p50 72–95 µs, p99 304–434, p99.9 0.60–1.57 ms, 4.4–4.7 | p50 73–80, p99 354–463, p99.9 0.46–1.63 ms, 4.6–4.8 | p50 74–134, p99 0.30–1.46 ms, 4.3–4.9 |
| 100k req/s | p50 115–171 µs, p99 492–911, p99.9 0.81–1.97 ms, 4.5–6.3 | p50 119–120, p99 513–533, p99.9 0.82 ms, 4.5–4.6 | — |
| 200k req/s | p50 156–158 µs, p99 497, p99.9 1.02–1.13 ms, 4.9 | p50 161–162, p99 521–524, p99.9 1.36–1.57 ms, 5.0 | p50 162–164, p99 501, p99.9 0.57–0.63 ms, 4.0 |
| saturated | 522–529k req/s, p99 237–240 µs | 484k (table above), p99 180 µs | 485k, p99 257 µs |

- **Unloaded, and at 50k:** the two backends are level. p99.9 at 50k swings 3× from run to run on every server, so it ranks nothing.
- **100k: epoll's tail is steadier.** Two of three io_uring runs had p99 ~910 µs and p99.9 ~1.96 ms, one of them at 6.3 µs CPU per request, while all three epoll runs had p99 513–533 µs and p99.9 0.82 ms. The third io_uring run matched epoll. The cause is not traced.
- **Saturated: io_uring has the throughput, epoll the tail.** The ring's `IORING_SETUP_DEFER_TASKRUN` (`rt_dev.c`) posts a completion only when the worker next reaps, so completions batch. A scratch build without it (`IORING_SETUP_SINGLE_ISSUER` alone; not committed) ran 516–526k req/s with p99 169–183 µs, epoll's tail at io_uring's throughput within about 1%. At 50k the flag is ahead: p50 72 vs 78–79 µs and 4.6 vs 5.0 µs CPU per request.
- **Below saturation weir costs more CPU per request than tokio, on both backends:** 4.9–5.0 against 4.0 µs at 200k, 7.2–7.7 against 4.3–4.7 µs on one connection. tokio's p99.9 at 200k–300k (0.56–0.63 ms) is also below weir's (0.69–1.57 ms); weir's p50 is equal or lower everywhere. The cost per request falls only when the workers stop sleeping, which suggests sleep and wake-up cost (not traced).
- **Open:** dropping `DEFER_TASKRUN`, once a full `run.sh` pass confirms the throughput holds; tracing io_uring's slow runs at 100k and weir's CPU per request below saturation.

## After the refactor round (decisions 456–463; median of 3, 10 s)

Raw output: `/tmp/bench-refactor` (nine servers in one pass). The weir servers are built from the same sources by the refactored `weir` (`old-*` rows: the binary of a90780f, the commit before the round, in the same pass). The round changed native lowering (typed effect keys, one glue builder, true field alignment, `nsw`/`nuw` on proved arithmetic) but not the HTTP library or the runtime's hot path, and the servers show it: old and new are within run-to-run spread on every configuration, and instructions per request differ by 0.2% (evented io_uring 22,923 → 22,978, epoll 20,920 → 20,885). The comparators match the decision 401 pass below (tokio ka64 478,613 → 478,382, uring-1t 270,141 → 269,678), while weir-evented-uring rose from 418,278 there to 433–442k here in both builds: that is decisions 402–455 (decision 409's O(1) `slot_take` among them), not this round. tokio is now 1.08× weir-evented-uring at 64 keep-alive connections (1.14× below) and spends 0.84× its instructions per request (0.82×).

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 442,418 | 445,622 | 95,637 | 145 | 217 | 2.23 | 22,978 | 6.3 |
| weir-evented-epoll | 453,600 | 446,302 | 127,445 (spread 6%) | 138 | 247 | 3.12 | 20,885 | 6.2 |
| weir-blocking-uring | 341,030 | 329,682 | 116,270 (spread 12%) | 179 | 623 | 3.89 | 24,513 | 7.3 |
| weir-blocking-epoll | 338,289 | 323,192 | 113,535 (spread 13%) | 180 | 629 | 3.85 | 24,635 | 7.2 |
| old-evented-uring | 433,407 | 448,427 | 95,417 | 148 | 223 | 2.08 | 22,923 | 6.3 |
| old-evented-epoll | 454,873 | 443,482 | 125,707 (spread 6%) | 138 | 245 | 3.10 | 20,920 | 6.4 |
| tokio | 478,382 | 495,022 | 161,535 | 133 | 246 | 2.09 | 19,201 | 6.0 |
| uring-1t | 269,678 | 272,247 | 109,047 | 238 | 256 | 0.04 | 17,691 | 5.2 |
| uring-2t | 568,878 | 581,902 | 175,323 | 112 (spread 7%) | 144 (spread 14%) | 0.18 | 17,664 | 5.1 |

## One-pass header parser in weir (decision 401; median of 3, 10 s)

Raw output: `/tmp/bench-parse` (all seven servers in one pass). `examples/http/http.weir` parses the request once (decision 401): the request line, then each header line, with `Connection` read as a list of options and the HTTP/1.0 rule; a malformed or over-long request gets `400`. The comparators read `Connection` as a list too. On 29 probe requests (routes, `Connection` spellings and lists, HTTP/1.0, pipelining, malformed and 1024-byte heads) all four servers send byte-identical replies and close on the same ones.

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 418,278 | 415,249 | 98,163 | 155 | 229 | 1.91 | 23,554 | 6.1 |
| weir-evented-epoll | 428,497 | 403,418 | 137,455 | 147 | 259 | 3.08 | 21,513 | 6.1 |
| weir-blocking-uring | 337,632 | 325,626 | 110,601 (spread 8%) | 181 | 624 | 4.09 | 24,436 | 7.4 |
| weir-blocking-epoll | 336,136 | 327,121 | 112,117 (spread 7%) | 182 | 633 | 3.40 | 24,582 | 7.2 |
| tokio | 478,613 | 537,443 (spread 9%) | 164,124 | 133 | 253 | 2.12 | 19,202 | 6.0 |
| uring-1t | 270,141 | 268,749 | 108,220 | 236 | 258 | 0.10 | 17,559 | 5.2 |
| uring-2t | 573,751 | 582,043 (spread 29%) | 180,566 | 110 (spread 10%) | 137 (spread 11%) | 0.22 | 17,631 | 5.1 |

Against the substring search (next table), weir's instructions per keep-alive request fell 9–11% (evented io_uring 26,174 → 23,554, evented epoll 24,115 → 21,513, blocking io_uring 26,996 → 24,436), and `serve`'s share of the evented profile fell from 5.6% to 4.2% (io_uring) and from 7.5% to 4.7% (epoll). Cycles per request fell less (evented io_uring 22,272 → 21,440), and throughput did not move beyond the spread (ka64 420,894 → 418,278). The comparators are unchanged within the spread. tokio stays 1.14× weir-evented-uring at 64 keep-alive connections, now with 0.82× its instructions per request. Remaining differences: none on the routes, `Connection` and HTTP/1.0 rules.

## Comparators on weir's buffer rules (substring search in weir; median of 3, 10 s)

Raw output: `/tmp/bench-fair` (all seven servers in one pass). tokio and liburing now follow `examples/http/http.weir`'s limits (decision 400): a 1 KiB request buffer and a 4352-byte reply buffer per connection, allocated once at accept and reused, so no allocation per request; no `Content-Type`; `/len/N` up to 4096. Every bench-path reply is byte-identical across the servers. The weir sources are unchanged; their rows are a re-run in the same pass.

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 420,894 | 408,030 | 96,267 (spread 45%) | 154 | 227 | 1.79 | 26,174 | 6.0 |
| weir-evented-epoll | 426,921 | 397,409 | 128,433 (spread 10%) | 146 | 260 | 3.09 | 24,115 | 6.2 |
| weir-blocking-uring | 338,601 | 323,840 | 104,543 (spread 13%) | 180 | 630 | 4.09 | 26,996 | 7.2 |
| weir-blocking-epoll | 333,636 | 326,835 | 107,021 (spread 8%) | 183 | 635 | 3.57 | 26,993 | 7.4 |
| tokio | 482,233 | 495,156 | 162,330 | 132 | 252 (spread 6%) | 2.08 | 19,169 | 6.0 |
| uring-1t | 268,840 | 266,185 | 109,251 | 238 | 256 | 0.08 | 17,597 | 5.2 |
| uring-2t | 593,249 (spread 5%) | 582,660 | 178,301 | 109 | 137 | 0.18 | 17,678 | 5.1 |

Against the previous comparators (next table), throughput moved within run-to-run spread: tokio ka64 −1.6%, ka255 0.0%, nka64 +2.1%; uring-2t ka64 −2.1%. Instructions per request fell about 1% (tokio 19,360 → 19,169, uring-1t 17,769 → 17,597). The per-request allocation and the 26 header bytes were not what separated the servers. Memory per connection did move: tokio 8.6 → 6.0 KiB, liburing 7.9 → 5.2 KiB, so with equal buffers weir-evented and tokio hold the same, and liburing's 5,416-byte `struct conn` is the floor. The keep-alive gap stands: tokio is 1.15× weir-evented-uring at 64 connections and spends 0.73× its instructions per request.

Differences left: on the bench path, weir finds `connection: close` by substring search, twice per request, where the comparators parse header lines (favours the comparators); off it, weir ignores the HTTP version (HTTP/1.0 stays open), misses `Connection:close` without a space and closes on `connection: close` inside any other header value, and an over-long head or a malformed request line gets `400` from the comparators and a close without reply from weir.

## After the `Connection` header fix (old comparators; median of 3, 10 s)

Raw output: `/tmp/bench-395` (blocking, tokio, liburing) and `/tmp/bench-395e` (evented; rerun because a stray server held its port in the first pass). The library matched `Connection: close` case-sensitively, oha sends `connection: close`, so weir never closed first and the client held every TIME_WAIT (decision 394, *Later*). tokio and liburing here used 8 KiB request buffers, allocated each reply (`format!` + `Vec`, `malloc`), and sent `Content-Type: text/plain`.

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs | syscalls/req (ka64) | instr/req | KiB/conn |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| weir-evented-uring | 420,418 | 414,933 | 98,045 (spread 33%) | 154 | 226 | 1.68 | 26,022 | 6.1 |
| weir-evented-epoll | 427,873 | 402,103 | 130,494 | 147 | 258 | 3.11 | 24,202 | 6.2 |
| weir-blocking-uring | 336,184 | 326,060 | 115,473 | 181 | 636 | 3.79 | 27,026 | 7.4 |
| weir-blocking-epoll | 335,441 | 321,426 | 122,762 | 181 | 631 | 3.46 | 27,144 | 7.1 |
| tokio | 489,848 | 495,210 | 159,007 | 130 | 242 | 2.09 | 19,360 | 8.6 |
| uring-1t | 268,505 | 277,905 | 107,814 | 240 | 257 | 0.06 | 17,769 | 7.9 |
| uring-2t | 605,925 | 582,591 | 170,885 | 101 | 143 | 0.09 | — | 7.8 |

## Decision 394 run (before the header fix; median of 3, 10 s)

Raw output: `/tmp/bench-final`; before-numbers and method in decision 394. Keep-alive is 64 or 255 connections; no keep-alive is 64 connections. Blocking io_uring halted in every earlier run and is valid here.

| server | ka64 req/s | ka255 req/s | nka64 req/s | ka64 p50 µs | ka64 p99 µs |
|---|---:|---:|---:|---:|---:|
| weir-evented-uring | 419,316 | 420,306 | 21,505 | 155 | 227 |
| weir-evented-epoll | 430,170 | 401,751 | 21,396 | 146 | 257 |
| weir-blocking (uring) | 339,466 | 329,482 | 21,178 | 179 | 631 |
| weir-blocking-epoll | 333,400 | 328,052 | 21,086 | 182 | 639 |
| tokio | 487,922 | 494,057 | 158,715 | 131 | 242 |
| uring-1t | 269,799 | 269,724 | 108,407 | 238 | 255 |
| uring-2t | 579,748 | 582,460 | 174,397 | 110 | 132 |

Syscalls per keep-alive request (strace, ka64): evented io_uring 1.76, evented epoll 3.05, blocking epoll 3.89, tokio 2.09. Non-keep-alive is unchanged at about 21k req/s on both weir devices (see decision 394, open).

## Machine

- CPU: AMD Ryzen 9 5950X, 16 cores / 32 threads (SMT on). The spec assumed 32 cores; this host has 16.
- Kernel: 7.2.9-1-cachyos. perf 7.2.9 (`perf_event_paranoid` = -1; `perf stat` and `perf record` permitted).
- oha 1.16.0 (`/usr/bin/oha`). strace for syscall counts. gcc (`/usr/bin/gcc`) for liburing.
- `ulimit -n` 524288. `ulimit -l` (RLIMIT_MEMLOCK) 8192 KiB soft and hard; cannot be raised by this user.
- CPU sets: servers `taskset -c 0-1`; load (oha, holdconns) `taskset -c 4-15`. CPUs 0 and 1 are two physical cores whose SMT siblings are 16 and 17. Those siblings and 18-31 get no load from the bench. The server gets 2 logical CPUs, not 2 cores.

## Method

- Throughput: oha `-z 10s --no-tui --output-format json`, 2 s warm-up before each measured run, one fresh server process per run (every rep and every configuration). Configurations: keep-alive 64 connections; keep-alive 255 connections; `--disable-keepalive` with 64 connections. Reported value is the median of 3 runs; spread is `(max-min)/median`, shown when above 5%.
- Latency p50, p99 and p99.9 come from oha's `latencyPercentiles`, in µs, median of 3.
- `successRate` is checked on every run. A run that does not reach 1.0 is a failure, not a number.
- RSS: VmRSS of the server before and after 64 held keep-alive connections (`holdconns`).
- Syscalls per request: `strace -c -f` over 10,000 keep-alive requests, startup subtracted.
- Instructions and cycles per request: `perf stat -p` over 200,000 keep-alive requests after warm-up. Flat symbols: `perf record` over another 200,000 requests.
- weir builds: `bench/http/build-weir.sh`. Copies of `examples/http/{blocking,evented}.weir` with `let serve_port = 0;` replaced by a fixed port (evented 18101, blocking 18102), built with `weir build -O`. `WEIR_DEVICE=uring` selects the io_uring device; `WEIR_DEVICE=epoll` the epoll device.

## Throughput

**Keep-alive, 64 connections**

| server | req/s | p50 µs | p99 µs | p99.9 µs | runs |
|---|---:|---:|---:|---:|---:|
| weir-evented-uring | 172,662 | 362 | 705 | 2,278 | 3 |
| weir-evented-epoll | 178,062 | 350 | 673 | 2,242 | 3 |
| weir-blocking-epoll | 52,960 (spread 6%) | 14 (spread 8%) | 23,509 (spread 23%) | 51,339 (spread 23%) | 3 |
| weir-blocking (io_uring device) | FAILED | | | | 0 valid |
| tokio | 489,884 | 130 | 244 | 275 | 3 |
| uring-1t | 264,278 | 243 | 259 | 357 | 3 |
| uring-2t | 602,805 (spread 8%) | 105 | 131 | 191 | 3 |

**Keep-alive, 255 connections**

| server | req/s | p50 µs | p99 µs | p99.9 µs | runs |
|---|---:|---:|---:|---:|---:|
| weir-evented-uring | 163,000 | 1,560 | 2,950 | 4,293 | 2 (see anomalies) |
| weir-evented-epoll | 168,228 | 1,510 | 2,913 | 4,251 | 3 |
| weir-blocking-epoll | 75,114 (spread 99%) | 866 (spread 99%) | 9,207 (spread 888%) | 335,113 (spread 189%) | 3 |
| weir-blocking (io_uring device) | FAILED | | | | 0 valid |
| tokio | 509,876 (spread 19%) | 492 | 781 | 1,000 | 3 |
| uring-1t | 280,148 | 885 | 1,019 | 1,346 | 3 |
| uring-2t | 580,522 (spread 10%) | 433 | 546 | 994 | 3 |

**No keep-alive, 64 connections**

| server | req/s | p50 µs | p99 µs | p99.9 µs | runs |
|---|---:|---:|---:|---:|---:|
| weir-evented-uring | 20,179 | 1,271 | 12,886 | 15,736 | 3 |
| weir-evented-epoll | 19,994 | 1,387 | 12,986 | 16,436 | 3 |
| weir-blocking-epoll | 3,177 | 19,549 | 32,229 | 40,358 | 3 |
| weir-blocking (io_uring device) | FAILED | | | | 0 valid |
| tokio | 159,612 | 318 | 2,927 | 8,080 | 3 |
| uring-1t | 108,143 | 583 | 740 | 828 | 3 |
| uring-2t | 174,853 (spread 18%) | 330 | 1,366 | 5,531 | 3 |

Aborted-at-deadline counts from oha (requests in flight when the 10 s ended) are 150-760 per run for every row. These are not failures.

## Memory, syscalls, instructions

| server | KiB/conn (64 held keep-alive) | syscalls/req | instr/req | cycles/req | IPC |
|---|---:|---:|---:|---:|---:|
| weir-evented-uring | 6.2 | 9.56 | 33,900 | 27,440 | 1.24 |
| weir-evented-epoll | 6.2 | 9.80 | 32,724 | 29,865 | 1.10 |
| weir-blocking-epoll | 31.1 | 22.03 | 131,589 | 108,073 | 1.22 |
| weir-blocking (io_uring device) | 123.1 | not valid | not valid | not valid | |
| tokio | 8.6 | 2.09 | 19,342 | 17,910 | 1.08 |
| uring-1t | 7.9 | 0.09 | 17,699 | 15,851 | 1.12 |
| uring-2t | 7.8 | 0.18 | 17,764 | 15,497 | 1.15 |

Syscall breakdown per request (top entries): weir-evented-uring: futex 4.91, write 2.51, io_uring_enter 2.13. weir-evented-epoll: futex 5.11, write 2.55, recvfrom 1.01, sendto 1.00. weir-blocking-epoll: futex 15.16, write 2.67, epoll_wait 2.08. tokio: recvfrom 1.01, sendto 1.00, epoll_wait 0.03. uring-2t: io_uring_enter 0.17.

perf top flat symbols are in `measure.py report` output (kernel-dominated for every server; weir-blocking-epoll's top is `_copy_from_user` at 19.9%).

## Anomalies and failures

1. **weir-blocking with the io_uring device: failed in every run.** The process halts with `a device worker could not be attached` (`src/native/rt.c` `dev_me`, from `ensure()` in `src/native/rt_dev.c` after `uring_setup()` fails). strace of a 255-connection run shows 78 successful `io_uring_setup` calls, then `-1 ENOMEM` on the 79th. Each pool thread that first does device I/O gets its own ring, and rings are never released. The halt happens after about 78 rings. Failing runs halted at 64 connections too, after warm-up. Hypothesis: ring memory is charged to RLIMIT_MEMLOCK (8192 KiB here; about 78 rings at about 100 KiB fit that bound). [INFERENCE] not confirmed; the hard limit cannot be raised here. The `WEIR_DEVICE=epoll` build of the same program runs at all loads, so the row is reported as `weir-blocking-epoll`, labelled as the epoll backend. **Proposed fix (not applied; `src/` is out of scope):** one ring per process, or a bounded number of rings shared by pool threads; and no silent fallback to epoll, which needs a decision because it would hide the failure.
2. **weir-evented-uring: intermittent exit with `outcome: value 98` at launch (3 occurrences in the full runs).** 98 is `Err(e) => e` in `examples/http/evented.weir`, i.e. `op_listen` returned EADDRINUSE on the fixed port 18101. Nothing held 18101 afterwards. Cause not established. In the final run this removed one ka255 rep, so that row is the median of 2 runs. **Mitigation:** wait until the port is free before each launch.
3. **Non-keep-alive throughput is about 20k req/s for both weir backends** (uring-1t 108k, tokio 160k). Syscall count, measured with `strace -c -f` under non-keep-alive load (64 connections, 5 s, io_uring device, pinned): 27,100 connections, 539,014 futex (about 20 per connection), 209,133 io_uring_enter (about 8 per connection), 269,830 write (about 10 per connection). strace slows the server (5.4k req/s under trace), so the counts are for shape, not rate.
4. **Spread.** Throughput spread is 5-20% for most rows. Larger spreads: weir-blocking-epoll at 255 connections (99%, the thread pool's rep-to-rep variance), uring-2t non-keep-alive (18%), and the p99.9 columns of several rows. Each rep is a fresh process, so the spread is between starts, not within one.
5. **Earlier runs.** Two earlier full runs (`/tmp/bench-out`, `/tmp/bench-fix`) reused one server process across reps. Per-process state (blocking's rings and threads) carried over, and those numbers are not reported. The script now starts a fresh server per run.

## Reproduce

```
bench/http/build-weir.sh          # with make: make -C bench/http all
bench/http/run.sh -o DIR NAME@PORT=CMD ...
python3 bench/http/measure.py report DIR NAME...
```
See `README.md` for settings (`SERVER_CPUS`, `LOAD_CPUS`, `REPS`, `WARM_S`, `MEAS_S`, `CONNS`).
