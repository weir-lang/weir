# HTTP comparators: tokio and liburing

> History: these numbers come from the ab runs (ab 2.3, single-threaded, saturated near 430k req/s, so they do not separate the servers). The current measurements are in `results.md`, made with oha 1.16.0 and CPU pinning.

Run on 2026-10-18 (UTC) with HEAD 45289db plus the bench/http files (uncommitted):

    bench/http/run.sh 'tokio=bench/http/tokio/target/release/server' \
                      'uring=bench/http/uring/server' \
                      'uring-2t=bench/http/uring/server -t 2'

Toolchain: gcc 16.2.1, liburing 2.15, cargo 1.101.0-nightly with tokio 1.53.1, ab 2.3 (Apache
HTTP server benchmarking tool, version 2.3). Raw output was kept in /tmp/bench-full (not
committed).

## Machine

- CPU: AMD Ryzen 9 5950X 16-Core Processor
- Cores: 16 physical, 32 hardware threads
- Online CPUs (nproc): 32
- Kernel: Linux 7.2.9-1-cachyos (x86_64)

Note: the demo spec assumes a 32-core machine. This host has 16 cores and 32 hardware threads.

## Results

ab 2.3 on 127.0.0.1, 64 concurrent connections. Latency in whole milliseconds (ab's
resolution). RSS from /proc/PID/status (VmRSS). Syscalls from `strace -c -f`, startup
subtracted, divided by ab's completed requests.

| server | req/s (-k) | p50 / p99 ms (-k) | failed (-k) | req/s | p50 / p99 ms | failed | RSS idle KiB | RSS 64 conns KiB | KiB per conn | syscalls per req (-k) | note |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| tokio | 433304 | 0 / 0 | 0 | 63032 | 1 / 1 | 0 | 3192 | 3764 | 8.9 | 4.16 |  |
| uring | 430134 | 0 / 0 | 0 | 63676 | 1 / 1 | 0 | 2024 | 2724 | 10.9 | 0.11 |  |
| uring-2t | 410277 | 0 / 0 | 0 | 62903 | 1 / 1 | 0 | 2344 | 2852 | 7.9 | 1.03 |  |

## Syscalls per request

| server | total per req | top syscalls per req |
|---|---:|---|
| tokio | 4.16 | recvfrom 1.01, sendto 1.00, epoll_wait 0.03, futex 0.01, epoll_ctl 0.01, accept4 0.01, close 0.01, write 0.00 |
| uring | 0.11 | io_uring_enter 0.05, close 0.01, brk 0.00 |
| uring-2t | 1.03 | io_uring_enter 0.51, close 0.01, mprotect 0.00, munmap 0.00, brk 0.00, read 0.00, openat 0.00, mmap 0.00 |

## Caveats

- ab is single-threaded. At these rates (over 400k req/s with keep-alive) it is the
  bottleneck, so the three keep-alive throughput numbers are not separable here.
- Latency is ab's integer milliseconds, so sub-millisecond p50/p99 shows as 0 or 1.
- The uring rows count only syscalls. Socket reads and writes happen inside `io_uring_enter`,
  so its low count does not mean less kernel work.
