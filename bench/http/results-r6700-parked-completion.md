# HTTP bench: round r6700 against its base (the native parked-completion fix, decision 6760)

`bench/http/run.sh` on 2026-11-15, on a quiet host (the run waited for a one-minute load average under 4): the `base` servers are built by weir at 15dc2bdc9 from that tree's `examples/http/`, the `master` ones at 9b5328a35, so the pair differs by the whole round, of which decision 6760 is the one change to the native device path (two `held_lock` pairs per completed op, a load and a cold branch per `resume` or `cancel` in a table-holding handler). The evented io_uring server: 19,432 → 19,650 instructions a request (+1.1%), 11,319 → 11,508 cycles (+1.7%), 793,269 → 774,307 req/s at 64 keep-alive connections (−2.4%), 781,738 → 760,949 at 255 (−2.7%), unchanged without keep-alive. The blocking server is unchanged in every column. A first run the same day beside two building streams gave 19,376 → 19,598 instructions and −4.1% and −2.8% in throughput.

## Machine

- CPU: AMD Ryzen 9 5950X 16-Core Processor, 16 cores, 32 threads (SMT on)
- Kernel: 7.3.3-1-cachyos
- Servers pinned to CPUs 8-9; load (oha, holdconns) to CPUs 10-15,26-31
- Load generator: oha 1.16.0; perf version 7.3.1-1
- Runs: 3 each, median reported; warm-up 2 s, measured 10 s

## Throughput (oha, 10 s per run, 2 s warm-up)

**keep-alive, 64 connections**

| server | req/s | p50 µs | p99 µs | p99.9 µs | aborted at deadline | runs |
|---|---:|---:|---:|---:|---:|---:|
| evented-uring-base | 793269 | 70 | 150 | 186 | 164 | 3 |
| evented-uring-master | 774307 | 73 | 154 | 190 | 177 | 3 |
| blocking-base | 522825 | 115 (spread 15%) | 431 (spread 8%) | 1128 (spread 11%) | 180 | 3 |
| blocking-master | 523085 | 115 | 423 | 1125 | 184 | 3 |

**keep-alive, 255 connections**

| server | req/s | p50 µs | p99 µs | p99.9 µs | aborted at deadline | runs |
|---|---:|---:|---:|---:|---:|---:|
| evented-uring-base | 781738 (spread 5%) | 342 (spread 12%) | 579 (spread 19%) | 716 (spread 343%) | 740 | 3 |
| evented-uring-master | 760949 (spread 7%) | 330 (spread 6%) | 545 (spread 191%) | 666 (spread 363%) | 752 | 3 |
| blocking-base | 500271 | 482 (spread 10%) | 1979 | 3171 (spread 7%) | 751 | 3 |
| blocking-master | 501499 | 474 (spread 9%) | 1960 | 3090 | 749 | 3 |

**no keep-alive, 64 connections**

| server | req/s | p50 µs | p99 µs | p99.9 µs | aborted at deadline | runs |
|---|---:|---:|---:|---:|---:|---:|
| evented-uring-base | 211281 | 222 | 2532 | 3651 | 177 | 3 |
| evented-uring-master | 210987 | 222 | 2518 | 3598 | 181 | 3 |
| blocking-base | 200776 | 264 | 969 | 1676 | 181 | 3 |
| blocking-master | 200977 | 262 | 980 (spread 7%) | 1663 (spread 6%) | 178 | 3 |

## Memory: RSS (VmRSS) before and after 64 keep-alive connections

| server | idle KiB | 64 keep-alive KiB | KiB/conn |
|---|---:|---:|---:|
| evented-uring-base | 3028 | 3464 | 6.8 |
| evented-uring-master | 3040 | 3472 | 6.8 |
| blocking-base | 6272 | 6928 | 10.2 |
| blocking-master | 6284 | 6936 | 10.2 |

## Syscalls per keep-alive request (strace -c -f, 10k requests, startup subtracted)

| server | requests | syscalls/req | top syscalls per request |
|---|---:|---:|---|
| evented-uring-base | 10000 | 1.09 | sendto 1.00, io_uring_enter 0.05, write 0.02, close 0.01 |
| evented-uring-master | 10000 | 1.13 | sendto 1.00, io_uring_enter 0.07, write 0.03, futex 0.01, close 0.01 |
| blocking-base | 10000 | 2.05 | recvfrom 1.01, sendto 1.00, futex 0.03, accept4 0.01, close 0.01 |
| blocking-master | 10000 | 2.05 | recvfrom 1.01, sendto 1.00, futex 0.03, accept4 0.01, close 0.01 |

## Instructions and cycles per request (perf stat -p, 200k keep-alive requests)

| server | requests | instructions/req | cycles/req | IPC |
|---|---:|---:|---:|---:|
| evented-uring-base | 200000 | 19432 | 11319 | 1.72 |
| evented-uring-master | 200000 | 19650 | 11508 | 1.71 |
| blocking-base | 200000 | 24093 | 18028 | 1.34 |
| blocking-master | 200000 | 24075 | 17960 | 1.34 |

## perf record top symbols (flat, 200k keep-alive requests)

**evented-uring-base**

```
     6.99%  evented-base  evented-base       [.] w.fn_serve__http.39
     3.62%  evented-base  [kernel.kallsyms]  [k] tcp_ack
     2.58%  evented-base  [kernel.kallsyms]  [k] __check_object_size
     2.46%  evented-base  evented-base       [.] weir_rt_slot_submit
     2.22%  evented-base  [kernel.kallsyms]  [k] __tcp_transmit_skb
     2.15%  evented-base  [kernel.kallsyms]  [k] tcp_recvmsg
     1.98%  evented-base  [kernel.kallsyms]  [k] _copy_to_iter
     1.95%  evented-base  [kernel.kallsyms]  [k] tcp_sendmsg_locked
```

**evented-uring-master**

```
     6.81%  evented-master  evented-master     [.] w.fn_serve__http.39
     3.54%  evented-master  [kernel.kallsyms]  [k] tcp_ack
     3.18%  evented-master  [kernel.kallsyms]  [k] _copy_to_iter
     2.48%  evented-master  [kernel.kallsyms]  [k] memset
     2.24%  evented-master  [kernel.kallsyms]  [k] __tcp_transmit_skb
     2.02%  evented-master  [kernel.kallsyms]  [k] ktime_get
     1.86%  evented-master  [kernel.kallsyms]  [k] native_sched_clock
     1.79%  evented-master  evented-master     [.] w.par.98
```

**blocking-base**

```
     5.78%  blocking-base  [kernel.kallsyms]  [k] native_queued_spin_lock_slowpath
     4.34%  blocking-base  [kernel.kallsyms]  [k] _copy_from_user
     3.97%  blocking-base  [kernel.kallsyms]  [k] switch_fpu_return
     3.34%  blocking-base  [kernel.kallsyms]  [k] entry_SYSCALL_64
     3.30%  blocking-base  blocking-base      [.] w.fn_serve__http.41
     3.10%  blocking-base  [kernel.kallsyms]  [k] _copy_to_iter
     2.99%  blocking-base  [kernel.kallsyms]  [k] __x64_sys_poll
     2.80%  blocking-base  [kernel.kallsyms]  [k] memset
```

**blocking-master**

```
     5.78%  blocking-master  blocking-master    [.] w.fn_serve__http.41
     3.66%  blocking-master  [kernel.kallsyms]  [k] memset
     3.41%  blocking-master  [kernel.kallsyms]  [k] __x64_sys_poll
     3.29%  blocking-master  [kernel.kallsyms]  [k] __rcu_read_unlock
     3.27%  blocking-master  [kernel.kallsyms]  [k] native_queued_spin_lock_slowpath
     2.95%  blocking-master  [kernel.kallsyms]  [k] entry_SYSCALL_64
     2.66%  blocking-master  [kernel.kallsyms]  [k] _raw_spin_lock_irqsave
     2.61%  blocking-master  [kernel.kallsyms]  [k] __local_bh_enable_ip
```

