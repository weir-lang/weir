# Ring results

A token goes round a ring of tasks, each sending it on through a `Channel`: one task is ready at any time, so a hop is a send, a wake, a park and a switch, and another worker has nothing to add.

## A sleeper that watches (round r16610, decisions 16960 to 16963)

AMD Ryzen 9 5950X, CPUs `12-15,28-31` (four cores, two threads each) with the rest of the host building (load about 65), Linux 7.3.8-1-cachyos, go1.27.5, clang -O2; 1,000,000 hops, medians of seven runs taken by turns. *Before* is 2e5e862288. Nanoseconds a hop:

| tasks | workers | rt.c before | rt.c | selfhost/rt before | selfhost/rt | Go |
|---|---|---|---|---|---|---|
| 2 | 1 | 113 | 112 | 85 | 87 | 127 |
| 2 | 2 | 334 | 120 | 472 | 92 | 131 |
| 2 | 4 | 720 | 123 | 757 | 99 | 133 |
| 2 | 8 | 923 | 124 | 1056 | 101 | 133 |
| 8 | 1 | 115 | 124 | 89 | 90 | 129 |
| 8 | 2 | 399 | 126 | 517 | 96 | 127 |
| 8 | 4 | 745 | 124 | 743 | 102 | 134 |
| 8 | 8 | 1099 | 120 | 1177 | 107 | 131 |
| 64 | 1 | 118 | 118 | 98 | 98 | 127 |
| 64 | 2 | 401 | 126 | 505 | 106 | 122 |
| 64 | 4 | 730 | 128 | 702 | 109 | 127 |
| 64 | 8 | 1025 | 129 | 1047 | 112 | 125 |

At eight workers a hop took 0.9 to 1.6 context switches and the program 3.2 to 4.7 CPUs; now 0.003 at most, and one CPU, as Go.

**Where it went.** A task that sends readies the receiver on its own worker's queue, and is about to wait: the worker takes the receiver next. The push woke a sleeper for it all the same, and the two raced; whichever lost slept again, one wake a hop.

**The late task.** A task that sends and then computes leaves its receiver behind it, and a sleeper has to take that one. From the send to the receiver's first instruction, eight workers, microseconds, median and 99th percentile, the middle one of three runs (Go's from an earlier run of the round, load 40):

| | rt.c before | rt.c | selfhost/rt before | selfhost/rt | Go |
|---|---|---|---|---|---|
| each message, 500 µs of computing after it | 3.3, 8.4 | 3.5, 9.2 | 3.3, 7.4 | 3.2, 8.4 | 60, 84 |
| the same beside a ring of two | 1.1, 6.1 | 3.1, 14 | 1.3, 6.5 | 3.3, 15 | 60, 85 |
| one after 2,000 quick hops | 0.8, 3.2 | 52, 103 | 0.9, 3.6 | 51, 103 | 53, 108 |

The second row was faster before because the losers of the race were awake already. The third is what the watch costs: the first late one after quick ones waits for the watcher's next look, `WATCH_NS` and the kernel's 50 µs of timer slack at most. The next two are told of at once (`LATE_PUSHES`).

**The windows**, measured on the watch's first form (rt.c, eight workers; the late column is the second row's median):

| `GRACE_NS` | ring of 64, ns | late, µs | | `WATCH_NS` | ring of 64, ns | first late one, µs (median, most) |
|---|---|---|---|---|---|---|
| 300 | 138 | 4.0 | | 50,000 | 116 | 55, 104 |
| 500 | 132 | 4.3 | | 100,000 | 115 | 63, 152 |
| 1,000 | 127 | 5.0 | | 200,000 | 121 | 200, 253 |
| 3,000 | 124 | 7.2 | | 400,000 | 115 | 200, 445 |

**What else moved.** On rt.c, medians of five to nine runs by turns:

| | before | now |
|---|---|---|
| examples/raft, one node, `Blocking`, plain reads a second | 87.4k | 88.7k |
| the same on selfhost/rt | 39.5k | 42.2k |
| evented HTTP without keep-alive, four workers, CPU a request | 22.1 µs | 22.1 µs |
| the same with keep-alive | 6.57 µs | 6.54 µs |
| `bench/pool`, 262,144 tasks on four workers, wall | 29.7 ms | 30.4 ms |
| `bench/iter/task_park`, wall | 88.0 ms | 80.8 ms |
| a sleep and five messages every 1 ms, eight workers, CPU of 2,000 | 116 ms | 120 ms |
| the same every 5 ms, 1,000 | 97 ms | 89 ms |

User instructions of the task programs are within 0.3%. Between the first commit of the mend (decision 16960) and the watch, raft's plain reads were 7 to 12% down: each worker that left with another's task woke one more. The last holder of a choice alone does so now.

**What it costs.** Tasks that message each other stay on one worker, and so do their ops: a socket or file op waits while its neighbour computes. A timer does not: an idle worker completes it 50 µs past its time (decision 16964). Of two tasks that sleep to the same moment, the first computing 2 ms, the other was over 0.5 ms late in 19% of rounds before the ring's change, 88% with it, and none now but for the host's own lateness, on io_uring; on epoll all, none and none. A sleep costs some 0.4 µs of CPU more for it on io_uring (200 tasks that only sleep, 2 ms at a time: 61 ms of CPU for 20,000 sleeps, now 70), and as much as before where the tasks compute 20 µs each.
