# Examples

Every program here is checked and run by the test suite; each file ends with what it prints, as
`//> ` lines. Run the commands from the repository root. `weir run` checks a program and then
interprets it; it prints the program's output, then `outcome:` (how the run ended) and `trace:`
(the `event(…)` messages, in order). `weir build` makes a native binary (Linux or macOS 13+ on Intel or Apple Silicon, LLVM clang 23.1+).

An example is read as how Weir is written, so it follows docs/idioms.md.

In order, from the first program to writing your own scheduler:

| # | program | run | what to look for |
|---|---|---|---|
| 1 | `hello.weir` | `weir run examples/hello.weir` | `main` asks for `Stdout` in its row; nothing else in the program could print. Then `weir build examples/hello.weir -o hello && ./hello`. |
| 2 | `tour.weir` | `weir run examples/tour.weir` | One mechanism, six acts, each a handler choosing what the code means: configuration, an error inside a linear transaction, suspension, cleanup, allocation, and a bound the checker infers once and holds every call to. Read the trace beside the source. |
| 3 | `bugs/` | `weir check examples/bugs/01_leaked_transaction.weir` | Thirteen classic bugs, one per file, each rejected. The header names the rule and what a run with the checker off does (`weir run --unchecked <file>`): a run-time monitor's report, or for bug 11 the wrong value no monitor objects to. |
| 4 | `fallible.weir` | `weir run examples/fallible.weir` | The caller, not `push`, decides what a failed allocation means: `allocation refused` in the trace, and the pushes before it kept. |
| 5 | `fixed_buffer.weir` | `weir run examples/fixed_buffer.weir` | Allocation from a byte array the caller owns: the trace shows the one heap allocation `main` makes and none from `voices`. |
| 6 | `dlist.weir` | `weir run examples/dlist.weir` | A doubly linked list with removal, without `unsafe`: links are generation-checked handles, and a stale one is caught (`stale read caught`). |
| 7 | `stream.weir` | `weir run examples/stream.weir` | A generator, filter, map and early exit that are all handlers; swapping one changes no signature. |
| 8 | `forkjoin.weir` | `weir explore examples/forkjoin.weir` | Four tasks of a `Pool`, forked through `std::task::Scope`, write disjoint quarters of one buffer: 163 schedules at two workers, `value 1240` on each. Make two quarters overlap and it no longer checks. `forkjoin_scope.weir` forks one quarter through a helper whose row names `Fork`. |
| 9 | `audio.weir` | `weir run examples/audio.weir` | A real-time callback: `within realtime` rules out allocation, freeing and blocking, so the patch it displaces goes into a preallocated `Reclaimer` and is destroyed outside the callback. |
| 10 | `bounds.weir` | `weir run examples/bounds.weir` | Limits past `realtime`'s row: an `Alloc` admitted because the allocator supplied only halts, a callback type that limits what a closure passed for it may do (`within names only {}`), and a `within realtime` block. |
| 11 | `wc.weir` | `weir build -O examples/wc.weir -o wc && ./wc README.md` | A Unix tool: arguments, files, standard input (`./wc < README.md`), exit status. `words.weir` takes ten options, its command line a struct (`weir run examples/words.weir -- --help`). `./wc /etc/hostname` is refused: a program is given only the directory it runs in. |
| 12 | `workers.weir` | `weir run examples/workers.weir` | A pool of tasks fed by one channel and answering on another. `spawn` returns nothing; results come back through what the spawner lends. |
| 13 | `echo.weir` | `weir build -O examples/echo.weir -o echo && ./echo 7000` | A TCP echo server, one task per connection (`nc localhost 7000` in another terminal). `weir test examples/echo.weir` runs server and client in one process. |
| 14 | `http/` | `weir build -O examples/http/evented.weir -o server && ./server` | An HTTP/1.1 server on io_uring, port 8080 or the one you name (`curl -s localhost:8080/`). `blocking.weir` is the same library on a thread pool; `weir run examples/http/evented_selftest.weir` serves six clients in the interpreter. |
| 15 | `bank/` | `weir explore --stop-on-failure examples/bank/search.weir` | A deposit service in a simulated network: the search finds the two faults that apply a deposit twice (path 341) and prints the choices that replay it. `threads.weir` and `io_uring.weir` run the same service on real sockets. Tutorial lesson 25. |
| 16 | `kvstore/` | `weir explore --stop-on-failure examples/kvstore/search.weir` | A key-value store on a simulated disk: the search finds the crash that loses a committed record, in 17 paths. `threads.weir` and `io_uring.weir` run the same store on real files (in `kvstore-data/`). Tutorial lesson 26. |
| 17 | `durable/` | `weir explore --stop-on-failure examples/durable/search.weir` | A checkout workflow that survives crashes: `with Durable::<Shop> { checkout(17) }` answers each op its journal holds from the journal. The search finds the crash that charges the card twice (path 10), because the payment service ignores its idempotency key; `keyed.weir` honours it and passes all 193 histories. `threads.weir` runs it on real files: `./checkout crash; ./checkout`. Tutorial lesson 27. |
| 18 | `pkg/` | `weir run examples/pkg/shop/main.weir` | Two packages. The application's manifest caps what its dependency may do (`with { Panic }`); `pkg/README.md` shows the error when the library starts allocating. |
| 19 | `kvd.weir` | `weir run examples/kvd.weir` | Advanced: writing your own executor. A cache server on a two-worker scheduler the program defines itself, with typed errors, an LRU table behind a mutex and a linear lease. |
| 20 | `raft/` | `weir explore --stop-on-failure examples/raft/search.weir` | The flagship: a Redis-protocol store replicated by Raft (ReadIndex reads, sessions, a WAL and snapshots), about six thousand lines. The core's step function has `Alloc` alone in its row; the shell runs it on threads (`threads.weir`), io_uring (`io_uring.weir`) and in the simulated world, where the search checks the Raft invariants after every step and the clients' history for linearizability. Each `find_<bug>.weir` seeds one classic Raft bug in a scenario that exhibits it, and its header names the search that finds it (enumeration or `--sample` for the three one-fault bugs, `--grow` for the two two-fault ones) or, for Figure8 and StaleRead (four and six faults), says none yet does and gives the coins that replay it; `bench/raft/cluster.sh` starts a native cluster `redis-cli -c` talks to. docs/research/flagship.md is its report. |
| 21 | `core/` | `weir run examples/core/tour.w` | Hand-written Core W counterparts of the programs above: the explicit core language the checker judges. See `core/README.md`. |
| 22 | `ffi/sqlite/` | `weir explore examples/ffi/sqlite/sqlite.weir` | libsqlite3 as a foreign effect, in a module (`sqlite3.weir`) the program `use`s. `main` is given `Sqlite` by the root: natively the handler that calls C (`weir build -O examples/ffi/sqlite/sqlite.weir --link-lib sqlite3`), under the interpreter its model, which keeps a simulated table behind the same linear `Conn` and `Stmt` handles. A failed insert rolls its transaction back through `Tx`'s abort consumer; the model's SQLITE_BUSY answers give 12 paths. |
| 23 | `websocket.weir` | `weir run examples/websocket.weir` | Check the two header bytes of a short WebSocket text frame, then bind the four-byte masking key and unmask the payload with a lockstep loop. A subset for reading, not a protocol implementation. |

The tutorial (docs/tutorial.md, or the browser playground) teaches the language lesson by lesson;
these are the longer programs it points to.
