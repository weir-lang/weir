# bench/lua

An interpreter for Lua 5.4 in Weir, against `lua5.4`, C's own. It is here as a workload for the compiler: one loop over instructions that are enums, values that are enums in buffers, calls through closures, strings and tables, all of it ordinary Weir.

`lex` cuts a script into words, `parse` makes a tree with every name resolved, `compile` turns the tree into instructions over registers, and `vm` runs those over a `heap` that owns every object in tables of rows and collects them by mark and sweep; `library` and the modules it names are the functions Lua programs call. What it lacks is at the head of `main.weir`: coroutines, `load`, `require`, `<close>`, `_ENV`, weak tables, finalizers, files. The idea of the heap alone, for a reader, is examples/heap.weir.

```
weir build -O bench/lua/main.weir -o lua
./lua bench/lua/workloads/queens.lua
```

## Is it Lua?

`lua5.4` says so, three ways. Each prints what differs and ends in 1 if anything does that is not known, with the reason beside it in the tool.

```
weir test bench/lua/tests.weir                  scripts and what lua5.4 printed for them, some collecting at every chance
bench/lua/differential.py ./lua                 300 programs drawn from seeds (`generate.py`); --seeds 0 5000 for more
bench/lua/differential.py ./lua --eager         the same, collecting at every instruction that may
bench/lua/differential.py ./lua --mutate        sources with a token or two changed: refused by both or by neither
bench/lua/official.py ./lua                     Lua's own tests, fetched once, 14 of their files
```

`differential.py ./lua FILE...` compares a script of one's own.

## How fast?

`run.sh` builds it and runs the scripts of `workloads/`, all or those named, with both, checks that both print the same, and prints user-space cycles and instructions. `results.md` has a run and what it says of the compiler.
