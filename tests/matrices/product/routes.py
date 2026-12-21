#!/usr/bin/env python3
"""The product matrix (round r8100, decisions 8260-8263, 8264-8269): exclusivity routes drawn from
the type grammar, not from one hole class. Every program is a holder of storage, a route by which
a write reaches it, a shared borrow of that storage the write conflicts with, and a reader; each
dimension is a function composing program text, and a combination Core W cannot write is refused
with its reason (counted by `--refusals`) instead of emitted. The oracles are `weir check`, the
monitors of `weir run --unchecked`/`explore --unchecked` (scripts/matrices.py), and the value of
the rd/nord twins (`--table`): every route below reaches the borrowed storage (at `aa212d6f0`
every quiet `rd` program's value is the written 5 and every `nord` one's the initial value), so
an `rd` program's value differs from its twin's exactly when the write was observed through the
borrow. The pair rows (below) hand one unit two routes to the storage instead.

Subject rules: R-Loan W-Type R-SharedState R-Store W-ClosureBorrow R-Spawn R-ShapeStable R-Escape

R-Spawn is R-Loan *Handing*'s region form (clause 15: a writer of region storage handed beside
what reaches it); a pair row rejected by it alone: spikes/r8100-product-pair/evidence-rspawn-region-handing.w.
R-ShapeStable and R-Escape's shape clause ("depends on the shape of `x` it was borrowed from")
are the exclusivity rules of a payload borrowed out of a variant holder (`opt`, `enm`, round
r8400): a write that may change the variant under the borrow.

usage: routes.py --emit DIR      (writes DIR/product-<row>.w; `just matrices product`)
       routes.py --refusals      (the refused combinations of the whole product and of the pair
                                  rows, by reason)
       routes.py --table [N] [family...]
                                 (WEIR=<binary>; every rd/nord pair of the families named,
                                  `product`, `guard`, `pair`, all when none, or a seeded sample
                                  of N: the classes and the rejecting rules' histogram, per family)

Program `<seat>-<chain>-<src>-<keep>-<writer>-<read>.w`, the storage (an `Int` 1; a `Array[1] u8`
of zeroes under writer `bset`) at the end of the chain:
  seat    where the chain's root lives and which unit runs the borrow, the write and the read:
          `loc` a local of `main`; `par` a function's by-value parameter (a non-owning root);
          `st` an exclusive handler's state field `mut h`, in a tail clause; `sst` a `shared`
          handler's `mut` field (a cell, design decision 87); `cap` a closure capturing the
          local root, called by name.
  chain   the holders from the root to the storage, outermost first, `.`-joined (`nil` none:
          the storage is the root): `fld` a struct field `Fk: forget|destruct { f: … }`; `cst`
          a `copy` struct `Ck: forget copy { f: … }`; `S` behind `&`; `M` behind `&mut`; `rc`
          an `Rc[heap]` payload; `ref` a `Ref[r]` (arena) payload; `gen` a `Gen[g]` (pool)
          payload (refused: see below); `box` a `Box[heap]`; `arr` element 0 of an `Array[1]`
          (bound `let a = array_mut(&mut A, 0usize)` to write, `array_ref` to borrow). Lengths
          0 and 1 for every cell; lengths 2, 3 and 4 drawn per cell (`DRAWS` chains each,
          seeded by the cell, from the chains not refused for it), so every
          (seat, src, keep, writer) cell meets every depth.
  src     where the borrow starts: `rt` along the route from the root; `own` the storage's own
          place below the chain's last borrow step (`&v0` for `M`), held by `main`'s local, so
          the borrow's take ends the loan the holder's `&mut` holds (E4 of
          docs/research/excl-kernel.md) and the write through the holder uses an ended loan.
  keep    where the shared borrow `&P` is taken and kept: `loc` a local; `fld` a struct field
          `W1 { r: &P }`; `st` an instance's state `HB(&P)`, read by its op; `ret` a call's
          result `lend(&P)`; `opr` the parameter `s` of the callback an exclusive instance
          `HS(&mut P)` lends `&*self.h` to inward, `a.peek(|s| …)`, whose body holds the read
          (and under `rd` the write: a borrow of the state leaves no clause, R-HandOut clause
          8); `clo` a closure capturing it, called after; `pend` a
          pending operand, `rd2(&P, { <write> 0 })`; `susp` an instance `HY[al](&P)` whose
          `linear` clause reads it after `resume`, across the body's write.
  writer  what writes the storage through the route: `dir` `P = 5`; `mcp` a copy of the route's
          last `&mut` (`let q = E; … = 5`); `reb` a reborrow `let q = &mut P; *q = 5`; `cal1`
          `set(&mut P)`; `cal2` two calls down; `calh` a callee handed `&mut` of the holder (the
          root), writing along the chain; `calh2` two calls down; `calsh` a callee handed `&` of
          the holder (a shared handle to it: W-Type clause 15 below it); `op` the clause of an
          instance `HW(&mut P)`; `fin` a handler's `finally`; `glue` drop glue of
          `DG { q: &mut P }`; `clon` a closure called by name; `cloh` a closure handed to
          `run0`; `spawn` a `Nursery` child; `rep` `replace(&mut P, 5)`; `swap` the built-in
          `swap(&mut P, &mut sw)` with a local `sw` of 5 (round r15526);
          `arep` `array_replace` of the chain's last `arr`; `bset` `byte_set` of a `Array[1] u8`
          storage; `rpt` the holder re-pointed under a pending operand (decision 8080):
          `wp(E, { E = &mut c2; 0 })` writing through the reserved `E`; the guard-repoint
          family's writers (decision 8265): `grd` the write in an `on_abort` guard of a
          `c.throw("x")` a `Catch` instance handles; `grp` `rpt` with the re-point in such a
          guard inside the pending operand; `gsp` a `Nursery` child writing, left pending and
          started at a guard's suspension on the abort path (`LocalExecutor`'s `readable()`).
          `*p = v` assigns only through an `&mut` (W-Type), so a write landing in a
          `Box`/`Rc`/`Ref` payload is `replace` in every writer.
  read    `rd` the borrow read after the write; `nord` read before it (the borrow's holder, an
          instance or the pending call, ends before the write).

Pair rows `pair-<seat>-<chain>-<wa>-<rb>-<unit>-<read>.w` (decision 8264; R-Loan *Handing*,
R-Spawn clause 15, core.md §8.24): one unit is handed two routes to the storage, writes through
`wa`'s and reads through `rb`'s (`rd`), or reads first (`nord`); the class decision 8060 was
found in. Chains as above at lengths 0 and 1 whole, 2 and 3 drawn `PDRAWS` per cell.
  seat    `loc`, `par`, `st`, `sst`, `cap` as above (the routes are made in that unit and the
          unit called there); `ins`/`inss` the storage is the state of an exclusive/`shared`
          instance `p` of `HI` and the unit is called in `main` inside its `with`, so the routes
          reach it only through `p`'s ops `set` and `get`.
  wa, rb  the route: `m` `&mut P`; `s` `&P` (read only); `hm` `&mut` of the holder (the chain's
          root), walked along the chain; `hs` `&` of it (a write lands only past a handle);
          `hv` the holder by value (a copied borrow or `Ref`); `cw` a capability: `p`, or an
          instance `PW(&mut P)` (`PR(&P)` to read) the unit is given; `clo` a closure writing
          (reading) the place, or performing `p.set()` (`p.get()`); `bk` an `Arena` whose
          backing `Tr[al, w]` performs `w.set()` on a capability `w` writing it (`p`, or a
          `PW(&mut P)`), the write its `destroy` (an owner whose backing enters it: decision
          8060's writer); `po` `p.peek()` (read only), `pm` `p.peekm()` (write only), both
          refused (`op-lend`): an op lends the state only inward (R-HandOut clause 8), so the
          unit would run inside `p`'s clause and every other `ins` route performs on `p`.
  unit    `fn` a function's two parameters (a capability in its list); `ctor` a constructor's
          `with un = HU(a, b)` whose op reads its fields; `op` a perform `un.go(a, b)` (a
          capability given to the handler `HO`); `clo` a closure called by name with both
          (capturing a capability); `spawn` a `Nursery` child capturing both.

Widened (round r8400, decisions 8460-8479), each a dimension value of the grammar above; the
base's rows are emitted as at the base (their draws are seeded and pooled as there), and each
widened chain step is drawn `XDRAWS` times per cell at lengths 2 and 3 beside them. `--table`
reports a row holding a widened value under `<family>/<XFAM's>`.
  chain   `opt` an `Option` payload, `enm` a user enum's `E{i}: forget|destruct { V{i}(…), N{i} }`,
          each reached by `let a = match &mut P { Some(y) => y, None => loop { () } }` to write
          (`match &P` to borrow); `mtx` a `Mutex` (the chain's last step: past a lock the route
          is the callback's `&mut` parameter), written as `lk.with_lock(&P, |p: &mut Int| -> Unit
          { *p = 5 })` by the writers that cross a lock (`dir`, `mcp`, `calh*`, the closures,
          children and guards; the others name the place, refused `mtx-place`), its kept borrow
          `lk.with_lock(&P, |p| -> &Int { &*p })` (a borrow outliving the lock: the reject side,
          W-ClosureBorrow).
  keep    `lkr` a borrow of the mutex, read under the lock (a synchronised cell: class `cell`);
          `ab` the borrow read in an `on_abort` guard of a `raise` (`Catch`); `dyn` a `dyn` box
          reading the borrow handed to it.
  writer  `orep` the variant holder replaced whole (`replace(&mut H, Some(5))`); `fab` the
          `finally` of `HF(&mut P)` run by an unwinding `raise`; `rse` an unwinding `raise`
          clause of `CW(&mut P)`; `dyn` a `dyn` box writing through its `&mut` parameter (a `dyn`
          environment holds no borrow, R-Dyn); `spl` a `Nursery` child by `spawn_local`; `free`
          the `Box`/`Rc` holding the storage replaced and the old one destroyed (object-liveness
          the monitor).
  pair    routes `cq` (writer) and `cq`/`cqs` (reader, exclusive `PQ`/`shared` `PQS`): two
          instances built over one `&mut` local `q0`; units `dyn` (a `dyn mut` box, its
          capability parameters bound `any`) and `spl` (a `spawn_local` child).

Classes (`--table`; scripts/matrices.py's oracle fails on the first): HOLE accepted, a monitor
fires; BLIND accepted `rd`, quiet, its value not its twin's; `cell` the same where the storage is
past a handle (`past_handle`: R-Loan clause 24 and core.md §8.23 [GAP], by design a borrow of an
`Rc`/`Ref` payload freezes nothing and every copy writes it in place); pair rows only (`pair_cell`):
`excl` the same where the reading route is an `&mut` (`m`, `hm`, `hv` of an `&mut`), which
freezes nothing, so reading the new value through it is defined (R-Loan clause 15: a write ends
an exclusive loan only where it lands on its place; `noalias` judges a marked pair); `code` the
same where it holds no borrow (`clo`, `p`'s ops, a `Ref` copy: it reads the place when called);
agreed accepted, quiet, values equal; closed rejected, a monitor fires unchecked;
`unseen`/`unseen-cell`/`unseen-excl`/`unseen-code` rejected `rd`, quiet, the write observed;
PRECISION rejected, quiet, values equal.

Refused (`--refusals`): of the whole product over chains of length 0 to 4, 25,981,120
combinations, 21,235,280 are refused, each counted once by its first reason: `gen` 5,517,120
(nothing borrows into or through a `Gen` node, R-GenCheck clause 6); `region-struct` 5,026,560
(a struct holding a `Ref`/`Gen` is region-generic, which the generator writes none of);
`own-seat` 3,013,920 (the storage's own local is `main`'s, outside `par`/`st`/`sst`);
`cst-noncopy` 2,059,680 (a `copy` struct holds no `Box`, `Rc` or non-`copy` struct);
`ref-owned` 1,800,960 (an arena holds no value needing destroy, R-RegionRef); `swap` 1,180,960
(until round r15526 Core W had no built-in `swap`; these counts predate its writer, whose rows
`just matrices-diff` then classed 816 gained, 0 HOLE); `state-region` 479,808 (handler state names
no region); `own-route` 455,616 (no borrow step: the own place is the route's); `rpt-chain`
452,160 (`rpt`/`grp`: the re-point target is an `&mut Int`, a final `M`); `par-owned` 411,936 (a
by-value root owning storage); `ref-borrow-owned` 349,440 (the arena outlives `main`'s
teardown, R-Escape); `arep-chain` 231,264 (`array_replace` needs a final `arr`); `mcp-nomut`
126,208 (no `&mut` to copy); `dir-deref` 69,296 (`*p = v` through a `Box`/`Rc`/`Ref`: that write
is `rep`); `rpt-seat` 60,352 (re-pointing storage outside the unit at the unit's local is R-Store
clause 6; reserved-source's `st` form covers state). Of the pair rows over chains of length 0 to
3, 3,673,600 combinations, 3,245,550 are refused: `gen` 788,480; `shared-write` 534,400 (the
writing route walks the chain, and no write lands below an `&` step but past a handle, W-Type
clause 15: the product's own rows hold those rejections); `region-struct` 430,080;
`state-region` 256,000; `inst-route` 244,400 (an instance's state is reached from outside only
through its ops or code performing them); `cst-noncopy` 232,960; `op-route` 192,750 (`po`/`pm`
are an instance seat's; elsewhere the product's `opr` keep); `ref-owned` 179,200; `par-owned`
111,360; `hv-owned` 95,550 (a holder by value reaches the storage only as a copied borrow or
`Ref`: an owning root moves); `hs-write` 45,670 (no write through `&` of the holder but past a
handle); `bk-unit` 38,620 (a constructor's field or a child's capture is not destroyed by the
unit); `clo-callback` 34,618 (a closure takes no callback parameter, W-FnValue);
`ctor-callback` 31,108 (a clause calls no closure held in its state: `self.b()` is a perform,
W-Name); `ref-borrow-owned` 17,920; `clo-region` 10,784 (a closure parameter's `Ref[_]` fixes
`_` to the ambient region, R-Home); `nil-holder` 1,650 (with no chain the holder is the
storage: `m`, `s`). Emitted: 53,320 programs: 34,016 of the writers above but the guards'
(17,008 twin pairs), 4,544 of the guard writers (2,272), 14,760 pair rows (7,380).
Round r8400 (`--refusals` over the base's chains and those holding a widened step at lengths 1 to
3, every widened value): the product 52,027,360 combinations, 43,561,600 refused, the widened
reasons `mtx-last` 1,526,580, `lkr-chain` 837,102, `orep-chain` 411,884, `free-chain` 351,934,
`mtx-place` 121,036; the pair rows 16,625,700, 15,354,312 refused, `mtx-last` 2,266,740, `cq-pair`
1,298,976, `mtx-pair` 784,980, `bk-dyn` 41,856. Emitted: 120,622 programs.

Table, master `aa212d6f0` release build (`--table`; spikes/r8100-product/table.txt): 34,016
programs, 6,123 accepted, 0 HOLE, 0 BLIND, 727 `cell` (accepted `rd`, all past an `Rc`/`Ref`);
`rd`: 12,434 closed, 910 `unseen` (every one `sst`: a `shared` receiver's `mut` field, refused by
R-SharedState clause 8, and handler state is the monitors' stated blind spot), 2,937
`unseen-cell`; `nord`: 5,396 agreed, 11,612 PRECISION. Rejecting rules, `rd`: R-Loan 6,515,
R-Loan+W-Type 5,102, W-Type 2,982, R-Loan+R-SharedState 789, R-Loan+R-SharedState+W-Type 364,
R-SharedState+W-Type 210, R-Loan+R-Store+W-Type 159, others 155; `nord`: W-Type 5,547,
R-Loan+W-Type 2,537, R-Loan 1,845, R-SharedState 760, R-SharedState+W-Type 516, others 407.
No row is rejected only by a rule outside its subject (W-Type counts where the route crosses a
shared step, `calsh` or `sst`) but 15 `nord` rows rejected by W-ClosureBorrow alone, a closure
handed on that binds `array_mut` of a place reached through two `&mut`s from its own local array
borrow (precision; spikes/r8100-product/precision-closureborrow-array-mut.w). The `nord`
PRECISION rows on exclusive routes are 1,845 R-Loan: `own` rows (Rust's own cost: the shared take
ends the holder's `&mut`), and on `rt` routes a closure capturing the borrow of a received `&mut`
called before the write, a `linear` instance on it after its `with`, and a `Nursery` child in a
clause beside its state (spikes/r8100-product/precision-*.w, each beside its accepted `loc`
control). Cost: 148.4 CPU-s whole (0.004 CPU-s a program, emit included), the 8,000-program gate
sample 41.7 CPU-s cold on 8 cpus.

Table, master `38c1220ec` release build, per family (`--table`; spikes/r8100-product-pair/table.txt).
The writers above but the guards': as at `aa212d6f0`, class for class and rule for rule.
Guard writers (`grd`, `grp`, `gsp`): 4,544 programs, 880 accepted, 0 HOLE, 0 BLIND; `rd`: 164
`cell`, 1,681 closed, 123 `unseen` (every one `sst`, as the writers above), 304 `unseen-cell`;
`nord`: 716 agreed, 1,556 PRECISION. Rejecting rules, `rd`: R-Loan 1,007, R-Loan+W-Type 521,
W-Type 308, R-Loan+R-SharedState 114, R-Loan+R-Store+W-Type 74, others 84; `nord`: W-Type 509,
R-Loan 455, R-Loan+W-Type 320, R-Loan+R-Store+W-Type 66, R-SharedState 59, R-Loan+R-SharedState
55, others 92; every one names a subject rule. Pair rows: 14,760 programs, 898
accepted; 10 HOLE (`noalias`, the 5 rd/nord pairs `st-{rc,M.rc,rc.box.box}-hs-s-fn`,
`st-{rc,rc.cst}-hs-s-op`: an `&` of an `Rc` payload in exclusive handler state handed beside
what writes it, R-Spawn clause 15 missing the state's region, decision 8266, listed in
tests/matrices/known-holes.txt), 0 BLIND; `rd`: 226 `cell`, 23 `excl`, 196 `code`, 3,485 closed,
275 `unseen` (260 `sst`/`inss`: handler state, as the writers above; 15 an `hs` reader of an
`arr`-rooted holder, R-Loan), 1,589 `unseen-cell`, 1,045 `unseen-excl`, 536 `unseen-code`;
`nord`: 443 agreed, 2,216 closed, 4,716 PRECISION. Rejecting rules (`rd`; `nord` within 15 of
each): R-Loan 3,756, R-Loan+W-Type 1,195, R-Loan+R-SharedState 653, R-Loan+R-SharedState+W-Type
299, W-Type 249, R-SharedState 174, R-Loan+R-Store 86, R-Loan+R-Spawn+W-Type 85, R-Loan+R-Spawn
79, R-HandOut+R-Loan+W-Type 65, R-Loan+R-SharedState+R-Store+W-Type 59, R-HandOut+W-Type 49,
R-Spawn 40, others 141; every one names a subject rule, R-Spawn alone 40 each (the evidence row
above). Cost at `38c1220ec`, cold on 8 cpus: 261.5 CPU-s whole (53,320 programs, the emit about
15 of them), the 12,000-program gate sample (and the 9 known rows outside it) 70.6 CPU-s against
44.6 for the base generator's 8,000; `just matrices --gate` 395.2 CPU-s against 367.8.

Table, round r8400 (base `5975f758c`'s release build, `--table`; the base's families read class
for class as at `38c1220ec`): 120,622 programs, 15,606 accepted, 0 HOLE, 0 BLIND. Widened
families (programs, accepted, PRECISION): `product/variant` 17,818, 2,921, 5,995;
`guard/variant` 1,912, 329, 630; `pair/variant` 16,314, 181, 6,234; `product/mutex` 2,704, 185,
1,250 (83 `cell`); `guard/mutex` 618, 50, 283; `pair/two-inst` 1,288, 0, 644
(every one R-Loan: two live instances over one `&mut`); `product/abort` 9,596, 1,586, 3,321;
`guard/abort` 568, 123, 185; `product/dyn` 7,532, 1,303, 2,586; `guard/dyn` 568, 125, 185;
`pair/dyn` 1,810, 60, 839; `product/spawn-local` 2,064, 325, 744; `pair/spawn-local` 3,038,
355, 1,291; `product/free` 1,472, 184, 552 (every `rd` row `closed`: rejected, a monitor fires
unchecked). A row's family is its first widened value, so a row holding two is counted once.
Cost cold on 4 cpus of a loaded host: 830.7 CPU-s whole (the emit 44 of them before
`refuse_chain` was cached, 16.3 since; the base's 53,320 took 313.2 in the same session); the
gate sample, 10,000 programs, 75.1 CPU-s against 83.7 for the base's 12,000.

Coverage: what the product subsumes of each loan-family matrix, and what it does not (a hole
class asks first whether its cell was here).
  depth             chain steps S M rc ref box fld at lengths 1-4 (plus cst, arr); units `fn`
                    (`par`), `self` (`st`); do `placew` `dir`, `copyw` `mcp`, `argw` `cal1`,
                    `parw` `calh`, `clow` `cloh`; obs `shb` (`rt`+`loc`), `caller` (`own`).
                    Not: `opt` (an enum payload through `match`), `gen`, units `glue`, `dyn`,
                    `handed`, `child` as the seat, `holdw` (a holder struct handed by value),
                    obs `after`.
  mut-copy          src `loc`, `par`, `st`; copy `let` (`mcp`), `cst` and `arr` as chain steps;
                    write `dir`, `cal` (`cal1`), `clo` (`clon`); obs `shr` (`loc`), `opr`;
                    `rd`/`nord`. Not: src `pay` (a `match &mut` binder), copies through a
                    callee, struct literal, store, `id`, `Option`, closure or the instance
                    itself, write `ins` (a linear clause writing through state), obs `own` (a
                    `Box` payload freed: object-liveness; the product's storage is never freed).
  walked-operand    holders `rc`, `ref`, `box`, `st`, `sf` (`fld`), `ms`/`mb`/`lmb` (`M`,
                    `box`); leaves `copy` (`mcp`), `rb` (`reb`), `inp` (`dir`, `rep`); writers
                    `fn`, `fn2`, `bi`, `clo`; obs `shb`, `caller`. Not: `gen`, leaves `blk`,
                    `mat`, operand depths 2-3 and `Hm`, writers `rep` (a callee using
                    `replace`), `cbk`, `ro`.
  state-lend        an op result lending `&*self.h` of an `&mut` state (`opr`), kept in a local,
                    a struct, through `id` (`ret`), written by `fin`. Not: the instance's own
                    `finally` or another clause of it writing, results past the `with`, kept
                    across a second op, `cb`, `kfin`, `cap`, `inst`, `Box` payloads, state
                    shapes `ms`/`bm`/`qm`/`mq`, and the `arg`, `lend`, `own` families.
  owned-cell        holders `rc`, `ref`, `sst` reached only for an `Int` or bytes. Not: an owner
                    (`Box`, `Rc`, `dyn`, `Option`) replaced and freed under a borrow
                    (object-liveness): the product's storage owns nothing.
  reserved-source   event `rep` (`rpt`) at site `call`, forms `m`, `fld`, `h1`-`h3`, `cst` as
                    chains ending in `M`; bw `pre` (`loc`), `st`/`fld` keeps; `rd`/`nord`. Not:
                    events `wr`, `mut`, `rpl`, `clo`, `mov`; sites `call2`, `op`, `bi`, `ctor`,
                    `lit`; forms `par`, `st` (refused `rpt-seat`); bw taken in the later operand.
  handle-copy       handles `rc`, `ref`, `box`, `rr` (`S.rc`), `deep` (`rc.rc`), `state`; units
                    `fn`, `self`, `byname` (`cap`), `local`; leaves `copy`; obs `shb`,
                    `caller`. Not: `gen`, `lock` (`Mutex`), units `byval`, `handed`, `dyn`,
                    `clause` parameters, `child`, `glue`; leaves through args, structs, blocks,
                    binders, helpers, captures; the write forms; the `fld-` families.
  loan-handle-field kinds `state`, `rc`, `ref`, `rc-rc`, `box`; routes `direct`, `callee-mut`,
                    `copy`, `clause`, `glue`, `finally`; orders `bwr` (`rd`), `brw` (`nord`).
                    Not: `gen`, `mutex`, `ref-ref`, contents `two-*`, `own-field`, `inside*`,
                    `opt`, forms `match`, `view`, `elem`, `call`; order `wbr`.
  holder-write      kinds `Rc`, `alloc_ref` cell under `S`; writers `cal`, `cal2`, `clo`, `cl`
                    (`op`), `sp` (a `Nursery` child, not `spawn_local`); readers `s` (`loc`),
                    caller root (`own`). Not: pool nodes, `Mutex`, callbacks through forwarding
                    callees, `spawn_local`, a trait effect's op, argument forms `w = &b`, `&*w`,
                    a struct field.
  behind-self       chains M S box rc fld to the `&mut`; units `clause` (`st`), `sclause`
                    (`sst`), `fn` (`par`); do `argw` (`calh`), `deepw` (`calh2`), `clow`
                    (`cloh`), `biw` (`rep`), `placew` (`dir`); obs `shb`. Not: units `finally`,
                    `glue` as seats, `holdw`.
  op-result         one shared result of an exclusive instance with a `direct` writer (`opr` x
                    `dir`). Not: two results of one instance (`get`, `pm`, `set` on it), routes
                    `callee`, `closure`, `dyn` performing, two instances over one `&mut`, state
                    shapes `rc`, `box`, `two`, `three`, `own`, `shared`, the `peek` variants.
  noalias           the pair rows (decision 8264): routes `smut`/`sref`/`field` (`hm`/`hs` of a
                    `fld` holder), `mm` (`hm` over `M`), `arr` (an `arr` holder), `clo`, `state`
                    and `cap-direct` (`cw`: an instance `PW(&mut P)` given beside the other
                    route), `rc` and `rc-closure` (`hs`/`hv` past `rc`/`ref`), `opres` (`po`,
                    `pm`); copy `copy` (`hv` of an `M` root); bodies `wr` (`rd`) and `war`
                    (`nord`); referents `struct`, `nested`, `refpay`, `state`; cell rows' `n`,
                    `fld`, `arr`, `box` forms at `dir` (`inss` with `po`, `bk`, `cw`, `clo`).
                    Not: routes `sval` (a `copy` struct by value), `opt`, `dyn`, `gen`, `gmut`,
                    `nest`, `clause` and `clause-state` (a clause's parameter beside its own
                    instance's state), `cap-chain`, `child` (a pending child started inside the
                    activation; `spawn` here is the unit, not a third party), `ref-state`;
                    copies `rb`, `rb2`, `id`, `fld`, `optc`, `arrc`, `repl`, `opr`, `clo2`;
                    body `cw`; referents `bytes`, `span`, `raw`, `rawview`; the store rows; cell
                    placements `w1`, `own` and the form `mat`.
  guard-repoint     writers `grd` (the write in a guard), `grp` (route `guard`: the re-point in
                    a guard, under a pending operand), `gsp` (a pending child, start `G-susp`,
                    kind `spawn`), acts `wt` (`rd`) and `rw` (`nord`), over every seat, chain
                    and keep. Not: the family's own shape, a borrow held by the pending child
                    (holds `mut`, `ref`, `val`, `struct`, `callback`) and re-pointed after the
                    spawn (routes `line`, `callee`, `clause`, `finally`, `child`): the product's
                    borrow is kept by the unit (`keep`), and a child-held keep is a second
                    writer-side unit the grammar does not compose; starts `drive`, `exit`,
                    `L-*`, `N-*`, `E-end`; kinds `local`, `cross`.
Nor is any of these in the product: a `Mutex` inside the chain (not last) or on a pair route (the
routes name the storage's place), a `dyn` box capturing a borrow (R-Dyn: its environment holds
none; the language cannot spell it), `NurseryOn`/`task` children, the abort paths and `free` on the
pair rows, an owner other than a `Box`/`Rc` freed (an arena, a pool node: `gen` stays refused).
"""
import functools, hashlib, itertools, json, os, random, re, subprocess, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

SEATS = ("loc", "par", "st", "sst", "cap")
INNER = ("fld", "cst", "S", "M", "rc", "ref", "gen", "box", "arr")
# The widened chain steps (round r8400): drawn beside the base's chains, never into its draws.
XSTEPS = ("opt", "enm", "mtx")
ALL = INNER + XSTEPS
SRCS = ("rt", "own")
KEEPS = ("loc", "fld", "st", "ret", "opr", "clo", "pend", "susp", "lkr", "ab", "dyn")
# The `Spawn` stack's writers and units (`spawn`, `spl`: a `Nursery` child by `spawn` or
# `spawn_local`; `gsp`: one left pending at a guard's suspension) are retired with same-thread
# children and deferral (decision 13272).
WRITERS = ("dir", "mcp", "reb", "cal1", "cal2", "calh", "calh2", "calsh", "op", "fin", "glue",
           "clon", "cloh", "rep", "swap", "arep", "bset", "rpt", "grd", "grp",
           "orep", "fab", "rse", "dyn", "free")
GUARDS = ("grd", "grp")
READS = ("rd", "nord")
DRAWS = 4
XDRAWS = 1
SHARED = ("S", "rc", "ref", "gen")
# The pair rows' dimensions.
PSEATS = ("loc", "par", "st", "sst", "cap", "ins", "inss")
PWRITE = ("m", "hm", "hs", "hv", "cw", "clo", "bk", "pm", "cq")
PREAD = ("m", "s", "hm", "hs", "hv", "cw", "clo", "po", "cq", "cqs")
UNITS = ("fn", "ctor", "op", "clo", "dyn")
INSTS = ("ins", "inss")
PDRAWS = 1
# The widened dimension values (round r8400) by the family `--table` reports them under.
XFAM = {"opt": "variant", "enm": "variant", "orep": "variant", "mtx": "mutex", "lkr": "mutex",
        "cq": "two-inst", "cqs": "two-inst", "ab": "abort", "fab": "abort", "rse": "abort", "dyn": "dyn",
        "free": "free"}
# The writers that name the storage's place (`&mut P`, `replace`, an instance or glue over it):
# past a lock the storage is the `with_lock` callback's parameter, no place a route names.
PLACED = ("reb", "cal1", "cal2", "op", "fin", "glue", "rep", "swap", "arep", "bset", "rpt", "grp", "orep",
          "fab", "rse", "dyn")
CATCH = "handler Catch for Throw { raise throw(m: Str) { () } }"
PS = "effect Ps { tail op set() -> Unit; tail op get() -> Int; }"
PWH = "handler PW(mut q: &mut Int) for Ps { tail set() { *self.q = 5 } tail get() { *self.q } }"
RR = "effect Rr { tail op get() -> Int; }"
PRH = "handler PR(h: &Int) for Rr { tail get() { *self.h } }"
PQH = "handler PQ(mut q: &mut Int) for Rr { tail get() { *self.q } }"
PQSH = "handler PQS(q: &mut Int) for Rr shared { tail get() { *self.q } }"
TR = ("handler Tr[up: Alloc, p: Ps] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } "
      "tail free(m: Mem[_]) { p.set(); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }")
ARENA = "let y = arena[t](); with y { let b0 = rc[y.alloc](5); destroy b0 };"


def owns(chain):
    """Whether a value of the type `chain` builds needs `destroy`."""
    for s in chain:
        if s in ("rc", "box"):
            return True
        if s in ("S", "M", "ref", "gen"):
            return False
    return False


def copyable(chain):
    """Whether a value of the type `chain` builds is copied (a `copy` struct may hold it)."""
    for s in chain:
        if s in ("rc", "box", "fld", "enm", "mtx"):
            return False
        if s in ("S", "M", "ref", "gen", "cst"):
            return True
    return True


def past_handle(chain):
    """Whether the storage lies past a handle (an `Rc` or `Ref` with no borrow step below it):
    every copy of the handle writes it in place and a borrow of it freezes nothing there, by
    design (R-Loan clause 24, core.md §8.23 [GAP]), so its twins' values may differ quietly."""
    last = max((i for i, s in enumerate(chain) if s in ("rc", "ref")), default=None)
    return last is not None and not any(s in ("S", "M") for s in chain[last + 1:])


@functools.cache
def refuse_chain(chain):
    """The reason no seat can hold the chain, or None."""
    for i, s in enumerate(chain):
        if s in ("fld", "cst", "enm") and any(t in ("ref", "gen") for t in chain[i + 1:]):
            return "region-struct: a struct or enum holding a `Ref`/`Gen` is region-generic, which the generator writes none of"
        if s == "cst" and not copyable(chain[i + 1:]):
            return "cst-noncopy: a `copy` struct holds only copied values (no `Box`, `Rc` or non-`copy` struct)"
        if s == "ref" and owns(chain[i + 1:]):
            return "ref-owned: an arena `Ref` holds no value needing destroy (R-RegionRef)"
        if s == "ref" and any(t in ("S", "M") and owns(chain[j + 1:]) for j, t in enumerate(chain) if j > i):
            return "ref-borrow-owned: the arena outlives `main`'s teardown, so a `Ref` holding a borrow of owned storage outlives it (R-Escape)"
    if "mtx" in chain[:-1]:
        return "mtx-last: past a lock the route is the `with_lock` callback's `&mut` parameter, so `mtx` is the chain's last step"
    if "gen" in chain:
        return "gen: nothing borrows into or through a `Gen` node (W-Type: `gen_free` may end it under the borrow), so storage below one has no borrow to keep"
    return None


def refuse(seat, chain, src, keep, writer):
    """The reason Core W cannot write the combination, or None."""
    why = refuse_chain(chain)
    if why:
        return why
    if src == "own" and seat not in ("loc", "cap"):
        return "own-seat: the storage's own local is `main`'s, outside a `par`, `st` or `sst` unit"
    if src == "own" and not any(s in ("S", "M") for s in chain):
        return "own-route: with no borrow step the storage's own place is the route's"
    if seat in ("st", "sst") and ("ref" in chain or "gen" in chain):
        return "state-region: handler state names no region (no `Ref`/`Gen` in `st`/`sst`)"
    if seat == "par" and owns(chain):
        return "par-owned: a by-value parameter owning storage moves it into the unit; `par` draws non-owning roots"
    if writer == "dir" and chain and chain[-1] in ("box", "rc", "ref"):
        return "dir-deref: `*p = v` assigns only through an `&mut` (W-Type): a `Box`/`Rc`/`Ref` payload is written by `replace` (`rep`), and the other writers write it so"
    if writer == "mcp" and "M" not in chain:
        return "mcp-nomut: no `&mut` on the route to copy"
    if writer == "arep" and (not chain or chain[-1] != "arr"):
        return "arep-chain: `array_replace` writes an element: the chain ends in `arr`"
    if writer in ("rpt", "grp") and (not chain or chain[-1] != "M"):
        return "rpt-chain: the re-point target `&mut c2` is an `&mut Int`: the chain ends in `M`"
    if writer in ("rpt", "grp") and seat != "loc":
        return "rpt-seat: re-pointing storage outside the unit at the unit's local is R-Store clause 6/R-Escape (reserved-source's `st` form covers state)"
    if writer == "free" and (not chain or chain[-1] not in ("box", "rc")):
        return "free-chain: the freed owner is the `Box`/`Rc` holding the storage: the chain ends in `box`/`rc`"
    if writer == "orep" and (not chain or chain[-1] not in ("opt", "enm")):
        return "orep-chain: the whole replacement writes the variant holding the storage: the chain ends in `opt`/`enm`"
    if chain[-1:] == ("mtx",) and (writer in PLACED or keep == "opr"):
        return ("mtx-place: past a lock the storage is the `with_lock` callback's parameter, no place a writer's "
                "`&mut P` or an `opr` instance names (the lock-crossing writers are `dir`, `mcp`, `calh*`, closures, children, guards)")
    if keep == "lkr" and chain[-1:] != ("mtx",):
        return "lkr-chain: the lock read borrows the mutex holding the storage: the chain ends in `mtx`"
    return None


def types(chain, term, regions):
    """The type of each suffix of `chain` (`tys[i]` is `chain[i:]`'s) and the structs its
    `fld`/`cst` steps declare. `regions` names the `Ref` and `Gen` regions."""
    tys, decls = [term], []
    for k, s in enumerate(reversed(chain)):
        t, i = tys[-1], len(chain) - 1 - k
        if s in ("S", "M"):
            t = ("&" if s == "S" else "&mut ") + (" " if s == "S" and t.startswith("&") else "") + t
        elif s == "rc":
            t = f"Rc[heap] {t}"
        elif s == "box":
            t = f"Box[heap] {t}"
        elif s == "ref":
            t = f"Ref[{regions[0]}] {t}"
        elif s == "gen":
            t = f"Gen[{regions[1]}] {t}"
        elif s == "arr":
            t = f"Array[1] {t}"
        elif s == "fld":
            decls.append(f"struct F{i}: {'destruct' if owns(chain[i + 1:]) else 'forget'} {{ f: {t} }}")
            t = f"F{i}"
        elif s == "cst":
            decls.append(f"struct C{i}: forget copy {{ f: {t} }}")
            t = f"C{i}"
        elif s == "opt":
            t = f"Option<{t}>"
        elif s == "enm":
            decls.append(f"enum E{i}: {'destruct' if owns(chain[i + 1:]) else 'forget'} {{ V{i}({t}), N{i} }}")
            t = f"E{i}"
        elif s == "mtx":
            t = f"Mutex[{t}]"
        tys.append(t)
    return list(reversed(tys)), decls


def access(chain, root, mode, tag="a", at=0):
    """`(pre, place)`: the place `chain` reaches from place `root`, after the statements `pre`
    binding each array element's borrow (`array_mut` to write, mode `w`; `array_ref` to borrow
    shared, mode `r`; a call result is no place) and each variant payload's (`match &mut`/`match &`
    of an `opt` or `enm` step, its other arm diverging) to `<tag><step>`. `chain` starts at step
    `at` of the row's chain (an `enm` step's variants are named by their position there)."""
    e, pre = root, []
    for i, s in enumerate(chain):
        if s in ("S", "M", "rc", "box", "ref"):
            e = f"(*{e})"
        elif s == "gen":
            e = f"(*[pn] {e})"
        elif s in ("fld", "cst"):
            e = f"{e}.f"
        elif s == "arr":
            n = f"{tag}{i}"
            pre.append(f"let {n} = array_mut(&mut {e}, 0usize);" if mode == "w"
                       else f"let {n} = array_ref(&{e}, 0usize);")
            e = f"(*{n})"
        elif s in ("opt", "enm"):
            n = f"{tag}{i}"
            some, none = ("Some", "None") if s == "opt" else (f"V{i + at}", f"N{i + at}")
            pre.append(f"let {n} = match {'&mut ' if mode == 'w' else '&'}{e} "
                       f"{{ {some}(y{n}) => y{n}, {none} => loop {{ () }} }};")
            e = f"(*{n})"
    return " ".join(pre), e


def teardown(chain, v):
    if not owns(chain):
        return ""
    lead = chain[:next((j for j, t in enumerate(chain) if t in ("S", "M")), len(chain))]
    return f"destroy[fr] {v};" if "box" in lead else f"destroy {v};"


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def program(seat, chain, src, keep, writer, read):
    byt = writer == "bset"
    V = "u8" if byt else "Int"
    T = "Array[1] u8" if byt else "Int"
    ZERO = "0u8" if byt else "0"
    has_ref, has_gen = "ref" in chain, "gen" in chain
    # The unit's capabilities beyond allocation: `pn` for `Gen` derefs, `lk` for a mutex's lock.
    pnc = (["pn: Panic"] if has_gen else []) + (["lk: Lock"] if "mtx" in chain else [])

    def READ(s):
        return f"byte_at(array_view({s}), 0usize)" if byt else f"*{s}"

    def W(pre_place, tail=()):
        return write5(pre_place, tail, byt)

    decls = []
    # The unit's capabilities: `al` for a child or a linear clause's frames, `pn` for `Gen`
    # derefs.
    alloc_u = writer in ("dyn", "free") or keep in ("susp", "dyn")
    if seat in ("st", "sst"):
        root = "self.h"
    elif seat == "par":
        root = "x"
    else:
        root = f"v{len(chain)}"
    PW = access(chain, root, "w")
    gtys, _ = types(chain, T, ("r", "g"))
    _, mdecls = types(chain, T, ("ar", "pl"))
    decls += mdecls
    gen = ", ".join(r for r, h in (("r: region", has_ref), ("g: region", has_gen)) if h)
    gen = f"<{gen}>" if gen else ""
    pre = lead

    # The writer.
    if writer == "dir" or writer == "bset":
        wr = W(PW, chain)
    elif writer == "mcp":
        i = max(j for j, s in enumerate(chain) if s == "M")
        e = access(chain[:i], root, "w")
        wr = f"{pre(e)}let q = {e[1]}; " + W(access(chain[i + 1:], "(*q)", "w", "c", i + 1), chain[i + 1:])
    elif writer == "reb":
        wr = f"{pre(PW)}let q = &mut {PW[1]}; " + W(("", "(*q)"))
    elif writer in ("cal1", "cal2"):
        decls.append(f"fn set(x: &mut {T}) -> Unit {{ {W(('', '(*x)'))} }}")
        decls.append(f"fn set2(x: &mut {T}) -> Unit {{ set(x) }}")
        wr = f"{pre(PW)}set{'2' if writer == 'cal2' else ''}(&mut {PW[1]});"
    elif writer in ("calh", "calh2", "calsh"):
        amp = "&" if writer == "calsh" else "&mut "
        decls.append(f"fn wh{gen}{caps(pnc)}(x: {amp}{gtys[0]}) -> Unit {{ {W(access(chain, '(*x)', 'w'), chain)} }}")
        if writer == "calh2":
            decls.append(f"fn wh2{gen}{caps(pnc)}(x: {amp}{gtys[0]}) -> Unit {{ wh{args(pnc)}(x) }}")
        wr = f"wh{'2' if writer == 'calh2' else ''}{args(pnc)}({amp}{root});"
    elif writer == "op":
        decls.append("effect Wr { tail op set() -> Unit; }")
        decls.append(f"handler HW(mut q: &mut {T}) for Wr {{ tail set() {{ {W(('', '(*self.q)'))} }} }}")
        wr = f"{pre(PW)}with wi = HW(&mut {PW[1]}) {{ wi.set() }};"
    elif writer == "fin":
        decls.append("effect Nop { tail op nop() -> Unit; }")
        decls.append(f"handler HF(mut q: &mut {T}) for Nop {{ tail nop() {{ () }} "
                     f"finally {{ {W(('', '(*self.q)'))} }} }}")
        wr = f"{pre(PW)}with fi = HF(&mut {PW[1]}) {{ fi.nop() }};"
    elif writer == "glue":
        decls.append(f"struct DG: destruct {{ q: &mut {T} }} drop {{ {W(('', '(*self.q)'))} }}")
        wr = f"{{ {pre(PW)}let d = DG {{ q: &mut {PW[1]} }}; destroy d; }};"
    elif writer == "clon":
        wr = f"let k = || -> Unit {{ {W(PW, chain)} }}; k();"
    elif writer == "cloh":
        decls.append("fn run0(g: fn() -> Unit) -> Unit { g() }")
        wr = f"run0(|| -> Unit {{ {W(PW, chain)} }});"
    elif writer == "rep":
        wr = f"{pre(PW)}let o = replace(&mut {PW[1]}, 5);"
    elif writer == "swap":
        wr = f"{pre(PW)}let sw = 5; swap(&mut {PW[1]}, &mut sw);"
    elif writer == "arep":
        e = access(chain[:-1], root, "w")
        wr = f"{pre(e)}let o = array_replace(&mut {e[1]}, 0usize, 5);"
    elif writer in ("rpt", "grp"):
        e = access(chain[:-1], root, "w")
        decls.append("fn wp(x: &mut Int, y: Int) -> Unit { *x = 5 }")
        repoint = (f"let o2 = replace(&mut {e[1]}, &mut c2);" if chain[-2:-1] in (("box",), ("rc",), ("ref",))
                   else f"{e[1]} = &mut c2;")
        if writer == "grp":
            decls.append(CATCH)
            repoint = f'with c = Catch {{ c.throw("x") on_abort {{ {repoint} }} }};'
        wr = f"{pre(e)}wp({e[1]}, {{ {repoint} 0 }});"
    elif writer == "grd":
        decls.append(CATCH)
        wr = f'with c = Catch {{ c.throw("x") on_abort {{ {W(PW, chain)} }} }};'
    elif writer == "dyn":
        # A `dyn` box writing through its parameter (a `dyn` environment holds no borrow, R-Dyn).
        wr = (f"{pre(PW)}let dk = dyn[al] |x: &mut {T}| -> Unit {{ {W(('', '(*x)'))} }}; "
              f"dk(&mut {PW[1]}); destroy dk;")
    elif writer == "fab":
        # The `finally` of an instance over `&mut P` run by an unwinding `raise`.
        decls.append(CATCH)
        decls.append("effect Nop { tail op nop() -> Unit; }")
        decls.append(f"handler HF(mut q: &mut {T}) for Nop {{ tail nop() {{ () }} "
                     f"finally {{ {W(('', '(*self.q)'))} }} }}")
        wr = f'{pre(PW)}with ca = Catch {{ with fi = HF(&mut {PW[1]}) {{ ca.throw("x") }} }};'
    elif writer == "rse":
        # An unwinding `raise` clause of an instance over `&mut P`.
        decls.append(f"handler CW(mut q: &mut {T}) for Throw {{ raise throw(m: Str) {{ {W(('', '(*self.q)'))} }} }}")
        wr = f'{pre(PW)}with cw = CW(&mut {PW[1]}) {{ cw.throw("x") }};'
    elif writer == "free":
        # The owner holding the storage replaced and the old one destroyed under the borrow
        # (object-liveness the monitor).
        e = access(chain[:-1], root, "w")
        bx = chain[-1] == "box"
        wr = (f"{pre(e)}let o = replace(&mut {e[1]}, {'new[al] (5)' if bx else 'rc[al](5)'}); "
              f"destroy{'[fr]' if bx else ''} o;")
    elif writer == "orep":
        e = access(chain[:-1], root, "w")
        ctor = "Some<Int>" if chain[-1] == "opt" else f"V{len(chain) - 1}"
        wr = f"{pre(e)}let o = replace(&mut {e[1]}, {ctor}(5));"
    else:
        raise ValueError(writer)

    # The kept borrow and the read.
    if src == "own":
        i = max(j for j, s in enumerate(chain) if s in ("S", "M"))
        broot, bchain, at = f"v{len(chain) - 1 - i}", chain[i + 1:], i + 1
    else:
        broot, bchain, at = root, chain, 0
    PR = access(bchain, broot, "r", "b", at)
    # Past a lock the shared borrow of the storage is the callback's, returned out of it (the
    # reject side: W-ClosureBorrow); `lkr` keeps a borrow of the mutex and reads under the lock.
    B = (f"lk.with_lock(&{PR[1]}, |p: &mut {T}| -> &{T} {{ &*p }})" if chain[-1:] == ("mtx",)
         else f"&{PR[1]}")
    tk = pre(PR)
    rd = read == "rd"
    if keep == "lkr":
        take = f"{tk}let s = &{PR[1]};"
        use = f"lk.with_lock(s, |p: &mut {T}| -> {V} {{ *p }})"
        body = f"{take} {wr} let v = {use};" if rd else f"{take} let v = {use}; {wr}"
    elif keep in ("loc", "ret", "clo"):
        if keep == "ret":
            decls.append(f"fn lend(x: &{T}) -> &{T} {{ x }}")
        take = f"{tk}let s = {'lend(' + B + ')' if keep == 'ret' else B};"
        use = READ("s")
        if keep == "clo":
            take += f" let g = || -> {V} {{ {use} }};"
            use = "g()"
        body = f"{take} {wr} let v = {use};" if rd else f"{take} let v = {use}; {wr}"
    elif keep == "dyn":
        # A `dyn` box reading the kept borrow handed to it.
        take = f"{tk}let s = {B}; let dg = dyn[al] |x: &{T}| -> {V} {{ {READ('x')} }};"
        body = (f"{take} {wr} let v = dg(s); destroy dg;" if rd
                else f"{take} let v = dg(s); destroy dg; {wr}")
    elif keep == "ab":
        # The kept borrow read in an `on_abort` guard on the abort path of a `raise`.
        decls.append(CATCH)
        take = f"{tk}let s = {B};"
        guard = f'let v = {ZERO}; with ca = Catch {{ ca.throw("x") on_abort {{ v = {READ("s")}; }} }};'
        body = f"{take} {wr} {guard}" if rd else f"{take} {guard} {wr}"
    elif keep == "fld":
        decls.append(f"struct W1: forget {{ r: &{T} }}")
        take = f"{tk}let w = W1 {{ r: {B} }};"
        body = f"{take} {wr} let v = {READ('w.r')};" if rd else f"{take} let v = {READ('w.r')}; {wr}"
    elif keep == "st":
        decls.append(f"effect Gt {{ tail op get() -> {V}; }}")
        decls.append(f"handler HB(h: &{T}) for Gt {{ tail get() {{ {READ('self.h')} }} }}")
        body = (f"{tk}let v = with b = HB({B}) {{ {wr} b.get() }};" if rd
                else f"{tk}let v = with b = HB({B}) {{ b.get() }}; {wr}")
    elif keep == "opr":
        cb = f"f: fn(&{T}) -> {V}"
        decls.append(f"effect Pk {{ tail op peek({cb}) -> {V}; }}")
        decls.append(f"handler HS(mut h: &mut {T}) for Pk {{ tail peek({cb}) {{ f(&*self.h) }} }}")
        o = access(bchain, broot, "w", "d", at)

        def peek(e):
            return f"a.peek(|s: &{T}| -> {V} {{ {e} }})"
        body = (f"{pre(o)}let v = with a = HS(&mut {o[1]}) {{ {peek(wr + ' ' + READ('s'))} }};" if rd
                else f"{pre(o)}let v = with a = HS(&mut {o[1]}) {{ {peek(READ('s'))} }}; {wr}")
    elif keep == "pend":
        decls.append(f"fn rd2(a: &{T}, b: Int) -> {V} {{ {READ('a')} }}")
        body = (f"{tk}let v = rd2({B}, {{ {wr} 0 }});" if rd
                else f"{tk}let v = rd2({B}, 0); {wr}")
    elif keep == "susp":
        decls.append("effect Y { linear op wait() -> Unit; }")
        decls.append(f"handler HY[al: Alloc](h: &{T}) for Y {{ linear wait() cont k {{ "
                     f"let z = resume k(()); {READ('self.h')} }} }}")
        body = (f"{tk}let v = with y = HY[al]({B}) {{ y.wait(); {wr} {ZERO} }};" if rd
                else f"{tk}let v = with y = HY[al]({B}) {{ y.wait(); {ZERO} }}; {wr}")
    else:
        raise ValueError(keep)

    return enclose(seat, chain, body, decls, byt=byt, c2=writer in ("rpt", "grp"), alloc_u=alloc_u,
                   free_u=writer == "free")


def lead(pp):
    """The statements of an `access` result, then a space, or nothing."""
    return f"{pp[0]} " if pp[0] else ""


def write5(pre_place, tail=(), byt=False):
    """The write of 5 to the place `(pre, place)`; `tail` the chain steps it ends with: `*p = v`
    assigns only through an `&mut` (W-Type), so a `Box`/`Rc`/`Ref` payload is written by `replace`,
    and a mutex's under its lock (`lk`)."""
    pre, x = pre_place
    if byt:
        w = f"byte_set(array_view_mut(&mut {x}), 0usize, 5u8);"
    elif tail and tail[-1] in ("box", "rc", "ref"):
        w = f"let o = replace(&mut {x}, 5);"
    elif tail and tail[-1] == "mtx":
        w = f"lk.with_lock(&{x}, |p: &mut Int| -> Unit {{ *p = 5 }});"
    else:
        w = f"{x} = 5;"
    return f"{pre} " * bool(pre) + w


STATES = ("st", "sst", "ins", "inss")


def enclose(seat, chain, body, decls, byt=False, c2=False, alloc_u=False, free_u=False):
    """The program running `body` (statements binding `v`) in the seat's unit after `decls`.
    `main` builds the chain's value inside out (`v0` the storage, `vk` the value of the chain's
    last k steps, the root `v<len>`), hands it to the unit and tears it down. The pair rows'
    instance seats `ins` (exclusive) and `inss` (`shared`) run `body` in `main` inside
    `with p = HI(<root>)`, whose state `body` reaches only through `p`'s ops."""
    V = "u8" if byt else "Int"
    T = "Array[1] u8" if byt else "Int"
    has_ref, has_gen = "ref" in chain, "gen" in chain
    pnc = (["pn: Panic"] if has_gen else []) + (["lk: Lock"] if "mtx" in chain else [])
    # A unit freeing `heap` storage (`free`) allocates and frees in `heap` (R-DropRow).
    ucaps = (["al: Alloc[heap]", "fr: Free[heap]"] if free_u else ["al: Alloc"] if alloc_u else []) + pnc
    hcaps = (["al: Alloc[heap]"] if alloc_u else []) + pnc
    gtys, _ = types(chain, T, ("r", "g"))
    mtys, _ = types(chain, T, ("ar", "pl"))
    gen = ", ".join(r for r, h in (("r: region", has_ref), ("g: region", has_gen)) if h)
    gen = f"<{gen}>" if gen else ""
    setup = []
    if c2:
        setup.append("let c2 = 2;")
    if has_gen:
        setup.append("let pl = pool[al]();")
    if has_ref:
        setup.append("let ar = arena[al]();")
    setup.append(f"let v0 = {'array_repeat(0u8, 1)' if byt else '1'};")
    kept = []
    for k, s in enumerate(reversed(chain)):
        i = len(chain) - 1 - k
        v = f"v{k}"
        if s in ("S", "M"):
            kept.append(k)
        built = {
            "S": f"&{v}", "M": f"&mut {v}", "rc": f"rc[al]({v})", "box": f"new[al] ({v})",
            "ref": f"alloc_ref(ar, {v})", "gen": f"gen_new(pl, {v})", "arr": f"[{v}]",
            "fld": f"F{i} {{ f: {v} }}", "cst": f"C{i} {{ f: {v} }}",
            "opt": f"Some<{mtys[i + 1]}>({v})", "enm": f"V{i}({v})", "mtx": f"mutex({v})",
        }[s]
        setup.append(f"let v{k + 1} = {built};")
    m = len(chain)
    top = f"v{m}"
    owned_state = seat in STATES and owns(chain)
    if seat not in STATES:
        kept.append(m)
    teardown_ = [t for t in (teardown(chain[m - k:], f"v{k}") for k in reversed(kept)) if t]
    if has_gen:
        teardown_.append("destroy pl;")
    alloc = alloc_u or any(s in chain for s in ("rc", "box", "ref", "gen"))
    free = any("[fr]" in t for t in teardown_) or owned_state or free_u
    mc = (["al: Alloc"] if alloc else []) + (["fr: Free"] if free else []) + pnc

    def main(stmts, res):
        return f"fn main{caps(mc)}() -> {V} {{ {' '.join(setup)} {stmts} {' '.join(teardown_)} {res} }}"

    fin = " finally { let a0 = self.h; destroy[fr] a0; }" if owned_state else ""
    if seat == "loc":
        out = main(body, "v")
    elif seat == "cap":
        out = main(f"let u = || -> {V} {{ {body} v }}; let r0 = u();", "r0")
    elif seat == "par":
        decls.append(f"fn f{gen}{caps(ucaps)}(x: {gtys[0]}) -> {V} {{ {body} v }}")
        out = main(f"let r0 = f{args(ucaps)}({top});", "r0")
    elif seat in ("st", "sst"):
        hc = hcaps + (["fr: Free[heap]"] if owned_state or free_u else [])
        decls.append(f"effect Rn {{ tail op run() -> {V}; }}")
        decls.append(f"handler HP{caps(hc)}(mut h: {mtys[0]}) for Rn{' shared' if seat == 'sst' else ''} "
                     f"{{ tail run() {{ {body} v }}{fin} }}")
        out = main(f"let r0 = with c = HP{args(hc)}({top}) {{ c.run() }};", "r0")
    else:
        hc = ["fr: Free[heap]"] if owned_state else []
        rp, wp = access(chain, "self.h", "r", "h"), access(chain, "self.h", "w", "h")
        decls.append(PS)
        decls.append(f"handler HI{caps(hc)}(mut h: {mtys[0]}) for Ps{' shared' if seat == 'inss' else ''} "
                     f"{{ tail set() {{ {write5(wp, chain)} }} tail get() {{ {lead(rp)}{rp[1]} }} "
                     f"{fin} }}")
        out = main(f"let r0 = with p = HI{args(hc)}({top}) {{ {body} v }};", "r0")
    seen, uniq = set(), []
    for d in decls:
        if d not in seen:
            seen.add(d)
            uniq.append(d)
    return "\n".join(uniq) + "\n" + out + "\n"


def name(seat, chain, src, keep, writer, read):
    return f"{seat}-{'.'.join(chain) or 'nil'}-{src}-{keep}-{writer}-{read}"


def chains(n, steps=INNER):
    return list(itertools.product(steps, repeat=n))


def xpools(ns):
    """`{(step, n): chains}`: the chains of length n over every step that hold the widened `step`."""
    return {(x, n): [c for c in chains(n, ALL) if x in c] for x in XSTEPS for n in ns}


def drawn(cell, refused, pools, ns, draws, xp):
    """The chains of one cell: lengths 0 and 1 whole; for each `n` in `ns`, `draws` of the base's
    steps (seeded by `cell`, as at the base) and, of lengths 2 and 3, `XDRAWS` holding each
    widened step (seeded by `cell` and the step), each from the chains `refused` lets through."""
    picked = [c for n in (0, 1) for c in chains(n, ALL) if refused(c) is None]
    rnd = random.Random(cell)
    for n in ns:
        ok = [c for c in pools[n] if refused(c) is None]
        picked += rnd.sample(ok, min(draws, len(ok)))
    for (x, n), pool in sorted(xp.items()):
        ok = [c for c in pool if refused(c) is None]
        picked += random.Random(f"{cell}-{x}-{n}").sample(ok, min(XDRAWS, len(ok)))
    return picked


def rows():
    """Every emitted row: lengths 0 and 1 whole, 2 to 4 drawn per cell."""
    pools = {n: chains(n) for n in (2, 3, 4)}
    xp = xpools((2, 3))
    for seat, src, keep, writer in itertools.product(SEATS, SRCS, KEEPS, WRITERS):
        for c in drawn(f"{seat}-{src}-{keep}-{writer}", lambda c: refuse(seat, c, src, keep, writer),
                       pools, (2, 3, 4), DRAWS, xp):
            for read in READS:
                yield seat, c, src, keep, writer, read


def pair_root(seat, chain):
    """The place the chain starts at, in the unit's code (None: an instance's state, reached only
    through `p`)."""
    return {"par": "x", "st": "self.h", "sst": "self.h"}.get(seat, None if seat in INSTS else f"v{len(chain)}")


def route(seat, chain, kind, role):
    """One route of a pair row to the storage, as handed (`role` `w` the unit writes through it,
    `r` it reads): `ty` its parameter type (None: a capability, of effect `cap`), `arg` what is
    handed, `pre` statements before the unit, `wrap` the `with` around it (`INNER` the unit),
    `write(n)`/`read(n)` the unit's statements through name `n` (`read` binds `v`)."""
    tag = "a" if role == "w" else "b"
    R = pair_root(seat, chain)
    rt = types(chain, "Int", ("_", "_"))[0][0]
    r = {"ty": None, "cap": None, "arg": None, "pre": "", "wrap": "INNER", "decls": [], "alloc": False}

    def through(base, mode, t):
        """`(pre, place)` of the chain walked from `base`."""
        return access(chain, base, mode, t)

    def read_at(pp):
        return f"{lead(pp)}let v = {pp[1]};"

    if kind in ("m", "s"):
        pp = through(R, "w" if kind == "m" else "r", tag)
        r.update(ty="&mut Int" if kind == "m" else "&Int", arg=f"&{'mut ' * (kind == 'm')}{pp[1]}", pre=pp[0],
                 write=lambda n: f"*{n} = 5;", read=lambda n: f"let v = *{n};")
    elif kind in ("hm", "hs", "hv"):
        amp = {"hm": "&mut ", "hs": "&", "hv": ""}[kind]

        def base(n):
            return n if kind == "hv" else f"(*{n})"
        r.update(ty=f"{amp}{rt}", arg=f"{amp}{R}",
                 write=lambda n: write5(through(base(n), "w", "i"), chain),
                 read=lambda n: read_at(through(base(n), "r", "j")))
    elif kind == "cw":
        if seat in INSTS:
            r.update(cap="Ps", arg="p")
        elif role == "w":
            pp = through(R, "w", tag)
            r.update(cap="Ps", arg="wa", pre=pp[0], wrap=f"with wa = PW(&mut {pp[1]}) {{ INNER }}", decls=[PS, PWH])
        else:
            pp = through(R, "r", tag)
            r.update(cap="Rr", arg="wb", pre=pp[0], wrap=f"with wb = PR(&{pp[1]}) {{ INNER }}", decls=[RR, PRH])
        r.update(write=lambda n: f"{n}.set();", read=lambda n: f"let v = {n}.get();")
    elif kind in ("cq", "cqs"):
        # Two instances built over one `&mut` local `q0` (the writer's route binds it).
        if role == "w":
            pp = through(R, "w", tag)
            r.update(cap="Ps", arg="wa", pre=f"{lead(pp)}let q0 = &mut {pp[1]};",
                     wrap="with wa = PW(&mut *q0) { INNER }", decls=[PS, PWH], write=lambda n: f"{n}.set();")
        else:
            h, d = ("PQS", PQSH) if kind == "cqs" else ("PQ", PQH)
            r.update(cap="Rr", arg="wb", wrap=f"with wb = {h}(&mut *q0) {{ INNER }}", decls=[RR, d],
                     read=lambda n: f"let v = {n}.get();")
    elif kind == "clo":
        if seat in INSTS:
            code = "p.set()" if role == "w" else "p.get()"
        elif role == "w":
            code = write5(through(R, "w", tag), chain)
        else:
            pp = through(R, "r", tag)
            code = f"{lead(pp)}{pp[1]}"
        r.update(ty=f"fn() -> {'Unit' if role == 'w' else 'Int'}",
                 arg=f"|| -> {'Unit' if role == 'w' else 'Int'} {{ {code} }}",
                 write=lambda n: f"{n}();", read=lambda n: f"let v = {n}();")
    elif kind == "bk":
        if seat in INSTS:
            wrap = f"with t = Tr[al, p] {{ {ARENA} INNER }}"
            decls = [PS, TR]
        else:
            pp = through(R, "w", tag)
            r["pre"] = pp[0]
            wrap = f"with wk = PW(&mut {pp[1]}) {{ with t = Tr[al, wk] {{ {ARENA} INNER }} }}"
            decls = [PS, PWH, TR]
        r.update(ty="Arena", arg="y", wrap=wrap, decls=decls, alloc=True, write=lambda n: f"destroy {n};")
    else:
        raise ValueError(kind)
    return r


def pair_program(seat, chain, wa, rb, unit, read):
    """A unit handed two routes to the storage, writing through `wa`'s and reading through
    `rb`'s (`rd`), or reading first (`nord`)."""
    A, B = route(seat, chain, wa, "w"), route(seat, chain, rb, "r")
    decls = types(chain, "Int", ("ar", "pl"))[1] + A["decls"] + B["decls"]
    both = (("a", A), ("b", B))
    vals = [(n, x) for n, x in both if x["cap"] is None]
    capd = [f"{n}: {x['cap']}" for n, x in both if x["cap"]]
    capa = "[" + ", ".join(x["arg"] for _, x in both if x["cap"]) + "]" if capd else ""
    params = ", ".join(f"{n}: {x['ty']}" for n, x in vals)
    argv = ", ".join(x["arg"] for _, x in vals)

    def body(names):
        w, r = A["write"](names["a"]), B["read"](names["b"])
        return f"{w} {r}" if read == "rd" else f"{r} {w}"

    own = {n: n for n, _ in both}
    if unit == "fn":
        decls.append(f"fn g{caps(capd)}({params}) -> Int {{ {body(own)} v }}")
        call = f"g{capa}({argv})"
    elif unit == "ctor":
        # The written field is `mut` (R-SharedState clause 2: a clause writes only those).
        fields = ", ".join(f"{'mut ' * (n == 'a')}{n}: {x['ty']}" for n, x in vals)
        names = {n: (n if x["cap"] else f"self.{n}") for n, x in both}
        decls.append("effect Go { tail op go() -> Int; }")
        decls.append(f"handler HU{caps(capd)}{f'({fields})' if vals else ''} for Go "
                     f"{{ tail go() {{ {body(names)} v }} }}")
        call = f"with un = HU{capa}{f'({argv})' if vals else ''} {{ un.go() }}"
    elif unit == "op":
        decls.append(f"effect Go2 {{ tail op go({params}) -> Int; }}")
        decls.append(f"handler HO{caps(capd)} for Go2 {{ tail go({params}) {{ {body(own)} v }} }}")
        call = f"with un = HO{capa} {{ un.go({argv}) }}"
    elif unit == "clo":
        names = {n: (n if x["cap"] is None else x["arg"]) for n, x in both}
        call = f"{{ let k = |{params}| -> Int {{ {body(names)} v }}; k({argv}) }}"
    elif unit == "dyn":
        # `mut`: a write past a handle writes the box's environment (R-Dyn); `any`: the bound a
        # capability parameter needs to be held across another's op (R-Migrate).
        fc = f"fn[{', '.join(c + ' any' for c in capd)}] " if capd else ""
        call = f"{{ let dk = dyn[al] mut {fc}|{params}| -> Int {{ {body(own)} v }}; let r = dk{capa}({argv}); destroy dk; r }}"
    else:
        raise ValueError(unit)
    inner = B["wrap"].replace("INNER", call)
    inner = A["wrap"].replace("INNER", inner)
    pres = " ".join(p for p in (A["pre"], B["pre"]) if p)
    stmt = f"{pres} " * bool(pres) + f"let v = {inner};"
    return enclose(seat, chain, stmt, decls, alloc_u=unit == "dyn" or A["alloc"])


def pair_refuse(seat, chain, wa, rb, unit):
    """The reason Core W cannot write the pair combination, or None."""
    why = refuse_chain(chain)
    if why:
        return why
    ks = (wa, rb)
    if "mtx" in chain:
        return ("mtx-pair: every pair route names the storage's place or walks to it, and past a lock it is the "
                "`with_lock` callback's parameter; the product's `mtx` rows hold the lock routes")
    if seat in STATES and ("ref" in chain or "gen" in chain):
        return "state-region: handler state names no region (no `Ref`/`Gen` in `st`/`sst`)"
    if seat == "par" and owns(chain):
        return "par-owned: a by-value parameter owning storage moves it into the unit; `par` draws non-owning roots"
    if any(s == "S" and not any(t in ("rc", "ref") for t in chain[i + 1:]) for i, s in enumerate(chain)):
        return ("shared-write: the writing route walks the chain, and no write lands below an `&` step but past a "
                "handle (W-Type clause 15); the product's own rows hold those rejections")
    if (wa == "cq") != (rb in ("cq", "cqs")):
        return ("cq-pair: two instances over one `&mut` are a writer `cq` beside a reader `cq`/`cqs`; an instance "
                "beside another route is `cw`")
    if seat in INSTS and any(k in ("m", "s", "hm", "hs", "hv", "cq") for k in ks):
        return ("inst-route: an instance's state is reached from outside it only through its ops (`cw`, `po`, `pm`) "
                "or code performing them (`clo`, `bk`)")
    if seat not in INSTS and (wa == "pm" or rb == "po"):
        return "op-route: an op result lending the storage is an instance seat's (`ins`, `inss`); elsewhere the product's `opr` keep"
    if wa == "pm" or rb == "po":
        return ("op-lend: an op lends the instance's state only inward (R-HandOut clause 8), so the unit would run "
                "inside `p`'s clause, and every other `ins` route performs on `p` (R-NoReentry at both orders)")
    if not chain and any(k in ("hm", "hs", "hv") for k in ks):
        return "nil-holder: with no chain the holder is the storage, `m` or `s`"
    if "hv" in ks and not (copyable(chain) and any(s in ("S", "M", "ref") for s in chain)):
        return ("hv-owned: a holder handed by value reaches the storage only as a copied borrow or `Ref`; an owning "
                "or copied-storage root (`Rc`, `Box`, struct, array of values) is moved or leaves no second route")
    if wa == "hs" and not past_handle(chain):
        return "hs-write: no write lands through an `&` of the holder but past a handle (W-Type clause 15)"
    if wa == "bk" and unit == "dyn":
        return "bk-dyn: a `dyn` box's row is its capability parameters', so destroying the handed `Arena` (`Free`) is outside it (R-Dyn)"
    if wa == "bk" and unit == "ctor":
        return "bk-unit: an instance's field is not destroyed by the unit's code (a move out of state)"
    if unit in ("clo", "dyn") and "clo" in ks:
        return "clo-callback: a closure takes no callback parameter (W-FnValue); a capability route it captures is `cw`"
    if unit in ("clo", "dyn") and "ref" in chain and any(k in ("hm", "hs", "hv") for k in ks):
        return "clo-region: a closure parameter's `Ref[_]` fixes `_` to the ambient region (R-Home), so no closure takes the holder of a `Ref`"
    if unit == "ctor" and "clo" in ks:
        return "ctor-callback: a clause calls no closure held in its state (`self.b()` performs on a capability `self`, W-Name)"
    return None


def pair_name(seat, chain, wa, rb, unit, read):
    return f"pair-{seat}-{'.'.join(chain) or 'nil'}-{wa}-{rb}-{unit}-{read}"


def pair_rows():
    """Every emitted pair row: lengths 0 and 1 whole, 2 and 3 drawn per cell."""
    pools = {n: chains(n) for n in (2, 3)}
    xp = xpools((2, 3))
    for seat, wa, rb, unit in itertools.product(PSEATS, PWRITE, PREAD, UNITS):
        for c in drawn(f"pair-{seat}-{wa}-{rb}-{unit}", lambda c: pair_refuse(seat, c, wa, rb, unit),
                       pools, (2, 3), PDRAWS, xp):
            for read in READS:
                yield seat, c, wa, rb, unit, read


def programs():
    out = {f"product-{name(*r)}.w": program(*r) for r in rows()}
    out.update({f"product-{pair_name(*r)}.w": pair_program(*r) for r in pair_rows()})
    return out


def universe(nmax, xmax):
    """The chains the counts range over: the base's steps at lengths 0 to `nmax`, and those holding
    a widened step (the rows draw them at lengths 1 to 3) at lengths 1 to `xmax`."""
    for n in range(nmax + 1):
        yield from chains(n)
    for n in range(1, xmax + 1):
        yield from (c for c in chains(n, ALL) if any(s in XSTEPS for s in c))


def refusals():
    """`(total, Counter)` of the first reason refusing each combination of the whole product
    (lengths 0 to 4, those with a widened step 1 to 3, both readers), and the same of the pair
    rows' (lengths 0 to 3)."""
    out, total = Counter(), 0
    for c in universe(4, 3):
        for seat, src, keep, writer in itertools.product(SEATS, SRCS, KEEPS, WRITERS):
            total += len(READS)
            why = refuse(seat, c, src, keep, writer)
            if why:
                out[why.split(":")[0]] += len(READS)
    pout, ptotal = Counter(), 0
    for c in universe(3, 3):
        for seat, wa, rb, unit in itertools.product(PSEATS, PWRITE, PREAD, UNITS):
            ptotal += len(READS)
            why = pair_refuse(seat, c, wa, rb, unit)
            if why:
                pout[why.split(":")[0]] += len(READS)
    return (total, out), (ptotal, pout)


# --- the value oracle ---------------------------------------------------------------------
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
FUEL, TIMEOUT = "300000", 120
VIOL = re.compile(r"violation\[([a-z-]+)\]")
RULE = re.compile(r"error\[([A-Za-z0-9-]+)\]")
VALUE = re.compile(r"outcome: value (\S+)")


def sh(cmd, cwd):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=TIMEOUT)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def judge(weir, d, f):
    rc, out = sh([weir, "check", f], d)
    _, run = sh([weir, "run", "--unchecked", "--max-fuel", FUEL, f], d)
    fired = set(VIOL.findall(run))
    if rc == 0:
        _, exp = sh([weir, "explore", "--unchecked", "--jobs", "1", "--max-fuel", FUEL, f], d)
        fired |= set(VIOL.findall(exp))
    m = VALUE.search(run)
    return {"rc": rc, "rules": sorted(set(RULE.findall(out))), "fired": sorted(fired),
            "value": m.group(1) if m else None}


def expected(seat, chain, src, keep, writer):
    """The rules a rejection of the row may name and be about it: the loan rules, the type rules
    of shared paths (W-Type clauses 15, 18-20), a `shared` receiver's (R-SharedState)."""
    ok = {"R-Loan", "R-Spawn", "R-Store", "R-HandOut"}
    if "mtx" in chain:
        ok.add("W-ClosureBorrow")
    if any(s in ("opt", "enm") for s in chain):
        ok |= {"R-ShapeStable", "R-Escape"}
    if any(s in SHARED for s in chain) or writer == "calsh" or seat == "sst":
        ok.add("W-Type")
    if seat == "sst":
        ok.add("R-SharedState")
    return ok


def pair_expected(seat, chain, wa, rb, unit):
    """`expected` of a pair row: a shared route (`s`, `hs`, `po`) or a `shared` instance adds
    W-Type, a `shared` instance R-SharedState."""
    ok = {"R-Loan", "R-Spawn", "R-Store", "R-HandOut"}
    if any(s in ("opt", "enm") for s in chain):
        ok |= {"R-ShapeStable", "R-Escape"}
    if any(s in SHARED for s in chain) or {wa, rb} & {"s", "hs", "po"} or seat in ("sst", "inss"):
        ok.add("W-Type")
    if seat in ("sst", "inss") or rb == "cqs":
        ok.add("R-SharedState")
    return ok


def pair_cell(seat, chain, wa, rb, unit):
    """Why the pair's `rd` program may observe the write with no fault, or None (the reading
    route freezes the storage: a shared borrow, or an instance holding one): `cell`, the storage
    past a handle (as the product's); `excl`, the reading route is an `&mut`, which freezes
    nothing: a write through another route ends no loan of it unless it lands on the place it
    borrows (R-Loan clause 15), so a read through it after the write is a defined read of the new
    value (in a function, op or constructor `noalias` judges the pair); `code`, the reading route
    holds no borrow (a closure, an instance's op, a `Ref` copy) and reads the place when called."""
    if past_handle(chain):
        return "cell"
    if rb in ("s", "hs", "po") or (rb == "hv" and chain[0] == "S") or (rb == "cw" and seat not in INSTS):
        return None
    return "excl" if rb in ("m", "hm", "hv", "cq", "cqs") else "code"


def widened(chain, *vals):
    """The family (`XFAM`) of the first widened dimension value a row holds, or None."""
    return next((XFAM[v] for v in (*chain, *vals) if v in XFAM), None)


def twins():
    """`[(family, cell, rules it may name, {read: (file, text)})]`, one per rd/nord pair:
    family `product` (the old writers), `guard` (the guard writers) or `pair`; a row holding a
    widened value (round r8400) is `<family>/<XFAM's>`, so the base's families read as at the base."""
    out = []
    for p in sorted({r[:5] for r in rows()}):
        fam = "guard" if p[4] in GUARDS else "product"
        x = widened(p[1], *p[2:])
        # `lkr` reads a synchronised cell under its lock: a write between is defined (syntax.md `mutex`).
        cell = "cell" if past_handle(p[1]) or p[3] == "lkr" else None
        out.append((f"{fam}/{x}" if x else fam, cell, expected(*p),
                    {rd: (f"product-{name(*p, rd)}.w", lambda rd=rd, p=p: program(*p, rd)) for rd in READS}))
    for p in sorted({r[:5] for r in pair_rows()}):
        x = widened(p[1], *p[2:])
        out.append((f"pair/{x}" if x else "pair", pair_cell(*p), pair_expected(*p),
                    {rd: (f"product-{pair_name(*p, rd)}.w", lambda rd=rd, p=p: pair_program(*p, rd)) for rd in READS}))
    return out


def table(argv):
    """`--table [N] [family…]`: every twin pair of the families named (all when none), or a
    seeded sample of N of them."""
    weir = os.path.realpath(os.environ.get("WEIR") or os.path.join(ROOT, "target/release/weir"))
    n = int(argv[0]) if argv and argv[0].isdigit() else None
    fams = [a for a in argv if not a.isdigit()]
    groups = [t for t in twins() if not fams or t[0] in fams]
    if n is not None:
        groups = random.Random(8260).sample(groups, n)
    d = os.path.join(os.environ.get("TMPDIR", "/tmp"), "product-table")
    os.makedirs(d, exist_ok=True)
    # Results are cached per (binary, program text) beside the matrices' cache.
    with open(weir, "rb") as fh:
        bin_digest = hashlib.sha256(fh.read()).hexdigest()
    cache_path = os.path.join(ROOT, f"target/matrices/product-{bin_digest[:16]}.jsonl")
    os.makedirs(os.path.dirname(cache_path), exist_ok=True)
    cache = {}
    if os.path.exists(cache_path):
        for line in open(cache_path):
            try:
                e = json.loads(line)
            except ValueError:
                continue  # a line an interrupted run left half written
            cache[e["k"]] = e["r"]
    todo, files = [], {}
    for i, (_, _, _, fs) in enumerate(groups):
        for read, (f, text) in fs.items():
            s = text()
            k = hashlib.sha256(s.encode()).hexdigest()[:32]
            files[(i, read)] = (f, k)
            if k not in cache:
                with open(os.path.join(d, f), "w") as fh:
                    fh.write(s)
                todo.append((k, f))
    jobs = int(os.environ.get("WEIR_TEST_JOBS") or len(os.sched_getaffinity(0)))
    with open(cache_path, "a") as fh, ThreadPoolExecutor(jobs) as pool:
        for k, r in zip([k for k, _ in todo], pool.map(lambda t: judge(weir, d, t[1]), todo)):
            cache[k] = r
            fh.write(json.dumps({"k": k, "r": r}) + "\n")
    classes, hist, offrule, examples, sizes = Counter(), Counter(), Counter(), {}, Counter()
    for i, (fam, cell, exp, _) in enumerate(groups):
        sizes[fam] += 1
        tw = {rd: cache[files[(i, rd)][1]] for rd in READS}
        for rd in READS:
            r = tw[rd]
            f = files[(i, rd)][0]
            if r["rc"] not in (0, 1):
                c = f"ERROR(exit {r['rc']})"
            elif r["rc"] == 0 and r["fired"]:
                c = "HOLE"
            elif r["rc"] == 0 and rd == "rd" and r["value"] != tw["nord"]["value"]:
                c = cell or "BLIND"
            elif r["rc"] == 0:
                c = "agreed"
            elif r["fired"]:
                c = "closed"
            elif rd == "rd" and r["value"] != tw["nord"]["value"]:
                # Rejected, the write observed through the borrow, and no monitor fires.
                c = f"unseen-{cell}" if cell else "unseen"
            else:
                c = "PRECISION"
            classes[(fam, rd, c)] += 1
            examples.setdefault((fam, rd, c), f)
            if r["rc"] == 1:
                rules = ",".join(r["rules"]) or "-"
                hist[(fam, rd, rules)] += 1
                if not set(r["rules"]) & exp:
                    offrule[(fam, rules)] += 1
                    examples.setdefault(("off", fam, rules), f)
            if c in ("HOLE", "BLIND") or c.startswith("ERROR"):
                print(f"{c}: {f} {r}")
    for fam in sorted(sizes):
        acc = sum(n for (fm, _, c), n in classes.items()
                  if fm == fam and c in ("HOLE", "BLIND", "agreed", "cell", "excl", "code"))
        print(f"{fam}: {sizes[fam]} pairs, {2 * sizes[fam]} programs, {acc} accepted ({weir})")
        for (fm, rd, c), n in sorted(classes.items()):
            if fm == fam:
                print(f"  {rd:5} {c:18} {n:7}  e.g. {examples[(fm, rd, c)]}")
        print("  rejecting rules (rd/nord):")
        for (fm, rd, rules), n in sorted(hist.items(), key=lambda t: -t[1]):
            if fm == fam:
                print(f"    {rd:5} {rules:44} {n:7}")
        print("  off-rule rejections (no rule the row is about):")
        for (fm, rules), n in offrule.most_common():
            if fm == fam:
                print(f"    {rules:44} {n:7}  e.g. {examples[('off', fm, rules)]}")


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == "--refusals":
        for what, (total, out) in zip(("product", "pair"), refusals()):
            print(f"{what}: {total} combinations, {sum(out.values())} refused")
            for why, n in out.most_common():
                print(f"  {why} {n}")
        return
    if len(sys.argv) >= 2 and sys.argv[1] == "--table":
        table(sys.argv[2:])
        return
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit(next(p for p in __doc__.split("\n\n") if p.startswith("usage:")))
    os.makedirs(sys.argv[2], exist_ok=True)
    for f, s in programs().items():
        with open(os.path.join(sys.argv[2], f), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
