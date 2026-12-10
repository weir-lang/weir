//! The interpreter's own storage requests (decisions 3993, 10840): a region owner's chunk, node
//! or slot table from its backing, a frame's chunk, a `Slots` table's storage. Each is a perform
//! of the allocator's clause on the requesting thread's stack, above a `K::Nested` whose `Nest`
//! is the rest of the built-in or frame end that asked: the driver (`drive`) runs the clause as
//! any code and returns its value through that frame, so the runs of several threads, each on
//! its own stack, end in any order. An `alloc` runs where it is asked, its block needed there.
//! A `free` the running step owes (`M::give`) runs once the step's own work ends, on the stack
//! it was owed at (`M::drain`), and the drop work the step does after it (cells ended, values
//! dropped, a loan returned, a `with`'s state) waits for it in order, as native code's runs.

use super::*;

/// What the running step owes once the frees before it ran, in order (`M::owe`).
#[derive(Clone)]
pub(super) enum Owed<'p> {
    /// A `free` of block `mem` through instance `inst` (`M::give`).
    Free { inst: Id, mem: Value<'p> },
    /// The return of instance `.0`'s exclusive receiver loan (`leave_clause`).
    Unloan(Id),
    /// The end of cell `.0`, whose value was dropped (`end_cells`).
    CellEnd(Id),
    /// `end_cells` of `cells` at `at`.
    Cells {
        at: Option<Site<'p>>,
        cells: Vec<Id>,
    },
    /// `dropped` of `v`, held as `name`, at `at`.
    Drop {
        at: Option<Site<'p>>,
        name: String,
        v: Value<'p>,
    },
    /// `finish_with` of instance `.0`.
    Finish(Id),
    /// The rest of `finish_with` of instance `inst`: its state from field `from` on, then its
    /// own region (`finish_state`).
    State { inst: Id, from: usize },
}

/// What the running step owes, in order, and the height of the stack it owed the first at,
/// where the frees run (`M::drain`).
#[derive(Clone)]
pub(super) struct Owing<'p> {
    at: usize,
    owed: VecDeque<Owed<'p>>,
}

/// What takes the value of an allocator clause the interpreter runs for its own storage
/// (`K::Nested`).
#[derive(Clone)]
pub(super) enum Nest<'p> {
    /// A `free` the step owed returned: `left` run next, in order, then `then`.
    Free {
        left: VecDeque<Owed<'p>>,
        then: Freed<'p>,
    },
    /// An `alloc` of `layout`, asked with `Layout` object `temp`, returned the block of a frame
    /// chunk or a `Slots` table's storage (`block_take`).
    Block {
        layout: (usize, usize),
        temp: Value<'p>,
        then: Took<'p>,
    },
    /// Region owner `r`'s backing's `alloc` of `layout`, asked with `Layout` object `temp`,
    /// returned the block the owner leases (`owner_take`).
    Lease {
        r: Id,
        layout: (usize, usize),
        temp: Value<'p>,
        then: Leased<'p>,
    },
}

/// What a step goes on with once the frees it owed ran (`M::drain`).
#[derive(Clone)]
pub(super) enum Freed<'p> {
    /// Drive on in `.0`: the step had nothing left to do.
    Go(Mode<'p>),
    /// The scheduling point the step reached, before `.0` (`yield_point`).
    Yield(Mode<'p>),
    /// The pause point after the operation that gave `v` (`pause_point`).
    Pause {
        v: Value<'p>,
        site: Option<&'p Expr>,
        after: After,
    },
    /// The rest of `resume_cont` of continuation `cont`, its clause's frame chunk given back.
    Resume { cont: Id, v: Option<Value<'p>> },
    /// Frame `.0`, which dropped what it was given, takes `.1` in its place.
    Ret(K<'p>, Value<'p>),
    /// Instance `inst`'s `raise` clause for `op`, run at its `with` (an unwind caught there).
    Raise {
        inst: Id,
        op: &'p str,
        args: Vec<Value<'p>>,
    },
    /// The `match` that took object `o` apart, its `_` fields dropped, enters `arm` with its
    /// binders `cells` in `env` (`arm_entered`).
    Arm {
        o: Id,
        arm: &'p MatchArm,
        cells: Vec<Id>,
        env: Env<'p>,
    },
    /// Object `obj`'s drop glue returned: its fields' destruction, with `caps` (`drop_fields`).
    Fields { obj: Id, caps: DropCaps<'p> },
    /// An `alloc` through `inst` the step asked for after the frees.
    Alloc {
        inst: Id,
        args: Vec<Value<'p>>,
        then: Box<Nest<'p>>,
    },
}

/// What takes the block an `alloc` returned for storage R-FrameAlloc names (`block_take`).
#[derive(Clone)]
pub(super) enum Took<'p> {
    /// A frame's chunk of instance `a`.
    Frame { a: Id, then: Framed<'p> },
    /// The state of a `Slots` table backed by `c` (`Builtin::Slots`).
    Table { c: Id },
    /// Chunk `c` of table `t`'s slot array, for a `slot_new`, or a `slot_group` with `group`
    /// (`slot_room`).
    Slot { t: Id, c: usize, group: bool },
}

/// What takes a frame's chunk (R-FrameAlloc).
#[derive(Clone)]
pub(super) enum Framed<'p> {
    /// A recursive call of `f` (clause 5).
    Fn {
        f: &'p FnDecl,
        targs: Vec<Ty>,
        caps: Ids,
        vals: Vals<'p>,
    },
    /// A suspending `dyn` call of `c` (clause 12), `inline` as `Then::Closure`'s.
    Closure {
        c: Shared<Closure<'p>>,
        caps: Ids,
        vals: Vals<'p>,
        inline: bool,
    },
    /// The clause of suspension `.0`, run by a clause's non-tail drive (clauses 6, 8).
    Clause(Suspension<'p>),
    /// A task of instance `inst`'s table that calls `f`, of its group `group` for
    /// `task_in` (clause 1).
    Task {
        inst: Id,
        f: Shared<Closure<'p>>,
        group: Option<u32>,
    },
}

/// A suspending perform whose continuation `cont` is captured: instance `i`'s clause `cl` runs
/// on `args` (`M::suspend`); a prelude executor may cancel it unless `shielded`.
#[derive(Clone)]
pub(super) struct Suspension<'p> {
    pub(super) i: Id,
    pub(super) decl: &'p HandlerDecl,
    pub(super) cl: &'p Clause,
    pub(super) args: Vec<Value<'p>>,
    pub(super) cont: Id,
    pub(super) shielded: bool,
}

/// What takes the lease of a block region owner `r`'s backing returned (`owner_take`).
#[derive(Clone)]
pub(super) enum Leased<'p> {
    /// A chunk of `bytes` dedicated to one allocation of `size` at `first`, aligned past
    /// `CHUNK_ALIGN_CAP`, just older than bump chunk `bump` (`owner_refill`).
    Dedicated {
        bytes: usize,
        first: usize,
        size: usize,
        bump: Option<Id>,
        then: Got<'p>,
    },
    /// The owner's next chunk, of `chunk` bytes, its first allocation of `size` at `first`
    /// bumping `need` (`owner_refill`).
    Chunk {
        chunk: usize,
        first: usize,
        need: usize,
        size: usize,
        then: Got<'p>,
    },
    /// A pool's node (`pool_node`).
    Node(Pooled<'p>),
    /// A pool's slot table grown to `ncap` slots for node `node` (`pool_node`).
    Table {
        ncap: usize,
        node: Lease,
        then: Pooled<'p>,
    },
}

/// What takes a pool node's lease (`pool_node`).
#[derive(Clone)]
pub(super) enum Pooled<'p> {
    /// The block of `size` bytes `pool_box` places on it.
    Box { size: usize, then: Got<'p> },
    /// `gen_new` of `v`.
    Gen { v: Value<'p> },
}

/// What takes an allocation through a region owner (`owner_alloc`).
#[derive(Clone)]
pub(super) enum Got<'p> {
    /// The value of an `alloc` performed on the owner.
    Value,
    /// `alloc_ref` or `leak_ref`'s bump of its value; a tracked owner's node follows.
    Ref(RefOf<'p>),
    /// `alloc_ref`'s destructor-list node in a tracked owner.
    RefNode(RefOf<'p>),
    /// `realloc_raw` of raw allocation `a` to `len` slots, placed `at`, off lease `st`.
    Realloc {
        a: Id,
        len: usize,
        at: Placing,
        st: Lease,
    },
}

/// An `alloc_ref` or `leak_ref` (`op`) of `v` into owner `r`, whose owner operand is `arg`.
#[derive(Clone)]
pub(super) struct RefOf<'p> {
    pub(super) r: Id,
    pub(super) v: Value<'p>,
    pub(super) op: Builtin,
    pub(super) arg: &'p Expr,
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Performs `alloc` of instance `i` on `args` for the interpreter's own storage: its value
    /// goes to `then` (`nested_ret`). Frees the step owes run first.
    pub(super) fn nest(&mut self, i: Id, args: Vec<Value<'p>>, then: Nest<'p>) -> R<Mode<'p>> {
        if let Some(o) = self.owing.take() {
            let then = Box::new(then);
            return self.drain(
                o,
                Freed::Alloc {
                    inst: i,
                    args,
                    then,
                },
            );
        }
        self.k.push(K::Nested(Box::new(then)));
        self.perform(i, "alloc", args, None)
    }

    /// Block `mem` goes back through instance `i`: a root's or an owner's `free`, which runs no
    /// clause, now while the step owes no other; a clause's once the step ends (`drain`), with
    /// any after it.
    pub(super) fn give(&mut self, i: Id, mem: Value<'p>) -> R<()> {
        if self.owing.is_none() && !matches!(self.insts[i].kind, InstKind::User { .. }) {
            return match self.perform(i, "free", vec![mem], None)? {
                Mode::Ret(_) => Ok(()),
                _ => ill("a `free` that runs no clause did not return"),
            };
        }
        self.owe(Owed::Free { inst: i, mem });
        Ok(())
    }

    /// Instance `i`'s clause ended: its exclusive receiver loan is returned, after any frees
    /// its locals owe have run.
    pub(super) fn unloan(&mut self, i: Id) {
        match self.owing {
            Some(_) => self.owe(Owed::Unloan(i)),
            None => self.set_loan(i, false),
        }
    }

    /// The step owes `o` after what it owes already; the first owed marks the stack height the
    /// frees run at.
    pub(super) fn owe(&mut self, o: Owed<'p>) {
        let at = self.k.len();
        let owing = self.owing.get_or_insert_with(|| Owing {
            at,
            owed: VecDeque::new(),
        });
        owing.owed.push_back(o);
    }

    /// Runs what the step owes, in order, on the stack it owed it on; then `then`. A step that
    /// owes a `free` ends here or at a point that drains it: nothing it does after the first may
    /// change the stack.
    pub(super) fn drain(&mut self, o: Owing<'p>, then: Freed<'p>) -> R<Mode<'p>> {
        if o.at != self.k.len() {
            return ill("a step changed its stack after it owed a `free`");
        }
        self.free_next(o.owed, then)
    }

    /// Runs `left` in order: each `free` as a clause above `K::Nested`, the rest in place, what
    /// that owes in turn going before what was owed after it.
    fn free_next(&mut self, mut left: VecDeque<Owed<'p>>, then: Freed<'p>) -> R<Mode<'p>> {
        loop {
            match left.pop_front() {
                None => return self.freed(then),
                Some(Owed::Free { inst, mem }) => {
                    self.k.push(K::Nested(Box::new(Nest::Free { left, then })));
                    return self.perform(inst, "free", vec![mem], None);
                }
                Some(Owed::Unloan(i)) => self.set_loan(i, false),
                Some(Owed::CellEnd(c)) => self.cell_end(c),
                Some(Owed::Cells { at, cells }) => self.end_cells(at, &cells)?,
                Some(Owed::Drop { at, name, v }) => self.dropped(at, name.as_str(), v)?,
                Some(Owed::Finish(i)) => self.finish_with(i)?,
                Some(Owed::State { inst, from }) => self.finish_state(inst, from)?,
            }
            if let Some(o) = self.owing.take() {
                let mut owed = o.owed;
                owed.extend(left);
                left = owed;
            }
        }
    }

    /// The clause a `K::Nested` was pushed for returned `v`.
    pub(super) fn nested_ret(&mut self, n: Nest<'p>, v: Value<'p>) -> R<Mode<'p>> {
        match n {
            Nest::Free { left, then } => self.free_next(left, then),
            Nest::Block { layout, temp, then } => {
                self.end_temporary(&temp);
                self.fitted(&v, layout)?;
                self.took(then, v)
            }
            Nest::Lease {
                r,
                layout,
                temp,
                then,
            } => {
                self.end_temporary(&temp);
                let block = self.fitted(&v, layout)?;
                let l = self.lease(block, layout)?;
                self.leased(r, then, l)
            }
        }
    }

    fn freed(&mut self, then: Freed<'p>) -> R<Mode<'p>> {
        match then {
            Freed::Go(mode) => Ok(mode),
            Freed::Yield(mode) => self.yield_point(mode),
            Freed::Pause { v, site, after } => self.pause_point(v, site, after),
            Freed::Resume { cont, v } => self.resume_cont(cont, v),
            Freed::Ret(f, v) => {
                self.k.push(f);
                Ok(Mode::Ret(v))
            }
            Freed::Raise { inst, op, args } => self.raise_at_with(inst, op, args),
            Freed::Arm { o, arm, cells, env } => Ok(self.arm_entered(o, arm, cells, env)),
            Freed::Fields { obj, caps } => Ok(self.drop_fields(obj, caps)),
            Freed::Alloc { inst, args, then } => self.nest(inst, args, *then),
        }
    }

    /// Block `mem` an `alloc` returned (`block_take`) goes to `then`.
    pub(super) fn took(&mut self, then: Took<'p>, mem: Value<'p>) -> R<Mode<'p>> {
        match then {
            Took::Frame { a, then } => {
                let Value::Mem { alloc, index, size } = mem else {
                    return ill("a frame chunk's `alloc` returned no block");
                };
                self.framed(then, FrameChunk::new(a, alloc, index, size))
            }
            Took::Table { c } => self.table_made(c, mem),
            Took::Slot { t, c, group } => self.slot_chunk_took(t, c, group, mem),
        }
    }

    fn framed(&mut self, then: Framed<'p>, chunk: FrameChunk) -> R<Mode<'p>> {
        match then {
            Framed::Fn {
                f,
                targs,
                caps,
                vals,
            } => {
                let depth = self.k.len();
                let mode = self.call_fn(f, targs, caps, vals)?;
                self.frame_into_call(depth, chunk)?;
                Ok(mode)
            }
            Framed::Closure {
                c,
                caps,
                vals,
                inline,
            } => {
                let depth = self.k.len();
                let mode = self.call_closure(&c, caps, vals, inline)?;
                self.frame_into_call(depth, chunk)?;
                Ok(mode)
            }
            Framed::Clause(s) => {
                let m = self.call_clause(s.i, s.cl, s.args, Some(s.cont), Some(chunk))?;
                self.yield_point(m)
            }
            Framed::Task { inst, f, group } => self.task_made(inst, f, group, Some(chunk)),
        }
    }

    /// The chunk taken for a call's frame is the `K::Call` its callee pushed at `depth`'s, or,
    /// when it pushed none, goes back.
    fn frame_into_call(&mut self, depth: usize, chunk: FrameChunk) -> R<()> {
        match self.k.get_mut(depth) {
            Some(K::Call { rare, .. }) => {
                rare.get_or_insert_default().frame = Some(chunk);
                Ok(())
            }
            _ => self.frame_give(chunk),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::run::{Ran, run_with};
    use super::*;

    /// Unchecked, a `par` branch's value, a task's start value and drop glue's value may be an
    /// owner whose backing frees through a clause: the clause runs before the thread parks, the
    /// task's closure is called or the fields' glue goes on (`Freed::Ret`, `Freed::Fields`), and
    /// the run ends as at 0604ababd, with its trace (decision 117: an unchecked run is total).
    /// Here, not in the corpus: `//~ UNCHECKED` names a category, not the value and trace.
    #[test]
    fn an_owner_value_frees_before_its_frame_goes_on_unchecked() {
        let backing = "handler B[up: Alloc] for Alloc region up shared cross {
    tail alloc(ly: Layout) { up.alloc(ly) }
    tail free(m: Mem[_]) { event(\"f\"); up.free(m) }
    tail resize(m: &mut Mem[_], ly: Layout) { up.resize(m, ly) }
}
struct V: forget copy { x: Int }
";
        let par = "effect E { tail op run() -> Int; }
handler C[th: Threads, b: Alloc] for E shared cross {
    tail run() {
        par[th] i in 0..2 { let a = arena[b](); let r = alloc_ref(a, V { x: 1 }); a };
        7
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with b = B[al] { with c = C[th, b] { c.run() } } }
";
        let task = "effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Solo[b: Alloc](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k({ let a = arena[b](); let r = alloc_ref(a, 1); a });
                slot_done(self.s)
            } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with b = B[al] { with ex = Solo[b](slots[al]()) { ex.spawn(|| -> Unit { event(\"t1\") }) } };
    0
}
";
        let glue = "struct S: destruct { x: Int } drop[b: Alloc] {
    let a = arena[b](); let r = alloc_ref(a, V { x: 1 }); a
}
fn main[al: Alloc]() -> Int { with b = B[al] { let s = S { x: 1 }; destroy[b] s; 7 } }
";
        for (src, value, trace) in [
            (par, "7", &["f", "f"][..]),
            (task, "0", &["f", "t1"][..]),
            (glue, "7", &["f"][..]),
        ] {
            let an = crate::Analysis::new("owner_value.w", &format!("{backing}{src}"));
            let idx = an.unchecked_index().expect("the program parses");
            let prep = Prepared::new(&idx, "main");
            let run = run_with(&idx, &prep, Limits::DEFAULT, Setup::of(Forced::Made(&[])));
            let Ran::Path(RunResult::Outcome {
                outcome, trace: t, ..
            }) = run.ran
            else {
                panic!("the run of {src} ends in an outcome");
            };
            assert_eq!(outcome, Outcome::Value(value.into()), "{src}");
            assert_eq!(t, trace, "{src}");
        }
    }
}
