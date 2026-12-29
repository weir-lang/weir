//! Shapes of the soundness holes the core.md §8 audit found (corpus.md §5.O): parked continuations
//! resumed from `tail`/`terminal` clauses, cleanup and extern callbacks; `resume`/`abort`
//! values that borrow; boxes in `forget` structs, regions and `Rc`; owner identities; receiver
//! loans across Δ_inst entries, `resume`/`cancel` and scheduling points, under both receiver
//! modes; continuation owners across op, call, glue and `with` boundaries; migration of borrows
//! and handler state; drop-glue pools; `uninit` locals at `break`, `return` and abort exits and
//! after a bounded loop that may run no iteration (`init_for`);
//! drop glue destroying a `drops`-bounded field;
//! writes to handler state `self.f` (decisions 457, 458, 460); a loan an inner loop's warm start
//! must carry into a closure body checked again in each pass of a loop around it (decision
//! 688); a closure that stores a loan into storage outside it and then writes the loan's place
//! (decision 717).
//! Each production is parametric and mixes the model's locals, capabilities and random
//! statements into the shape; most variants are well-typed, and some are the legitimate
//! neighbours a fix must keep accepting.
//!
//! Also the executor subset (corpus.md §5.R, `exec_stmt`): `Atomic[Int]` locals and fields,
//! `shared` handlers writing their state plainly or only atomically whose tokens cross threads
//! (R-SharedState, R-Spawn, R-Migrate, R-Bound), `par` in a `shared cross` handler (R-Par), and
//! tasks of a Pool-style executor (R-Held, R-Escape), so that the data-race monitor runs on
//! racing and synchronised neighbours alike.
//!
//! Also `const` items (systems.md §12, `const_stmt`): integer, `Bool`, `Str`, frozen struct,
//! enum, `Option`, byte array, array (of `Int` and of frozen structs) and `&Slice u8` view values,
//! alone and as a struct's field, whose initialisers use other `const`s, helpers the
//! compile-time root runs (`Panic`, `Alloc`, `Free`), loops a `const` bounds and byte array
//! lengths; uses in expressions, as `Array[N] u8` and `Array[N]` lengths, as fact terms, and as
//! indexed arrays and proved byte reads of a view (decisions 8930–8931).
//!
//! Also boxed closures (core.md R-Dyn, `dyn_box`), owners over a user `Alloc` used where
//! another thread may run them (R-Spawn, R-Migrate, `owner_backing_thread`), and user `Free`
//! handlers taking capabilities under `destroy[caps]` (R-DropRow clause 9, `destroy_caps_free`).
//! Also the shapes of decisions 2901–2906: an op result's owner over a capability parameter
//! released after a migration (`owner_cap_instance`), a handler installed with capabilities of
//! two regions (`handler_two_caps`), drop glue's unregioned capability parameters resolved to
//! two regions (`glue_cap_regions`), an owner field declared before a `Box[home]` field
//! (`owner_field_order`), an owned struct activated as if it were its owner
//! (`activate_owned_struct`, decision 6650), a generic function entering the backing of its `T = Arena`
//! argument under a loan (`generic_owner_loan`) and a `shared` handler allocating through
//! its owner field from two threads (`shared_owner_field`). And the shapes of decisions
//! 2941–2946: a `shared` handler's owner held inside a field (`shared_owner_inside_field`), a
//! pool payload holding an owner (`pool_payload_owner`), glue effect arguments naming `_`
//! (`glue_effect_arg_region`), a `fn` parameter's unwritten capability region
//! (`fn_cap_unwritten_region`), a type-parameter field after an owner field
//! (`generic_field_after_owner`) and a `self` field read after the owner's release
//! (`self_field_after_release`); of decisions 2961–2966, code holding a loan where the
//! backing of an owner it was handed runs (`owner_inner_loan`); and decision 3021's: a
//! type-parameter value moved out of `self` before the owner's release
//! (`generic_local_after_release`). And the shapes of decisions 3041–3047: an unwritten `fn`/`dyn`
//! capability region at an op parameter, `with` field, call result or struct or enum field
//! (`fn_cap_region_sites`), a resume-pinned handler whose body calls a migrating callback
//! (`resume_pin_callback`), a closure over a callback's let-alias handed to an op and a
//! clause's loan across its `fn` parameter (`alias_clause_reentry`; a `shared` instance's:
//! `shared_reentry`), and a `with` field
//! borrowing the state of an instance the body enters (`with_field_loan`). (The shapes of a
//! deferred child's start, of decisions 3043, 3045, 3301–3306, 3630, 3721–3724 and the others
//! the `Spawn` stack's deletion retires, went with it: decision 13271.) And decision 3725's: a
//! lock callback storing a borrow of its payload out (`lock_payload`). And decision 4957's: a pool
//! handed to a function bounded by an alias admitting `Alloc`, which enters its backing or not
//! (`alias_carried_supply`). And decisions 5061–5062's: a handler whose state holds an arena,
//! handed to a function bounded by an alias admitting its effect (`alias_carried_state`), and
//! a closure capturing an arena, handed to one bounded by `{ Alloc }` (`alias_carried_capture`).
//! And decision 5140's: an executor whose `Slots` table an `Alloc` in scope or a `shared`
//! refusing allocator backs, handed to a function bounded by `{ E, Alloc, diverge }`
//! (`alias_carried_slots`). And decision 5412's: a field binder's value destroyed directly, by
//! a generic callee or by a canonical clause resolved at it, its glue held by the owner's
//! `drops` bound or by none (`field_binder_glue`). And decision 5424's: a program effect
//! including `Stdout` under an alias naming it or not (`alias_include_prelude`).
//! And decisions 5420–5421's: a `realtime` function placing values in, releasing or handing on an
//! owner it is handed, whose backing is not in view (`realtime_param_owner`).
//! And decisions 6842–6844's and 6964's: a `terminal` clause running the backing of an arena
//! it was handed, whose clause loops or runs nothing (`terminal_backing_handed`).
//! And decision 6841's: a type argument whose glue calls a row-less extern destroyed in a
//! bounded generic callee, a generic helper's `within` block or a generic helper handing it to
//! such a callee
//! (`bounded_generic_destroy`). And decision 6845's: a generic helper destroying a `Buf<T>`
//! called with a type argument whose glue calls a row-less extern or loops from a bounded
//! function, or a `within` block (`bounded_buf_destroy`).
//! And decisions 5860–5861's: an owner's `alloc` over an `Alloc` in scope supplied to a
//! `realtime` function, or allocated through inside a `within realtime` block
//! (`realtime_owner_token`).
//! And decision 5980's: `main` bounded, the root supplying its capabilities, allocating on the
//! `Alloc` in scope (`root_bounded_main`).
//! And decisions 6300–6302's: a `within` block in an executor's clause or `finally` around
//! `task(f)`, `slot_new` or `slot_drop` (`within_slots_backing`); an owner handed in released
//! inside a bound admitting `Free` alone (`within_free_handed`); a `within` block ending a
//! clause in a tail `resume` that gives a nested clause's frame chunk back
//! (`within_tail_drive`).
//! And decision 12800's: a `cross` executor's clause making its `held` argument a task in each
//! branch of a `par` or in each iteration of a `loop` (`held_task_repeat`; decision 6412's
//! `elsewhere` form went with the `Spawn` stack); and decision 12940's: a task handed to a
//! capability parameter that aborts or suspends through another (`held_task_other_edge`); and
//! decisions 13070–13071's: a task calling a callback parameter whose captures end before it
//! runs, or which aborts through a handler outside it (`held_task_callback`).
//! And decisions 13745–13746's: a closure supplied for an op parameter declaring an edge limit
//! that takes an edge the limit excludes (`op_edges_limit`).
//! And decision 6580's: a shared borrow live across code writing its referent through an
//! `&mut` held by an instance's state, an allocator's, a `finally`, drop glue or a value
//! handed on by value (`inst_field_write`). And decision 6581's: a shared borrow of `n`, or of
//! the local holding an `Rc`, `alloc_ref` cell or pool node whose payload holds `&mut n`, live
//! across a write through that stored `&mut` (`handle_mut_write`). And decision 6723's: that
//! write reached through a borrow of the holder, or a clone made through one, under a live
//! shared borrow it freezes, the borrow itself or one of `n` (`handle_holder_write`), and
//! decision 6724's: that write made by code handed a shared borrow of the holder, a callee, a
//! callee's callee, a callback or a clause, the borrow read after it there or by the caller
//! (`handle_holder_callee`). And
//! decision 6584's: a shared borrow live across a call handing `&mut n` at a type parameter to
//! code typed at the instantiation, a callback, an op or a `dyn` box (`generic_mut_handed`). And
//! decision 7130's: a write through an `&mut` a function, a closure handed on, a `dyn` literal, a
//! clause, `finally` or drop glue receives at depth three or through a by-value holder or an `Rc`,
//! under a shared borrow above it (`received_deep_write`), and decision 7250's: a write through
//! the `&mut` an `Rc` reaches past a shared position a unit received, made by a child it spawns,
//! a closure it hands on, calls by name or hands to an op, the received value read after
//! (`received_handle_runner`), and decisions 7263 and 7264's: what a closure or `dyn` literal
//! leaves in an `&mut` parameter's storage, and a copy read out of a handler's state field,
//! across a write through the `&mut` an `Rc` they reach holds (`received_exit`). And decision
//! 7266's: a unit receiving a borrow of a generic nested up to 24 deep whose declarations recurse
//! through a borrow in a box, an `Rc`, a `Ref`, a payload, a by-value holder or a third
//! declaration (`received_recursive_generic`). And decisions 7279–7280's: a carrier stored into a
//! holder, which bounded code receives and runs: an arena behind `&mut &mut`, a borrow field or
//! in a `Buf` (`carried_store`).
//! And decision 7180's (two-way exclusivity, decision 7200): a shared borrow of `n` taken
//! while an `&mut n` held in a local, a field, a payload, an `Rc` or a capture is then used
//! (`shared_ends_mut`), and a reborrow through that `&mut` held across a use of it
//! (`use_ends_reborrow`). And decisions 7198–7199's: a reborrow of a received `&mut` across a
//! use moving it on (`received_mut_moved`), and a reborrow stored into the holder of its `&mut`
//! across a write through it (`reborrow_into_holder`). And decision 7203's: a value holding
//! `&mut n` released under a shared borrow of `n`, its glue seeing the borrow or not
//! (`release_glue`). And decisions 7210–7211's: a shared borrow of handle storage or handler
//! state whose type reaches an `&mut` made outside the handle, live across a write through it
//! (`handle_field_borrow`). And decision 7291's: the loan an allocator's instance holds for its
//! life of the bytes its `bytes_storage` lends its region, met by a value use of the field's
//! `&mut` (copied, moved into a block or a struct), a shared borrow or a reading callee, then
//! the bytes replaced (`lent_ended_use`). And decision 7304's: a generic canonical clause
//! handing its `T` to a callee whose pool lacks what the instance's glue needs, directly, from
//! a closure or inside an `Option` (`canon_callee_pool`). And decision 7307's: a `drops {a}`
//! naming an `Alloc` met by a pool holding only the `Free` serving its region, through a
//! callee's, a handler's or a canonical declaration's pool (`drops_alloc_pool`). And decision
//! 7299's: the `&mut` a received `Rc`'s payload holds moved out as a value (copied, into a
//! block, a struct or a binder, to a callee, into a capture), in the body or a closure it runs,
//! and written through (`handle_copy_write`); decision 7374's: a handler's state field holding
//! such an `Rc` handed to a writer while a borrow of its payload's target is live (there).
//! And decisions 7276, 7283 and 7290's: cycles of declarations reaching one another as
//! parameter, state, capture and destroyed types, a write through an `&mut` reached only through
//! a `Ref` or `Rc` back edge of the cycle by code handed a shared borrow, and a payload bound by
//! a pending child through a borrow re-pointed at an enum reached so (`type_walk_cycle`). And
//! decisions 7315 and 7317's: the `&mut` an `Rc`'s payload holds, received by a function or a
//! drop glue's field through a chain of one to four steps (`&`, `&mut`, a by-value struct field)
//! ending at the handle, reborrowed, then copied out and written through, or written through
//! its place, then read (`received_deep_chain`). And decision 7630's: a closure handed on,
//! given a copy of a borrow of such an `Rc` held by handler state, a
//! parameter or a local, whose callee (or `store_le` through a copy of the payload's `&mut`)
//! writes, read through the holder after (`closure_record_write`). And decision 7610's: a
//! child installing `NurseryOn` over an `Alloc` bound outside it and spawning there, in a
//! callee, a closure or a clause, which enters that `Alloc` on the child's thread
//! (`child_installs_over`). And decision 7990's: a child allocating through an arena or pool
//! over an `Alloc` bound outside it, directly, by a closure or by a callee, which runs its
//! backing on the child's thread (`child_owner_backing`). And hole 7690's: a handler state's
//! or drop glue's field that is itself the `&mut` handed `&mut self.m` to a writer while a
//! borrow of where it points is live (`self_mut_field_write`). And decision 7765's: a box in
//! shared-reached storage, an
//! `Rc`'s payload or a `shared` receiver's state, replaced while a borrow into it is live
//! (`owned_cell_replace`). And design decision 84's: an op result reborrowing through a
//! state field's `Box`, read after another clause is entered or past the `with`, whose
//! `finally` destroys the box (`state_lend_reborrow`). And design decision 85's: a shared
//! borrow into an `Rc` or `Arc` payload kept while the place holding the handle is replaced
//! and the old handle destroyed (`rc_holder_replace`). And design decision 86's: a copy of an
//! `&mut` borrowed through while its source is written (`mut_copy_reborrow`). And decision
//! 8050's: a result of `finally[c]`'s own capability kept while `finally` enters another
//! clause of the instance (`own_finally_result`). And design
//! decision 87's: a borrow of a `shared` handler's `mut` field handed as `&Int` beside an arena
//! whose backing writes the field (`shared_cell_borrow`). And decision 8080's: a call's,
//! perform's or `replace`'s reserved `&mut` operand whose source a later operand re-points,
//! with a shared borrow of the old referent read after the site (`two_phase_repoint`). And
//! decision 8266's: a function handed a handle held in `self`'s state beside a borrow into
//! its payload, in a clause, `finally` or a `drop` body (`state_handle_payload`). And decision
//! 8290's: an arena over an exclusive allocator handed one or two calls down to a function
//! that keeps it in a handler's state and moves the task inside that `with`, whose exit
//! releases it on the other thread (`state_owner_thread`). And decision 10050's: a range of an
//! array's view returned past the array's scope, or held while the array field is written whole
//! (`array_range_escape`). And decision 10270's: drop glue writing, through an `&mut` field, a
//! capability's clause or a tracked arena's stored value, what a pending cross-thread child
//! reads, where its value is destroyed (`glue_write_beside`). And decisions 10331 and 10332's,
//! the owner analogues of decisions 7258 and 7154: an arena behind two borrows handed to a
//! clause inside a `within` block (`op_borrowed_owner`), and a clause
//! destroying its answer, an arena, inside one (`answer_within_owner`). And decisions 10790 and
//! 10791's: a value whose borrow field points into a sibling field moved, returned or handed
//! on, and a local written whole with a value borrowing its old storage (`self_loan_escape`).
//! And decision 13430's: a local holding an `&mut` and a borrow stored into it through that
//! `&mut`, handed whole or returned (`self_reborrow_escape`), or behind a second `&mut`
//! (`self_reborrow_behind_mut`, decision 14890). And decision 13710's: an `&mut` of a
//! place holding an `&mut` beside a borrow taken through it, in one struct handed whole, a closure's
//! lowering (`mut_of_holder`). And decision 13705's: an `&mut` handed at a type parameter to a
//! callee that may hand it back, beside a borrow of its place (`generic_hand_back`).
//! And decisions 10900 and 10901's: handler state reaching an arena below two borrows or a
//! borrowed struct's borrow field, its clause allocating through it inside a bounded extent
//! (`state_deep_owner`), and a bounded function handing its `Alloc` parameter to a stricter
//! extent, supplied one its own bound admits (`bounded_param_row`). And decision 11010's: a
//! variant view of an `&mut` parameter's referent, a struct field or handler state, written
//! inside its field loop before `&p.[f]` reads through the view (`variant_view_loan`). And
//! decisions 11383 and 11384's: an owner handed at a type parameter
//! (by itself, in an `Option`, through an unbounded forwarder) to a callee bounded without
//! `Free` that destroys it (`generic_owner_bounded`), and the root `Alloc` supplied for a
//! `Free` parameter of a callee bounded by `names only {Free}` (`supplied_narrower_param`). And
//! decisions 11386 and 11387's: a borrow, an `&` box or a struct whose glue reads one stored
//! into a block's pool and read back out of it past the block or inside it (`pool_read_out`),
//! and an arena handed in a struct's type-parameter field beside an owner the callee sees, to
//! a callee bounded without `Free` that destroys the field (`generic_field_owner_bounded`). And
//! decision 12170's: the program's first function reading its borrow parameter first in a
//! `loop` that then migrates (`migrate_loop_first`). And decisions 12630 and 12631's: drop glue
//! reading a peer through a borrow its value holds, a tracked value's of its own region or a
//! destroyed value's of its own storage (`glue_peer_borrow`). And decisions 12810 and 12811's:
//! an abort's value carried across code on its path that moves the task, the abort taken in a
//! closure a callee's guard runs through a callback parameter among them
//! (`abort_value_migrates`). And decision 12706's: a call result's `dyn` value, typed to allocate
//! in one arena, called with another region's `Alloc` (`dyn_call_cap_region`). And decision
//! 13050's: a `canon` bound on a second type parameter whose op lends out of its argument naming
//! `T`, the element then ended by a push, a pop or a clear (`canon_other_param`). And round
//! r13000's: an owner parameter whose written brand names a region parameter or `_`, given an
//! owner beside a handle into another (`owner_arg_region`), and an unbranded owner lent to a
//! callee naming it by such a brand (`owner_brand_lent`).
//! And decision 13230's: a `held` task holding a copy of a handle into a region parameter beside
//! a write of the region (`task_region_handle`).
//! And decision 14631's: one parameter handing a function the handle it writes beside what its
//! task reads, at a part whose type does not name that region, directly or through a generic
//! forwarder (`region_handing`).
//! And R-Spawn clause 25's: a capability whose instance state views the region its receiver
//! writes, supplied to a function, handed as a handler's Δ_inst, or a handler generic over a
//! type installed over such a view (`capability_handing`).
//! And decision 16500's: a handler generic in `S` whose clause or `finally` writes behind it,
//! installed beside a task reading there (`generic_handler_writes`).
//! And decision 15301's: a holder of the `&mut` a call reads out of its local's slot
//! (`pick(&mut m)`), a shared reborrow through it, the holder handed to a writer
//! (`holder_call_result`). And decision 15420's: a call result reached through a shared borrow
//! of a holder's `&mut` field stored beside it, the referent then written and the result read
//! (`shared_holder_freeze`); and decision 15421's: a `finally` moving a field out under the own
//! capability's result (`finally_move_result`).
//! And decision 16730's: a call writing part of a place beside an operand borrowed through a
//! holder of a borrow of the whole, the holder read after it (`operand_through_holder`).
//! And decision 16731's: an `&out` parameter borrowed or pointed elsewhere before its storage is
//! set (`out_param_named`).
//! And decision 16732's: a clause's value made of the answer it is given as if that were a
//! borrow, or of a type holding it (`answer_unfixed`).
//! And decision 16734's: a call's result declared to borrow a field, its argument's storage then
//! written or ended (`field_origin_storage`).
//! And decisions 16735 to 16737's: an `&mut` beside a shared borrow of the same place, kept by a
//! callee's result or taken through a received `&mut` (`mut_beside_shared`).

use super::*;
use weir::check::Rule;

/// `Hole`, one variant per production named after its method, and `HOLES` with their `WEIGHTS`
/// and `subject` rules in one order: a weight is a share of about 10 000 hole draws, at least
/// 30 so that a 6000-program sweep writes each one (`tests/generate.rs`).
///
/// A production writes programs the base accepted and the fix rejects: check its draws with
/// the base binary (decision 7950: `mut_copy_reborrow`'s first form drew none). Its
/// `[rules]`, never empty, are the rules that refuse its shape, a diagnostic inside what it
/// wrote: the release sweep fails when a production drawn into `MIN_DRAWN` programs had none
/// accepted and none refused by one of them there, so a production whose draws only other
/// code refuses (decision 8294: `state_owner_thread` as landed) does not pass silently.
/// Adding one reshuffles every seed of every generated suite, so run every test binary
/// (`cargo test --profile gate --no-fail-fast`), not the generator sweep alone: adding
/// `own_finally_result` moved seed 214 of `--test metamorphic` onto a latent bug (decision 8053).
macro_rules! holes {
    (|$o:ident, $d:ident| $($hole:ident $w:literal [$($rule:ident),+] ($($arg:expr),*);)*) => {
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, Debug)]
        pub enum Hole { $($hole),* }
        pub const HOLES: &[Hole] = &[$(Hole::$hole),*];
        const WEIGHTS: &[u32] = &[$($w),*];
        impl Hole {
            /// The rules that refuse the shape this production writes.
            pub fn subject(self) -> &'static [Rule] {
                match self { $(Hole::$hole => &[$(Rule::$rule),+],)* }
            }
        }
        impl<S: Source> Gen<S> {
            /// One §5.O shape drawn from `HOLES`, marked in `holes` when it writes a statement,
            /// with the text it wrote (statements and items) in `hole_text`.
            pub(super) fn hole_stmt(&mut self, $o: &mut Vec<String>, $d: u32) {
                let (i, n, m) = (self.rng.weighted(WEIGHTS), $o.len(), self.items.len());
                match HOLES[i] { $(Hole::$hole => self.$hole($($arg),*),)* }
                if $o.len() > n {
                    self.holes[i] = true;
                    let text = $o[n..].iter().chain(&self.items[m..]);
                    self.hole_text.extend(text.map(|t| (i, t.clone())));
                }
            }
        }
    };
}

holes! { |o, d|
    loop_stmt 370 [Linear, ExplicitDrop] (o, d, true);
    with_sched 556 [Bound, Conform] (o, d);
    with_reenter 185 [Bound] (o, d);
    with_onabort_resume 185 [OnAbort, Bound] (o, d);
    install_cycle 56 [Bound] (o);
    with_die_callback 130 [Conform, Bound, Envelope] (o, d);
    resume_value 370 [Escape, HandOut, SharedState] (o, d);
    clause_value_param 74 [HandOut, Escape] (o, d);
    unlent_shared_item 30 [HandOut] (o);
    handed_maybe_moved 56 [HandOut, Escape, Store] (o);
    value_frame_literal 30 [HandOut, Escape] (o);
    resume_answer_store 30 [Store, HandOut, Escape] (o);
    clause_portable_callback 30 [Escape, HandOut, Spawn] (o);
    abort_value 30 [Escape, HandOut] (o, d);
    cancelled_answer 30 [Type] (o);
    answer_unfixed 30 [Type] (o);
    element_of_result 30 [Loan] (o);
    field_elements_written 30 [Loan] (o);
    closure_fact_lent 30 [EntryFact] (o);
    handout_mut_field 30 [HandOut] (o);
    handler_state_box 30 [Store, Escape] (o);
    param_referent_dies 74 [Store, Escape] (o);
    stored_reassigned_param 44 [Store, Escape] (o);
    abort_path_copy 67 [Escape] (o, d);
    release_then_spin 56 [Escape] (o);
    forget_box 130 [ExplicitDrop] (o);
    oncecell_field_borrow 30 [UnsafeScope] (o);
    keep_store_behind_ref 30 [Store, ShapeStable] (o);
    box_in_region 64 [RegionRef, Home] (o);
    owner_reassign 185 [Type, Escape] (o, d);
    sibling_identity 185 [Escape] (o);
    tracked_peer 185 [RegionRef] (o);
    loan_delta_inst 296 [Loan] (o, d);
    with_field_loan 65 [Loan] (o);
    finally_self_borrow 120 [Loan] (o);
    finally_own_free 40 [Escape] (o);
    migrate_borrow 370 [Migrate, Spawn] (o);
    migrate_loop_first 56 [Migrate] (o);
    migrate_extern 74 [Migrate] (o);
    migrate_glue 111 [Migrate] (o);
    alias_clause_reentry 65 [Loan, NoReentry] (o);
    migrate_clause 120 [Migrate] (o);
    resume_pin_callback 74 [Migrate] (o);
    migrate_finally 111 [Migrate] (o, d);
    guard_loan_end 30 [OnAbort, Loan, Escape] (o);
    guard_rebound_race 30 [OnAbort, Spawn] (o);
    pool_payload_owner 99 [Bound, Escape, Loan] (o);
    destroy_caps_free 78 [DropRow, Loan] (o);
    destroy_pool 52 [DropRow] (o);
    migrate_implicit 185 [Migrate] (o);
    terminal_spin 185 [Conform, Bound] (o, d);
    loan_resume 370 [Loan] (o);
    glue_cap_regions 56 [Home] (o);
    glue_effect_arg_region 58 [Home] (o);
    unseen_glue 30 [TypeBound, Bound, DropRow, Migrate] (o);
    exit_stmt 370 [Escape] (o);
    cont_boundary 370 [ContCapture] (o, d);
    binder_names 56 [Name, Type] (o);
    binder_ends 130 [Escape, Held, Spawn] (o);
    release_list_views 370 [Type, GenCheck] (o);
    owner_field_order 65 [Owner, Escape] (o);
    activate_owned_struct 30 [Home, Name] (o);
    owned_struct_crosses 30 [Escape] (o);
    generic_field_after_owner 110 [Owner, Escape] (o);
    self_field_after_release 30 [Escape] (o);
    generic_local_after_release 30 [Escape] (o);
    fields_lent 30 [Migrate, Par, Escape, Loan] (o);
    init_exit 185 [Init, Edge] (o, d);
    init_for 185 [Init, Move] (o, d);
    canon_row_free 39 [Canon, DropRow, TypeBound] (o);
    glue_carried_region 36 [DropRow] (o);
    canon_row_alloc 30 [Canon] (o);
    canon_row_cap_args 30 [Canon] (o);
    canon_handled_regions 30 [Canon] (o);
    glue_drops_bound 38 [DropRow] (o, d);
    state_place_write 185 [Invariant, UnsafeScope, Type] (o, d);
    dyn_box 370 [Dyn] (o);
    dyn_marked 185 [Dyn, Escape, Loan] (o);
    owner_cap_instance 46 [Bound] (o);
    shared_owner_inside_field 42 [Spawn] (o);
    shared_owner_field 30 [Par, Spawn] (o);
    owner_alloc_race 30 [Par, Spawn, Owner] (o);
    owner_backing_thread 30 [Owner, Spawn] (o);
    closure_own_cap 30 [Envelope, Edge] (o);
    closure_store_write 32 [Loan, ClosureBorrow] (o);
    closure_write_under_loan 30 [Loan, ClosureBorrow] (o);
    closure_loop_loan 30 [Loan] (o);
    fact_after_test 185 [OverflowFact, EntryFact, FieldLoop] (o);
    owner_inner_loan 56 [Bound, Loan] (o);
    fn_cap_region_sites 39 [Home] (o);
    generic_owner_loan 32 [Loan] (o);
    fn_cap_unwritten_region 30 [Home] (o);
    handler_two_caps 30 [Home] (o);
    owner_release_loan 30 [Loan] (o);
    handout_frame_use 46 [HandOut, Escape, ContCapture] (o);
    par_child_mut 30 [Par, Spawn] (o);
    par_alias_write 30 [Par] (o);
    par_index_store 30 [Escape] (o);
    canonical_generic_consumer 30 [Canonical] (o);
    canonical_ref_write 30 [Spawn, OnAbort] (o);
    closure_abort_store 30 [Loan, OnAbort, ClosureBorrow] (o);
    elem_borrow_write 30 [Loan, Escape, OnAbort] (o, d);
    operand_type_range 30 [OverflowFact] (o);
    alias_carried_supply 30 [BoundSupply] (o);
    alias_carried_state 30 [BoundSupply] (o);
    alias_carried_capture 30 [BoundSupply] (o);
    alias_carried_slots 30 [BoundSupply, FrameAlloc] (o);
    elem_footprint_write 30 [Loan] (o);
    mut_behind_write 30 [Loan] (o);
    field_binder_glue 30 [TypeBound] (o);
    alias_include_prelude 30 [Residual] (o);
    realtime_param_owner 30 [Owner, BoundSupply] (o);
    terminal_backing_handed 30 [Bound, Conform] (o);
    op_borrowed_owner 30 [BoundSupply, Residual] (o);
    answer_within_owner 30 [BoundSupply, Residual] (o);
    state_deep_owner 30 [BoundSupply, Residual] (o);
    bounded_param_row 30 [BoundSupply] (o);
    bounded_generic_destroy 30 [BoundSupply] (o);
    bounded_buf_destroy 30 [Residual, GroundCharge] (o);
    realtime_owner_token 30 [BoundSupply] (o);
    root_bounded_main 30 [BoundSupply] (o);
    within_slots_backing 30 [FrameAlloc, Residual] (o);
    within_free_handed 30 [BoundSupply] (o);
    within_tail_drive 30 [FrameAlloc, Residual] (o);
    held_task_repeat 40 [Held, Move] (o);
    held_task_other_edge 40 [Held, Bound] (o);
    held_task_callback 40 [Held, Bound, Envelope] (o);
    op_edges_limit 30 [Envelope] (o);
    child_frame_thread 30 [FrameAlloc, Migrate] (o);
    child_frame_closure_chain 30 [Migrate, FrameAlloc] (o);
    inst_field_write 30 [Loan] (o);
    handle_mut_write 30 [Loan, Type] (o);
    handle_holder_write 30 [Loan, Type] (o);
    handle_holder_callee 30 [Loan, Type] (o);
    box_temp_field 30 [ExplicitDrop, Type] (o);
    generic_mut_handed 30 [Loan] (o);
    received_deep_write 30 [Loan, Type] (o);
    received_elem_write 30 [Loan] (o);
    shared_ends_mut 40 [Loan] (o);
    use_ends_reborrow 40 [Loan] (o);
    received_mut_moved 30 [Loan] (o);
    reborrow_into_holder 30 [Loan, Type] (o);
    release_glue 40 [Loan] (o);
    handle_field_borrow 30 [Loan] (o);
    lent_ended_use 30 [Loan] (o);
    received_handle_runner 30 [Loan, Type] (o);
    received_exit 30 [Loan, Type] (o);
    received_recursive_generic 30 [Loan] (o);
    carried_store 30 [BoundSupply, Owner, Envelope, Residual] (o);
    canon_callee_pool 30 [Canon, DropRow] (o);
    drops_alloc_pool 30 [DropRow, TypeBound] (o);
    type_walk_cycle 30 [Loan, ShapeStable, Type] (o);
    handle_copy_write 30 [Loan, Type] (o);
    received_deep_chain 30 [Loan, Type] (o);
    closure_record_write 30 [Loan, Type] (o);
    child_installs_over 30 [FrameAlloc, Spawn] (o);
    child_owner_backing 30 [Spawn] (o);
    self_mut_field_write 30 [Loan] (o);
    field_loop_write 30 [Type] (o);
    field_binder_capture 30 [Name] (o);
    owned_cell_replace 30 [Type] (o);
    state_lend_reborrow 30 [Escape, Loan] (o);
    own_finally_result 30 [Loan] (o);
    rc_holder_replace 30 [Loan] (o);
    mut_copy_reborrow 30 [Loan] (o);
    shared_cell_borrow 30 [Loan, SharedState] (o);
    two_phase_repoint 30 [Loan] (o);
    state_slot_loan 30 [Loan] (o);
    value_holds_both 30 [Loan] (o);
    callee_tells 30 [Loan, Store] (o);
    lock_writes_past 30 [Loan] (o);
    lock_stores_past 30 [Loan] (o);
    lent_past_name 30 [Loan] (o);
    value_comes_out 30 [Loan] (o);
    glue_refill_loop 30 [ExplicitDrop] (o);
    delta_state_cap 30 [Loan] (o);
    state_handle_payload 30 [Loan, Spawn] (o);
    state_owner_thread 90 [Migrate] (o);
    strict_crossing 56 [Migrate] (o);
    proved_dividend_unread 30 [OverflowFact] (o);
    entry_two_mut 185 [EntryFact] (o);
    ensures_literal_write 30 [EnsureFact] (o);
    compare_operand_write 30 [OverflowFact, EnsureFact] (o);
    inst_alias_reentry 60 [NoReentry] (o);
    glue_alias_reentry 40 [NoReentry, Loan] (o);
    installed_alias_reentry 40 [NoReentry] (o);
    guarded_slot_abort 30 [Escape, Bound] (o);
    release_writes_fact 30 [EntryFact] (o);
    owner_handed_writes 30 [Spawn, EntryFact] (o);
    cap_beside_writer 30 [Spawn, EntryFact] (o);
    shared_reentry 40 [NoReentry] (o);
    owner_over_loan 30 [Loan] (o);
    array_range_escape 30 [Escape, Loan] (o);
    self_loan_escape 30 [Escape, Loan] (o);
    self_reborrow_escape 30 [Loan, Escape] (o);
    self_reborrow_behind_mut 30 [Loan] (o);
    mut_of_holder 30 [Loan] (o);
    generic_hand_back 30 [Loan] (o);
    glue_write_beside 40 [Spawn] (o);
    with_beside_ref_write 30 [Spawn, Escape] (o);
    variant_view_loan 30 [Loan] (o);
    generic_owner_bounded 30 [BoundSupply] (o);
    supplied_narrower_param 30 [BoundSupply] (o);
    generic_field_owner_bounded 30 [BoundSupply] (o);
    pool_read_out 40 [Escape, Store] (o);
    lock_read_out 30 [Escape, Store] (o);
    lock_holder_callee 30 [Loan, Escape, Store] (o);
    glue_peer_borrow 60 [RegionRef, Escape] (o);
    abort_value_migrates 60 [Migrate, Bound] (o);
    dyn_call_cap_region 30 [Home] (o);
    out_param_named 30 [Init] (o);
    canon_other_param 30 [Escape] (o);
    owner_arg_region 30 [Home] (o);
    owner_brand_lent 30 [Name, Home] (o);
    task_region_handle 40 [Spawn, Escape] (o);
    region_handing 40 [Spawn] (o);
    capability_handing 40 [Spawn] (o);
    generic_handler_writes 40 [Spawn] (o);
    operand_through_holder 30 [Loan] (o);
    field_origin_storage 30 [Loan, Escape] (o);
    mut_beside_shared 30 [Loan] (o);
    holder_call_result 30 [Loan] (o);
    shared_holder_freeze 30 [Loan] (o);
    finally_move_result 30 [Loan] (o);
}

impl<S: Source> Gen<S> {
    /// A field read out of a temporary box holding a box or a borrow,
    /// `(new[al] (new[al] N { x: v })).x` or `(new[al] (&n)).x`, which auto-dereferences
    /// through both: the first drops two boxes undestroyed (W-ExplicitDrop clause 4), the second
    /// dereferences a borrow through no place (W-Type clause 6; decision 6630, where both were
    /// accepted and the run ended ill-formed). The neighbour binds the box, reads `b.x` and
    /// destroys it (A-mut-gate-box-of-box-frees-both).
    fn box_temp_field(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        self.need("N");
        let [b, n, t] = ["bb", "bn", "bt"].map(|p| self.fresh(p));
        let v = self.simple_int().code;
        let boxed = format!("new[{al}] (new[{al}] N {{ x: {v} }})");
        out.push(match self.rng.below(3) {
            0 => format!("let {t} = ({boxed}).x;"),
            1 => format!("let {n} = N {{ x: {v} }}; let {t} = (new[{al}] (&{n})).x;"),
            _ => format!("let {b} = {boxed}; let {t} = {b}.x; destroy[{fr}] {b};"),
        });
        self.let_val(out, Ty::Int, Val::int(t), 0.0);
    }

    /// A `cross` executor's `spawn` clause making its `held` argument a task more than once:
    /// with `task(f)` in each branch of a `par` over two branches, directly, under a one-branch
    /// `par` or through a `let`, or at the head of a `loop` that runs twice, the task writing
    /// through a captured `&mut` or consuming a linear value its literal moved in
    /// (R-exec-held-par-two-branches, -par-moved-capture, R-exec-held-loop-takes-twice; decision
    /// 12800). The neighbours make it once: before the `par`, in a one-branch `par`, in a `loop`
    /// that breaks after it (A-exec-held-par-task-before, -par-one-branch, -loop-take-break).
    fn held_task_repeat(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let th = self.root_cap(CapK::Threads);
        // `T` is the take; the last two shapes need no `Threads`.
        let shapes = [
            "par[th] i in 0..2 { T }",
            "par[th] i in 0..2 { par[th] j in 0..1 { T } }",
            "let n = 2; par[th] i in 0..n { let t = task(f); slot_push_ready(self.s, t) }",
            "par[th] i in 0..1 { T }",
            "T; par[th] i in 0..2 { () }",
            "let c = 0; loop { T; if c == 1 { break } else { () }; c = c +% 1 }",
            "loop { T; break }",
        ];
        let shape = match th {
            Some(_) => self.rng.pick(&shapes),
            None => self.rng.pick(&shapes[5..]),
        };
        let clause = shape.replace('T', "slot_push_ready(self.s, task(f))");
        let drain = "loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }";
        let (caps, args, fin) = match &th {
            Some(th) => (
                "[th: Threads]",
                format!("[{th}]"),
                format!("par[th] i in 0..2 {{ {drain} }}"),
            ),
            None => ("", String::new(), drain.to_string()),
        };
        let (e, h, n) = (self.fresh("Ex"), self.fresh("Ht"), self.fresh("n"));
        self.items.push(format!(
            "effect {e} {{ tail op spawn(f: held fn() -> Unit) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}{caps}(s: Slots[Unit, once]) for {e} shared strict cross {{ tail spawn(f: fn() -> Unit) {{ {clause} }} finally {{ {fin}; slot_drop(self.s) }} }}"
        ));
        if self.chance(0.5) {
            let (l, x) = (self.fresh("L"), self.fresh("x"));
            self.items.push(format!("struct {l}: linear {{ v: Int }}"));
            out.push(format!("let {x} = {l} {{ v: 1 }};"));
            out.push(format!(
                "with {n} = {h}{args}(slots[{al}]()) {{ {n}.spawn(move({x} on_abort {{ discard {x} }}) || -> Unit {{ discard {x} }}) }};"
            ));
            return;
        }
        let (b, p) = (self.fresh("b"), self.fresh("p"));
        out.push(format!("let {b} = 0; let {p} = &mut {b};"));
        out.push(format!(
            "with {n} = {h}{args}(slots[{al}]()) {{ {n}.spawn(|| -> Unit {{ *{p} = *{p} +% 1 }}) }};"
        ));
        self.bind_int(out, "x", &b);
    }

    /// A task handed to a capability parameter `t` that takes an edge to another handler
    /// (decision 12940): a `fallible` or `once` op of capability parameter `p`, performed
    /// directly or through a callee, which the caller installs outside `t`'s `with` with a
    /// clause that aborts or cancels (R-held-task-aborts-through-param,
    /// -cancelled-through-param). The neighbours perform on the executor's own `fallible` op,
    /// install the handler inside the task, or supply a `p` whose clause is `tail`
    /// (A-held-task-aborts-through-executor, -handles-inside, -param-never-aborts).
    fn held_task_other_edge(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, h, op, oh, g, f) = (
            self.fresh("Ex"),
            self.fresh("Ht"),
            self.fresh("Op"),
            self.fresh("Ho"),
            self.fresh("g"),
            self.fresh("f"),
        );
        let (tn, pn, c) = (self.fresh("t"), self.fresh("p"), self.fresh("c"));
        let drain = "loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }";
        self.items.push(format!(
            "effect {e} {{ tail op spawn(f: held fn() -> Unit) -> Unit; fallible op stop() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}(s: Slots[Unit, once]) for {e} shared strict cross {{ tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }} fallible stop() {{ abort(()) }} finally {{ {drain}; slot_drop(self.s) }} }}"
        ));
        let (kind, clause) = match self.rng.below(2) {
            0 => ("fallible", "fallible go() { abort(()) }"),
            _ => ("once", "once go() cont k { cancel k }"),
        };
        let variant = self.rng.below(5);
        let clause = if variant == 4 {
            "tail go() { () }"
        } else {
            clause
        };
        self.items
            .push(format!("effect {op} {{ {kind} op go() -> Unit; }}"));
        self.items
            .push(format!("handler {oh} for {op} {{ {clause} }}"));
        self.items
            .push(format!("fn {g}[{c}: {op}]() -> Unit {{ {c}.go() }}"));
        let (body, takes_p) = match variant {
            0 | 4 => (format!("{pn}.go()"), true),
            1 => (format!("{g}[{pn}]()"), true),
            2 => (format!("{tn}.stop()"), false),
            _ => (format!("with q = {oh} {{ q.go() }}"), false),
        };
        let (params, args) = match takes_p {
            true => (format!(", {pn}: {op}"), format!(", {pn}")),
            false => (String::new(), String::new()),
        };
        let n = self.fresh("n");
        self.items.push(format!(
            "fn {f}[{tn}: {e} portable migrates cross{params}]({n}: &Atomic[Int]) -> Unit {{ {tn}.spawn(|| -> Unit {{ {body}; let o = fetch_add({n}, 1, SeqCst); () }}) }}"
        ));
        let x = self.fresh("a");
        out.push(format!("let {x} = atomic(0);"));
        let call = format!("with {tn} = {h}(slots[{al}]()) {{ {f}[{tn}{args}](&{x}); () }}");
        out.push(match takes_p {
            true => format!("with {pn} = {oh} {{ {call}; () }};"),
            false => format!("{call};"),
        });
        self.bind_int(out, "x", format!("atomic_load(&{x}, SeqCst)"));
    }

    /// A task calling a callback parameter `g` of the code handing it over (decisions 13070,
    /// 13071): `g`'s literal captures a local of the executor's `with`, directly or two calls
    /// up, or performs a `tail` op on a handler installed inside it, so the task runs after
    /// what `g` captures ended (R-held-task-callback-captures-end, -two-calls-up,
    /// -tail-between); or, forked through a scope, `g` aborts through a handler between the
    /// executor and the scope, past the task's base (R-held-scope-callback-aborts). The
    /// neighbours capture a local bound before the executor, or fork in the callee's own scope,
    /// which joins before it returns (A-held-task-callback-captures-outlive,
    /// A-held-scope-callback-par-for).
    fn held_task_callback(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, h, fk, sc) = (
            self.fresh("Ex"),
            self.fresh("Ht"),
            self.fresh("Fk"),
            self.fresh("Sc"),
        );
        let (op, oh, f, f2, g) = (
            self.fresh("Op"),
            self.fresh("Ho"),
            self.fresh("f"),
            self.fresh("f"),
            self.fresh("g"),
        );
        let (tn, sn, pn, x) = (
            self.fresh("t"),
            self.fresh("s"),
            self.fresh("p"),
            self.fresh("a"),
        );
        self.items.push(format!(
            "effect {e} {{ tail op open() -> Group; tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit; linear op join(g: &Group) -> Unit; tail op close(g: Group) -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }}"
        ));
        let drain = "loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else if slot_joined_parked(self.s) { let k = slot_take_joined_parked(self.s); cancel k } else { break } }";
        self.items.push(format!(
            "handler {h}(s: Slots[Unit, once]) for {e} shared strict cross {{ tail open() {{ slot_group(self.s) }} tail spawn_in(g: &Group, f: fn() -> Unit) {{ slot_push_ready(self.s, task_in(g, f)) }} linear join(g: &Group) cont k {{ slot_group_join(self.s, g, k) }} tail close(g: Group) {{ slot_group_close(self.s, g) }} tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }} finally {{ {drain}; slot_drop(self.s) }} }}"
        ));
        self.items.push(format!(
            "effect {fk} {{ tail op fork(f: held fn() -> Unit) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {sc}[t: {e} portable migrates cross](g: Group) for {fk} shared cross {{ tail fork(f: fn() -> Unit) {{ t.spawn_in(&self.g, f) }} finally {{ t.join(&self.g); t.close(self.g) }} }}"
        ));
        self.items.push(format!(
            "effect {op} {{ tail op t0() -> Unit; fallible op go() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {oh} for {op} {{ tail t0() {{ () }} fallible go() {{ abort(()) }} }}"
        ));
        let exec = format!("{tn}: {e} portable migrates cross");
        let cb = format!("{g}: fn() -> Unit portable");
        let variant = self.rng.below(6);
        let task = match variant {
            4 => format!("{sn}.fork(|| -> Unit {{ {g}() }})"),
            5 => format!(
                "with {sn} = {sc}[{tn}]({tn}.open()) {{ {sn}.fork(|| -> Unit {{ {g}() }}); () }}"
            ),
            _ => format!("{tn}.spawn(|| -> Unit {{ {g}() }})"),
        };
        let caps = match variant {
            4 => format!("{sn}: {fk}"),
            _ => exec.clone(),
        };
        self.items
            .push(format!("fn {f}[{caps}]({cb}) -> Unit {{ {task} }}"));
        let callee = match variant {
            2 => {
                self.items.push(format!(
                    "fn {f2}[{exec}]({cb}) -> Unit {{ {f}[{tn}]({g}) }}"
                ));
                &f2
            }
            _ => &f,
        };
        let lit = format!("|| -> Unit {{ let o = fetch_add(&{x}, 1, SeqCst); () }}");
        let with = format!("with {tn} = {h}(slots[{al}]())");
        out.push(match variant {
            1 => format!("let {x} = atomic(0); {with} {{ {callee}[{tn}]({lit}); () }};"),
            3 => format!(
                "{with} {{ with {pn} = {oh} {{ {callee}[{tn}](|| -> Unit {{ {pn}.t0() }}); () }}; () }};"
            ),
            4 => format!(
                "{with} {{ with {pn} = {oh} {{ with {sn} = {sc}[{tn}]({tn}.open()) {{ {callee}[{sn}](|| -> Unit {{ {pn}.go() }}); () }}; () }}; () }};"
            ),
            _ => format!("{with} {{ let {x} = atomic(0); {callee}[{tn}]({lit}); () }};"),
        });
        if variant == 1 {
            self.bind_int(out, "x", format!("atomic_load(&{x}, SeqCst)"));
        }
    }

    /// An op parameter declared `within edges {…}` or `within realtime`, supplied a closure
    /// taking an edge the limit excludes (decisions 13745, 13746): a literal suspending to a
    /// handler outside the op's (R-envelope-op-edges-limit), a `let`-bound one aborting through
    /// a `fallible` op, a callback passed on by a function (-passed-on), a literal whose nested
    /// closure suspends (R-envelope-trait-op-edges-limit's edge). The neighbours take no edge,
    /// one handed to a `once` clause that calls it before its `resume`
    /// (A-envelope-op-edges-limit-once-calls).
    fn op_edges_limit(&mut self, out: &mut Vec<String>) {
        let (e, h, y, hy, a, ha) = (
            self.fresh("El"),
            self.fresh("Hl"),
            self.fresh("Yl"),
            self.fresh("Hy"),
            self.fresh("Al"),
            self.fresh("Ha"),
        );
        let (hn, zn, an, pass, c) = (
            self.fresh("h"),
            self.fresh("z"),
            self.fresh("a"),
            self.fresh("pass"),
            self.fresh("c"),
        );
        let variant = self.rng.below(6);
        let limit = match variant {
            1 | 2 => "edges {S}",
            3 => "realtime",
            _ => "edges {}",
        };
        let (kind, clause) = match variant {
            5 => ("once", "cont k { let v = f(); resume k(v) }"),
            _ => ("tail", "{ f() }"),
        };
        self.items.push(format!(
            "effect {e} {{ {kind} op go(f: fn() -> Int within {limit}) -> Int; }}"
        ));
        self.items.push(format!(
            "handler {h} for {e} shared {{ {kind} go(f: fn() -> Int) {clause} }}"
        ));
        self.items
            .push(format!("effect {y} {{ once op y() -> Int; }}"));
        self.items.push(format!(
            "handler {hy} for {y} {{ once y() cont k {{ resume k(1) }} }}"
        ));
        self.items
            .push(format!("effect {a} {{ fallible op ab() -> Int; }}"));
        self.items.push(format!(
            "handler {ha} for {a} {{ fallible ab() {{ abort(7) }} }}"
        ));
        let body = match variant {
            0 => format!("{hn}.go(|| -> Int {{ {zn}.y() }})"),
            1 => format!("{{ let {c} = || -> Int {{ {an}.ab() }}; {hn}.go({c}) }}"),
            2 => {
                self.items.push(format!(
                    "fn {pass}[{hn}: {e}](g: fn() -> Int) -> Int {{ {hn}.go(g) }}"
                ));
                format!("{pass}[{hn}](|| -> Int {{ {an}.ab() }})")
            }
            3 => format!("{hn}.go(|| -> Int {{ let g = || -> Int {{ {zn}.y() }}; g() }})"),
            _ => format!("{hn}.go(|| -> Int {{ 2 }})"),
        };
        out.push(format!(
            "with {zn} = {hy} {{ with {an} = {ha} {{ with {hn} = {h} {{ let r = {body}; () }}; 1 }}; () }};"
        ));
    }

    /// `main` bounded, so the root is the caller that hands its capabilities (decision 5980):
    /// the hole variants bound it by `realtime` or `ground { halt, diverge }`, which the root's
    /// rows exceed (R-BoundSupply clause 1), and allocate on the `Alloc` in scope, the root heap
    /// unless a handler stands in for it; the neighbour's bound admits every root row.
    fn root_bounded_main(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (q, v) = (self.fresh("Q"), self.fresh("v"));
        let bound = match self.rng.below(3) {
            0 => "realtime",
            1 => "ground { halt, diverge }",
            _ => "ground { heap, block, io, halt, thread, diverge }",
        };
        self.main_bound = Some(bound);
        // R-BoundSupply lands in `main`'s header (`program`), which is this production's too.
        let header = format!("fn main[]() -> Int within {bound} {{");
        (self.hole_text).push((Hole::root_bounded_main as usize, header));
        self.items.push(format!("struct {q}: forget {{ x: Int }}"));
        out.push(format!(
            "{{ let {v} = new[{al}] {q} {{ x: 1 }}; forget {v} }};"
        ));
    }

    /// An executor over a `Slots` table on the `Alloc` in scope whose clause or `finally` runs a
    /// `within names only {}` block (decision 6300): the hole variants make the task there
    /// (`task(f)` takes a frame chunk), open a slot (`slot_new` grows the slot array) or drop
    /// the table (`slot_drop` releases it), each through the table's backing, which the
    /// handler's code charges as `Alloc` or `Free` (R-FrameAlloc clause 1); the neighbour makes
    /// the task outside the block and only pushes it there.
    fn within_slots_backing(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, h, x) = (self.fresh("Exec"), self.fresh("Ex"), self.fresh("x"));
        let quiet = "within names only {} edges {}";
        let (push, open, drop) = (
            "push(self.q, task(f))",
            "let w = slot_new(self.s);",
            "slot_drop(self.s)",
        );
        let (spawn, fin) = match self.rng.below(4) {
            0 => (
                format!("{quiet} {{ {push} }}"),
                format!("drop_empty(self.q); {drop}"),
            ),
            1 => (
                push.to_string(),
                format!("{quiet} {{ {open} () }}; drop_empty(self.q); {drop}"),
            ),
            2 => (
                push.to_string(),
                format!("{open} drop_empty(self.q); {quiet} {{ {drop} }}"),
            ),
            _ => (
                format!("let t = task(f); {quiet} {{ push(self.q, t) }}"),
                format!("{open} drop_empty(self.q); {drop}"),
            ),
        };
        self.items.push(format!(
            "effect {e} {{ tail op spawn(f: held fn() -> Unit) -> Unit; tail op kick() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}(s: Slots[Unit, once], mut q: Queue[Unit, once]) for {e} shared cross {{ tail spawn(f: fn() -> Unit) {{ {spawn} }} tail kick() {{ let k = pop(self.q); resume k(()) }} finally {{ {fin} }} }}"
        ));
        out.push(format!(
            "with {x} = {h}(slots[{al}](), queue()) {{ {x}.spawn(|| -> Unit {{ () }}); {x}.kick() }};"
        ));
    }

    /// An arena over a handler of `Alloc` whose `free` performs a program effect, handed to a
    /// function that releases it (decision 6301): the hole variants release it inside `within
    /// names only {Free}`, or in a function bounded by it, whose names admit the release's
    /// `Free` but not the backing's row (R-BoundSupply clauses 2, 4, 7); the neighbour releases
    /// it outside its block.
    fn within_free_handed(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (pe, ph, ld, q) = (
            self.fresh("Ping"),
            self.fresh("Pinger"),
            self.fresh("Loud"),
            self.fresh("Q"),
        );
        let (f, pg, b, a, n) = (
            self.fresh("rel"),
            self.fresh("pg"),
            self.fresh("b"),
            self.fresh("a"),
            self.fresh("n"),
        );
        self.items.push(format!("struct {q}: forget {{ x: Int }}"));
        self.items
            .push(format!("effect {pe} {{ tail op ping() -> Unit; }}"));
        self.items.push(format!(
            "handler {ph} for {pe} shared {{ tail ping() {{ () }} }}"
        ));
        self.items.push(format!(
            "handler {ld}[up: Alloc, pg: {pe}]() for Alloc shared region up {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(p: Mem[_]) {{ pg.ping(); up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        self.items.push(match self.rng.below(3) {
            0 => format!(
                "fn {f}(s: Arena) -> Int {{ within names only {{Free}} {{ destroy s }}; 0 }}"
            ),
            1 => format!("fn {f}(s: Arena) -> Int within names only {{Free}} {{ destroy s; 0 }}"),
            _ => format!(
                "fn {f}(s: Arena) -> Int {{ destroy s; within names only {{Free}} {{ 0 }} }}"
            ),
        });
        out.push(format!(
            "with {pg} = {ph} {{ with {b} = {ld}[{al}, {pg}]() {{ let {a} = arena[{b}](); with {a} {{ let v = new[{a}.alloc] {q} {{ x: 1 }}; forget v }}; let {n} = {f}({a}); () }} }};"
        ));
    }

    /// A handler over the `Alloc` in scope one of whose clauses resumes outside its tail
    /// position, so the runs its drive loop makes take frame chunks (decision 6302): the hole
    /// variant ends another clause in a `within names only {}` block whose value is its tail
    /// `resume`, which gives the chunk back there (R-FrameAlloc clause 7); the neighbour's
    /// block ends before the `resume`.
    fn within_tail_drive(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (pe, h, x, n) = (
            self.fresh("Tw"),
            self.fresh("Td"),
            self.fresh("x"),
            self.fresh("n"),
        );
        let body = if self.chance(0.5) {
            "within names only {} edges {} { resume k(()) }"
        } else {
            "within names only {} edges {} { () }; resume k(())"
        };
        self.items.push(format!(
            "effect {pe} {{ once op a() -> Unit; once op b() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}[al: Alloc] for {pe} {{ once a() cont k {{ let r = resume k(()); r }} once b() cont k {{ {body} }} }}"
        ));
        out.push(format!(
            "let {n} = with {x} = {h}[{al}] {{ {x}.a(); {x}.b(); 1 }};"
        ));
    }

    /// A `realtime` function handed an owner over an `Alloc` in scope, whose backing it cannot
    /// see (decisions 5420, 5421): the hole variants place a value in it with `alloc_ref` or
    /// `leak_ref`, lend it to a helper that does, destroy it or hand it to a helper that does
    /// (R-Owner clause 7: `Alloc` or `Free`, which `realtime` excludes); the neighbour only
    /// names it.
    fn realtime_param_owner(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (f, g, a, n) = (
            self.fresh("rto"),
            self.fresh("place"),
            self.fresh("a"),
            self.fresh("n"),
        );
        let lent =
            |body: &str| format!("fn {f}(a: &mut Arena) -> Int within realtime {{ {body} }}");
        let call = format!("{{ let {a} = arena[{al}](); let {n} = {f}(&mut {a}); destroy {a} }};");
        let (item, stmt) = match self.rng.below(6) {
            0 => (lent("let q = alloc_ref(*a, 1); 1"), call),
            1 => (lent("let q = leak_ref(*a, 1); 1"), call),
            2 => {
                let helper =
                    format!("fn {g}(a: &mut Arena) -> Int {{ let q = alloc_ref(*a, 1); 1 }}");
                self.items.push(helper);
                (lent(&format!("{g}(a)")), call)
            }
            3 => (
                format!("fn {f}(p: Pool[Int]) -> Int within realtime {{ destroy p; 1 }}"),
                format!("let {n} = {f}(pool[{al}]());"),
            ),
            4 => {
                let helper = format!("fn {g}(p: Pool[Int]) -> Int {{ destroy p; 1 }}");
                self.items.push(helper);
                (
                    format!("fn {f}(p: Pool[Int]) -> Int within realtime {{ {g}(p) }}"),
                    format!("let {n} = {f}(pool[{al}]());"),
                )
            }
            _ => (lent("1"), call),
        };
        self.items.push(item);
        out.push(stmt);
    }

    /// A `terminal` clause running the backing of an arena whose `alloc` clause loops, or in
    /// the neighbour forwards (decisions 6842–6844, 6964): an arena op argument allocated
    /// through, or a closure argument allocating through an arena it captures or that a helper
    /// was handed by `&mut` (decision 6965). One the clause was handed is out of view, its rows
    /// unseen (R-Conform clause 6). The clause sometimes leaves what it was handed alone.
    fn terminal_backing_handed(&mut self, out: &mut Vec<String>) {
        let (Some(pr), Some(al)) = (self.cap(CapK::Process), self.cap(CapK::Alloc)) else {
            return;
        };
        let (k, f, l, x) = (
            self.fresh("Die"),
            self.fresh("Fail"),
            self.fresh("l"),
            self.fresh("x"),
        );
        let looped = if self.chance(0.7) { "loop { }" } else { "()" };
        let uses = self.chance(0.8);
        let c = self.coin_or_true();
        if self.chance(0.5) {
            // A closure argument of the `terminal` op allocating through an arena it captures,
            // or that a helper was handed by `&mut` (decision 6965).
            let (s, sp, a, md) = (
                self.fresh("S"),
                self.fresh("Spin"),
                self.fresh("a"),
                self.fresh("mid"),
            );
            let alloc = if looped == "()" {
                "up.alloc(l)"
            } else {
                looped
            };
            self.items.push(format!("struct {s}: forget {{ v: Int }}"));
            self.items.push(format!(
                "handler {sp}[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {alloc} }} tail free(m: Mem[_]) {{ up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
            ));
            self.items.push(format!(
                "effect {k} {{ terminal op die(f: fn() -> Int) -> !; }}"
            ));
            let call = if uses { "let y = f(); " } else { "" };
            self.items.push(format!(
                "handler {f}[p: Process] for {k} {{ terminal die(f: fn() -> Int) {{ {call}p.abort() }} }}"
            ));
            let perform = if self.chance(0.5) {
                format!("{x}.die(|| -> Int {{ let q = alloc_ref({a}, {s} {{ v: 1 }}); 1 }})")
            } else {
                self.items.push(format!(
                    "fn {md}[d: {k}](m: &mut Arena) -> Unit {{ d.die(|| -> Int {{ let q = alloc_ref(*m, {s} {{ v: 1 }}); 1 }}) }}"
                ));
                format!("{md}[{x}](&mut {a})")
            };
            out.push(format!(
                "if {c} {{ with {l} = {sp}[{al}] {{ let {a} = arena[{l}](); with {x} = {f}[{pr}] {{ {perform} }}; destroy {a} }} }} else {{ () }};"
            ));
        } else {
            let (s, sp, a, bx) = (
                self.fresh("S"),
                self.fresh("Spin"),
                self.fresh("a"),
                self.fresh("bx"),
            );
            let alloc = if looped == "()" {
                "up.alloc(l)"
            } else {
                looped
            };
            self.items.push(format!("struct {s}: forget {{ v: Int }}"));
            self.items.push(format!(
                "handler {sp}[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {alloc} }} tail free(m: Mem[_]) {{ up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
            ));
            self.items
                .push(format!("effect {k} {{ terminal op die(a: Arena) -> !; }}"));
            let body = match uses {
                true => format!(
                    "let {bx}: Box[a] {s} = with a {{ new[a.alloc] {s} {{ v: 1 }} }}; destroy {bx}; "
                ),
                false => String::new(),
            };
            self.items.push(format!(
                "handler {f}[p: Process] for {k} {{ terminal die(a: Arena) {{ {body}p.abort() }} }}"
            ));
            out.push(format!(
                "if {c} {{ with {l} = {sp}[{al}] {{ let {a} = arena[{l}](); with {x} = {f}[{pr}] {{ {x}.die({a}) }} }} }} else {{ () }};"
            ));
        }
    }

    /// A carrier stored into a holder that bounded code then receives (decisions 7279, 7280): an
    /// arena over a user backing whose clauses call a row-less extern or (the neighbour)
    /// nothing, in a `Buf`, behind `&mut &mut` or behind a borrow field of a by-value struct,
    /// taken out and allocated through by a function bounded by `B`. What the bounded code pops
    /// depends on the stand-in for the carrier its received storage holds, so its summary lists
    /// the parameter (`enters_backings`) and the extent holds the backing's closed clause row
    /// (R-Owner clauses 8, 9; R-BoundSupply clauses 2, 7; R-Residual; R-Envelope).
    fn carried_store(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [bk, bkh, x, bn, app, hd, q, a, v, p] =
            ["bk", "Bk", "poke", "soft", "app", "Hd", "Q", "a", "v", "p"].map(|n| self.fresh(n));
        let act = if self.chance(0.75) {
            self.items
                .push(format!("extern \"C\" fn {x}(a: Int) -> Int {{ a }}"));
            format!("{x}(1);")
        } else {
            String::new()
        };
        self.items.push(format!(
            "handler {bkh}[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {act} up.alloc(l) }} tail free(m: Mem[_]) {{ {act} up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items
            .push(format!("struct {q}: forget copy {{ x: Int }}"));
        self.items.push(format!(
            "limit {bn} = names only {{Alloc, Free}} ground {{heap, block, halt}};"
        ));
        let run = format!("{{ let y = alloc_ref(e, {q} {{ x: 1 }}); destroy e }}");
        let take = |at: &str| {
            format!("match replace(&mut {at}, None<Arena>()) {{ Some(e) => {run}, None => () }}")
        };
        let body = match self.rng.below(3) {
            0 => {
                self.items.push(format!(
                    "fn {app}(pp: &mut &mut Option<Arena>) -> Unit within {bn} {{ {} }}",
                    take("**pp")
                ));
                format!(
                    "let {v} = Some<Arena>({a}); let {p} = &mut {v}; {app}(&mut {p}); destroy {v};"
                )
            }
            1 => {
                self.items
                    .push(format!("struct {hd}: forget {{ p: &mut Option<Arena> }}"));
                self.items.push(format!(
                    "fn {app}(h: {hd}) -> Unit within {bn} {{ {} }}",
                    take("*h.p")
                ));
                format!("let {v} = Some<Arena>({a}); {app}({hd} {{ p: &mut {v} }}); destroy {v};")
            }
            _ => {
                self.items.push(format!(
                    "fn {app}(y: &mut Buf<Arena>[_]) -> Unit within {bn} {{ match buf_pop<Arena>(y) {{ Some(e) => {run}, None => () }} }}"
                ));
                format!(
                    "let {v} = buf_with_capacity<Arena>[{al}](1usize); buf_push<Arena>[{al}](&mut {v}, {a}); {app}(&mut {v}); destroy {v};"
                )
            }
        };
        out.push(format!(
            "with {bk} = {bkh}[{al}] {{ let {a} = arena[{bk}](); {body} }};"
        ));
    }

    /// A generic canonical clause handing its `T` to a callee with a pool of its own (decision
    /// 7304): `g<T>` whose undeclared `U` it destroys with nothing, a closure called by name
    /// doing so, or `g` destroying an `Option<T>`, the declaration fixing `T` at a struct whose
    /// glue needs the trait row's `E`, which the trait row met with `g`'s empty pool lacks
    /// (R-Canon clause 11). The neighbours fix `T` at `Int` or destroy it in the clause
    /// (R-canon-callee-pool, -closure, -option and A-canon-callee-pool-int, -closure).
    fn canon_callee_pool(&mut self, out: &mut Vec<String>) {
        let [e, h, d, g, eff, hp, l, k, c] =
            ["Lg", "LgH", "D", "g", "Poke", "HP", "l", "k", "c"].map(|n| self.fresh(n));
        self.items
            .push(format!("effect {e} {{ tail op lg(n: Int) -> Unit; }}"));
        self.items.push(format!(
            "handler {h} for {e} shared {{ tail lg(n: Int) {{ () }} }}"
        ));
        self.items.push(format!(
            "struct {d}: destruct {{ n: Int }} drop[l: {e}] {{ l.lg(self.n) }}"
        ));
        self.items
            .push(format!("fn {g}<U>(x: U) -> Int {{ destroy x; 0 }}"));
        let body = match self.rng.below(4) {
            0 => format!("{g}<T>(x)"),
            1 => format!("let f = |y: T| -> Int {{ {g}<T>(y) }}; f(x)"),
            2 => format!("{g}<Option<T>>(Some<T>(x))"),
            _ => "destroy x; 0".to_string(),
        };
        let (t, val) = match self.chance(0.6) {
            true => (d.clone(), format!("{d} {{ n: 1 }}")),
            false => ("Int".to_string(), "1".to_string()),
        };
        self.items.push(format!(
            "effect {eff}<Self_> {{ tail op poke(x: Self_) -> Int row {{ {e} }}; }}"
        ));
        self.items.push(format!(
            "handler {hp}<T>[lg: {e}] for {eff}<T> {{ tail poke(x: T) {{ {body} }} }}"
        ));
        self.items.push(format!("canon {eff}<{t}> = {hp}<{t}>;"));
        out.push(format!(
            "with {l} = {h} {{ let {c} = with {k} = canon {eff}<{t}>[{l}] {{ {k}.poke({val}) }}; }};"
        ));
    }

    /// A `drops {a}` naming an `Alloc` instantiated at a struct whose glue takes the `Alloc`
    /// itself (`drop[a: Alloc]`), a function's `T` handed to code whose pool holds only the
    /// `Free` serving its region (a callee's `drops` bound, a handler's, a canonical
    /// declaration's trait row, a closure calling the callee), or `buf_push`'s `T`, whose `Buf`
    /// is then destroyed by such a callee (decision 7307): a `drops` bound's `Alloc` gives the
    /// instance only its `Free` (R-TypeBound clause 7), so the instantiation is R-DropRow. The
    /// neighbours' glue needs only the `Free` (R-drops-alloc-* and A-drops-alloc-*).
    fn drops_alloc_pool(&mut self, out: &mut Vec<String>) {
        let [s, wr, h, f, eff, hp, k, c] =
            ["GA", "Wr", "h", "fa", "Ea", "HE", "k", "c"].map(|n| self.fresh(n));
        let needs_alloc = self.chance(0.7);
        let (glue, fb) = match needs_alloc {
            true => ("a: Alloc", "a"),
            false => ("f: Free", "f"),
        };
        self.items.push(format!(
            "struct {s}: destruct {{ n: Int }} drop[{glue}] {{ () }}"
        ));
        let (decls, args, row) = match self.rng.below(3) {
            0 => ("f: Free", "f", "Free"),
            1 => ("a: Alloc", "a", "Alloc"),
            _ => ("f: Free, a: Alloc", "f, a", "Free, Alloc"),
        };
        let names = args;
        if self.chance(0.2) {
            // The raw-storage route: `Buf`'s glue destroys its elements with its `Free` alone.
            self.items.push(format!(
                "fn {h}<U: drops {{{names}}}>[{decls}](x: U) -> Int {{ destroy x; 0 }}"
            ));
            let root: Vec<&str> = (args.split(", "))
                .map(|n| if n == "a" { "alloc" } else { "fr" })
                .collect();
            out.push(format!(
                "let {k} = buf_with_capacity<{s}>[alloc](1usize); buf_push<{s}>[alloc](&mut {k}, {s} {{ n: 1 }}); let {c} = {h}<Buf<{s}>>[{}]({k});",
                root.join(", ")
            ));
            return;
        }
        let body = match self.rng.below(4) {
            0 => {
                self.items.push(format!(
                    "fn {h}<U: drops {{{names}}}>[{decls}](x: U) -> Int {{ destroy x; 0 }}"
                ));
                format!("{h}<T>[{args}](x)")
            }
            1 => {
                self.items.push(format!(
                    "fn {h}<U: drops {{{names}}}>[{decls}](x: U) -> Int {{ destroy x; 0 }}"
                ));
                format!("let {c} = |y: T| -> Int {{ {h}<T>[{args}](y) }}; {c}(x)")
            }
            2 => {
                self.items.push(format!(
                    "effect {eff}<Self_> {{ tail op ea(x: Self_) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {hp}<U: drops {{{names}}}>[{decls}] for {eff}<U> {{ tail ea(x: U) {{ destroy x; 0 }} }}"
                ));
                format!("with {k} = {hp}<T>[{args}] {{ {k}.ea(x) }}")
            }
            _ => {
                self.items
                    .push(format!("struct {wr}<V>: destruct {{ u: V }}"));
                self.items.push(format!(
                    "effect {eff}<Self_> {{ tail op ea(x: Self_) -> Int row {{ {row} }}; }}"
                ));
                self.items.push(format!(
                    "handler {hp}<U>[{decls}] for {eff}<U> {{ tail ea(x: U) {{ destroy x; 0 }} }}"
                ));
                self.items
                    .push(format!("canon<V> {eff}<{wr}<V>> = {hp}<{wr}<V>>;"));
                format!("with {k} = canon {eff}<{wr}<T>>[{args}] {{ {k}.ea({wr}<T> {{ u: x }}) }}")
            }
        };
        let mut fcaps = vec![fb];
        fcaps.extend(args.split(", ").filter(|a| *a != fb));
        let fdecls: Vec<String> = (fcaps.iter())
            .map(|n| match *n {
                "a" => "a: Alloc".to_string(),
                _ => "f: Free".to_string(),
            })
            .collect();
        self.items.push(format!(
            "fn {f}<T: drops {{{fb}}}>[{}](x: T) -> Int {{ {body} }}",
            fdecls.join(", ")
        ));
        let root: Vec<&str> = (fcaps.iter())
            .map(|n| if *n == "a" { "alloc" } else { "fr" })
            .collect();
        out.push(format!(
            "let {c} = {f}<{s}>[{}]({s} {{ n: 1 }});",
            root.join(", ")
        ));
    }

    /// A copyable struct `Q` and an arena backing `Bk` over `up: Alloc` whose `alloc` and
    /// `free` call an extern with no row, or whose `alloc` loops, or (the neighbour) run
    /// nothing beyond `up`: what the owner-carried productions of decisions 10331 and 10332 run
    /// inside an extent that excludes `foreign` and `diverge`. Returns `(Q, Bk)`.
    fn owner_backing(&mut self) -> (String, String) {
        let (q, bk, x) = (self.fresh("Q"), self.fresh("Bk"), self.fresh("poke"));
        self.items
            .push(format!("struct {q}: forget copy {{ x: Int }}"));
        let (alloc, free) = match self.rng.below(3) {
            0 => {
                self.items
                    .push(format!("extern \"C\" fn {x}(a: Int) -> Int {{ a }}"));
                (
                    format!("{x}(1); up.alloc(l)"),
                    format!("{x}(1); up.free(m)"),
                )
            }
            1 => ("loop { }".to_string(), "up.free(m)".to_string()),
            _ => ("up.alloc(l)".to_string(), "up.free(m)".to_string()),
        };
        self.items.push(format!(
            "handler {bk}[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {alloc} }} tail free(m: Mem[_]) {{ {free} }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        (q, bk)
    }

    /// Inside a `within` block bounded by `B`, a perform hands its clause an `Option<Arena>`
    /// behind two borrows (or, the neighbour already refused, one), which the clause takes
    /// out, allocates through and destroys (decision 10331): the perform enters the backing
    /// of an owner behind any number of borrows (`may_carry`), held by its closed clause row
    /// (R-BoundSupply clause 2).
    fn op_borrowed_owner(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (q, bk) = self.owner_backing();
        let (kf, kh, bn) = (self.fresh("K"), self.fresh("KH"), self.fresh("soft"));
        let (b, v, p, k) = (
            self.fresh("bk"),
            self.fresh("v"),
            self.fresh("p"),
            self.fresh("k"),
        );
        let (pt, place, arg) = if self.chance(0.75) {
            ("&mut &mut Option<Arena>", "&mut **x", format!("&mut {p}"))
        } else {
            ("&mut Option<Arena>", "&mut *x", p.clone())
        };
        self.items
            .push(format!("effect {kf} {{ tail op kill(x: {pt}) -> Unit; }}"));
        self.items.push(format!(
            "handler {kh} for {kf} {{ tail kill(x: {pt}) {{ match replace({place}, None<Arena>()) {{ Some(e) => {{ let y = alloc_ref(e, {q} {{ x: 1 }}); destroy e }}, None => () }} }} }}"
        ));
        self.items.push(format!(
            "limit {bn} = names only {{Alloc, Free, {kf}}} ground {{heap, block, halt}};"
        ));
        out.push(format!(
            "with {b} = {bk}[{al}] {{ let {v} = Some<Arena>(arena[{b}]()); let {p} = &mut {v}; with {k} = {kh} {{ within {bn} {{ {k}.kill({arg}) }} }}; destroy {v} }};"
        ));
    }

    /// A `with` installed inside a `within` block bounded by `B` whose `linear` clause resumes
    /// and destroys its answer, the block's in-view `Arena`, which has allocated (decision
    /// 10332): the `with` records the backings of the owners the body's value is or holds,
    /// held by their closed clause rows (R-BoundSupply clauses 2, 7). The neighbour's body
    /// answers `1` and the arena is destroyed after the block.
    fn answer_within_owner(&mut self, out: &mut Vec<String>) {
        let Some((pr, al)) = self.cap(CapK::Process).zip(self.cap(CapK::Alloc)) else {
            return;
        };
        let (q, bk) = self.owner_backing();
        let (kq, done, bn) = (self.fresh("K"), self.fresh("Done"), self.fresh("soft"));
        let (b, a, y, x, hh) = (
            self.fresh("bk"),
            self.fresh("a"),
            self.fresh("y"),
            self.fresh("x"),
            self.fresh("h"),
        );
        self.items
            .push(format!("effect {kq} {{ linear op a() -> Unit; }}"));
        self.items.push(format!(
            "handler {done}[pr: Process, al: Alloc] for {kq} {{ linear a() cont k {{ let r = resume k(()); destroy r; pr.abort() }} }}"
        ));
        self.items.push(format!(
            "limit {bn} = names only {{Alloc, Free, Process, {kq}}} ground {{heap, block, halt}};"
        ));
        let body = if self.chance(0.75) {
            format!(
                "let {x} = within {bn} {{ with {hh} = {done}[{pr}, {al}] {{ {hh}.a(); {a} }} }}; destroy {x};"
            )
        } else {
            format!(
                "let {x} = within {bn} {{ with {hh} = {done}[{pr}, {al}] {{ {hh}.a(); 1 }} }}; destroy {a};"
            )
        };
        let c = self.coin_or_true();
        out.push(format!(
            "if {c} {{ with {b} = {bk}[{al}] {{ let {a} = arena[{b}](); let {y} = alloc_ref({a}, {q} {{ x: 1 }}); {body} }} }} else {{ () }};"
        ));
    }

    /// A handler whose state reaches an `Option<Arena>` behind two borrows, or behind the
    /// borrow field of a borrowed struct (the neighbour: one borrow, refused already), used
    /// inside a `within` block bounded by `B` or handed to a function bounded by `B`; its
    /// clause takes the arena out, allocates through it and destroys it (decision 10900). The
    /// field may carry (`may_carry`, through any number of borrows), so the `with` carries
    /// its backing into the instance's clause row (R-BoundSupply clause 2).
    fn state_deep_owner(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (q, bk) = self.owner_backing();
        let (kf, kh, bn) = (self.fresh("K"), self.fresh("Hc"), self.fresh("soft"));
        let (b, v, r, k) = (
            self.fresh("bk"),
            self.fresh("v"),
            self.fresh("r"),
            self.fresh("k"),
        );
        let (ft, place, setup, arg) = match self.rng.below(4) {
            0 | 1 => (
                "&mut &mut Option<Arena>".to_string(),
                "&mut **self.p",
                format!("let {r} = &mut {v};"),
                format!("&mut {r}"),
            ),
            2 => {
                let w = self.fresh("W");
                self.items
                    .push(format!("struct {w}: forget {{ p: &mut Option<Arena> }}"));
                (
                    format!("&mut {w}"),
                    "&mut *(*self.p).p",
                    format!("let {r} = {w} {{ p: &mut {v} }};"),
                    format!("&mut {r}"),
                )
            }
            _ => (
                "&mut Option<Arena>".to_string(),
                "&mut *self.p",
                String::new(),
                format!("&mut {v}"),
            ),
        };
        self.items
            .push(format!("effect {kf} {{ tail op go() -> Unit; }}"));
        self.items.push(format!(
            "handler {kh}(mut p: {ft}) for {kf} {{ tail go() {{ match replace({place}, None<Arena>()) {{ Some(e) => {{ let y = alloc_ref(e, {q} {{ x: 1 }}); destroy e }}, None => () }} }} }}"
        ));
        self.items.push(format!(
            "limit {bn} = names only {{Alloc, Free, {kf}}} ground {{heap, block, halt}};"
        ));
        let site = if self.chance(0.5) {
            format!("within {bn} {{ {k}.go() }}")
        } else {
            let rt = self.fresh("rtc");
            self.items.push(format!(
                "fn {rt}[kc: {kf}]() -> Unit within {bn} {{ kc.go() }}"
            ));
            format!("{rt}[{k}]()")
        };
        out.push(format!(
            "with {b} = {bk}[{al}] {{ let {v} = Some<Arena>(arena[{b}]()); {setup} with {k} = {kh}({arg}) {{ {site} }}; destroy {v} }};"
        ));
    }

    /// A function bounded by `B` hands its `Alloc` parameter to an extent bounded more
    /// strictly, a `realtime` callee or a `within` block without `heap` (also through a second
    /// function bounded by `B`), and its caller supplies the `Alloc` in scope, whose clause row
    /// `B` admits (decision 10901): the parameter's row is inferred narrower than `B`, which
    /// the call compares (R-BoundSupply clause 7). The neighbour's extent is bounded by `B`.
    fn bounded_param_row(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (q, bn, hard) = (self.fresh("Q"), self.fresh("wide"), self.fresh("hard"));
        let (rt, mk, mk2) = (self.fresh("rt"), self.fresh("mk"), self.fresh("mk"));
        self.items
            .push(format!("struct {q}: forget copy {{ x: Int }}"));
        self.items.push(format!(
            "limit {bn} = names only {{Alloc, Free}} ground {{heap, block, io, halt, thread, diverge, foreign}};"
        ));
        self.items.push(format!(
            "limit {hard} = names only {{Alloc, Free}} ground {{halt, diverge}};"
        ));
        let use_a = format!("let b = new[a] {q} {{ x: 1 }}; destroy[a] b");
        let (inner, callee) = match self.rng.below(4) {
            0 => ("realtime", None),
            1 => (hard.as_str(), Some(format!("within {hard} {{ {use_a} }}"))),
            2 => ("realtime", Some(String::new())),
            _ => (bn.as_str(), None),
        };
        let body = match &callee {
            Some(w) if !w.is_empty() => w.clone(),
            _ => {
                self.items.push(format!(
                    "fn {rt}[a: Alloc]() -> Unit within {inner} {{ {use_a} }}"
                ));
                format!("{rt}[a]()")
            }
        };
        self.items.push(format!(
            "fn {mk}[a: Alloc]() -> Unit within {bn} {{ {body} }}"
        ));
        let call = if callee.as_deref() == Some("") {
            self.items.push(format!(
                "fn {mk2}[a: Alloc]() -> Unit within {bn} {{ {mk}[a]() }}"
            ));
            format!("{mk2}[{al}]()")
        } else {
            format!("{mk}[{al}]()")
        };
        out.push(format!("{call};"));
    }

    /// A type argument whose glue calls an extern with no row (or, the neighbour, one whose row
    /// is `{ block }`), destroyed inside a bounded extent (decision 6841): by a bounded generic
    /// `rt<U>` destroying its `U`, by a generic helper destroying its `T` in a `within` block,
    /// or by a generic helper handing its `T` to such an `rt`, bounded or not. The glue runs
    /// inside the bound while its reach is charged where the type argument is supplied, so the
    /// type argument carries it (R-BoundSupply clause 2), and a type parameter's glue is out of
    /// view (clause 4).
    fn bounded_generic_destroy(&mut self, out: &mut Vec<String>) {
        let (x, d, bn, rt, g) = (
            self.fresh("poke"),
            self.fresh("D"),
            self.fresh("tight"),
            self.fresh("rtd"),
            self.fresh("gd"),
        );
        let row = if self.chance(0.5) {
            ""
        } else {
            "with { block } "
        };
        self.items
            .push(format!("extern \"C\" fn {x}(a: Int) -> Int {row}{{ a }}"));
        self.items.push(format!(
            "struct {d}: destruct {{ n: Int }} drop {{ {x}(self.n); () }}"
        ));
        self.items.push(format!(
            "limit {bn} = names only {{}} ground {{heap, block}};"
        ));
        let call = match self.rng.below(4) {
            0 => {
                self.items.push(format!(
                    "fn {rt}<U>(s: U) -> Int within {bn} {{ destroy s; 1 }}"
                ));
                format!("{rt}<{d}>({d} {{ n: 1 }})")
            }
            1 => {
                self.items.push(format!(
                    "fn {g}<T>(x: T) -> Int {{ within {bn} {{ destroy x }}; 1 }}"
                ));
                format!("{g}<{d}>({d} {{ n: 1 }})")
            }
            k => {
                let own = if k == 2 {
                    format!(" within {bn}")
                } else {
                    String::new()
                };
                self.items.push(format!(
                    "fn {rt}<U>(s: U) -> Int within {bn} {{ destroy s; 1 }}"
                ));
                self.items
                    .push(format!("fn {g}<T>(x: T) -> Int{own} {{ {rt}<T>(x) }}"));
                format!("{g}<{d}>({d} {{ n: 1 }})")
            }
        };
        let n = self.fresh("n");
        out.push(format!("let {n} = {call};"));
    }

    /// An arena handed at a type parameter to a callee bounded by `names only {}` (or, the
    /// neighbour, `names only {Alloc} ground {heap, block, halt}`) that destroys it: by itself,
    /// in an `Option<T>`, or through an unbounded forwarder (decision 11383). The callee sees
    /// `T` and charges no owner use, so the backing the argument carries is held at the call
    /// whatever the bound's names admit.
    fn generic_owner_bounded(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (bn, rt, mk, a) = (
            self.fresh("quiet"),
            self.fresh("rtg"),
            self.fresh("mkg"),
            self.fresh("a"),
        );
        let bound = match self.chance(0.75) {
            true => "names only {} ground {halt}",
            false => "names only {Alloc} ground {heap, block, halt}",
        };
        self.items.push(format!("limit {bn} = {bound};"));
        self.items.push(format!(
            "fn {rt}<T>(x: T) -> Unit within {bn} {{ destroy x }}"
        ));
        let call = match self.rng.below(3) {
            0 => format!("{rt}<Arena>({a})"),
            1 => format!("{rt}<Option<Arena>>(Some<Arena>({a}))"),
            _ => {
                self.items
                    .push(format!("fn {mk}(q: Arena) -> Unit {{ {rt}<Arena>(q) }}"));
                format!("{mk}({a})")
            }
        };
        out.push(format!(
            "let {a} = arena[{al}](); with {a} {{ let y = alloc_ref({a}, 1); () }}; {call};"
        ));
    }

    /// The root `Alloc` supplied for an `f: Free` parameter of a callee bounded by `names only
    /// {Free} ground {halt}` (or, the neighbour, `ground {heap, block, halt}`), which frees a box
    /// through it (decision 11384): the callee charges `Free`, which the bound admits, so the
    /// supplied capability's clause row is held at the call.
    fn supplied_narrower_param(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (q, bn, rt) = (self.fresh("Q"), self.fresh("fonly"), self.fresh("rtf"));
        let ground = match self.chance(0.75) {
            true => "{halt}",
            false => "{heap, block, halt}",
        };
        self.items
            .push(format!("struct {q}: forget copy {{ x: Int }}"));
        self.items
            .push(format!("limit {bn} = names only {{Free}} ground {ground};"));
        self.items.push(format!(
            "fn {rt}[f: Free](b: Box[_] {q}) -> Unit within {bn} {{ destroy b }}"
        ));
        out.push(format!("{rt}[{al}](new[{al}] {q} {{ x: 1 }});"));
    }

    /// An arena handed in the type-parameter field of a struct that also borrows (or owns, or
    /// borrows a pool) an owner the callee sees, to a callee bounded by `names only {}` that
    /// destroys the field, directly or through a concrete forwarder (decision 11387); the
    /// neighbour's bound admits the backing and its row. The callee charges what it does with the
    /// field it sees, nothing for the type parameter's, so its caller holds both.
    fn generic_field_owner_bounded(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (bn, wr, rt, mk) = (
            self.fresh("quiet"),
            self.fresh("Wr"),
            self.fresh("rtw"),
            self.fresh("mkw"),
        );
        let (a0, a) = (self.fresh("a"), self.fresh("a"));
        let (field, keep, made, done) = match self.rng.below(3) {
            0 => ("&Arena", "", format!("&{a0}"), format!("destroy {a0};")),
            1 => ("Arena", "forget b; ", a0.clone(), String::new()),
            _ => ("&Pool[Int]", "", format!("&{a0}"), format!("destroy {a0};")),
        };
        let owner = match field {
            "&Pool[Int]" => format!("pool[{al}]()"),
            _ => format!("arena[{al}]()"),
        };
        let bound = match self.chance(0.8) {
            true => "names only {} ground {halt}",
            false => "names only {Alloc} ground {heap, block, halt}",
        };
        let (targ, t) = ("Arena", a.clone());
        self.items.push(format!("limit {bn} = {bound};"));
        self.items
            .push(format!("struct {wr}<T>: destruct {{ a: {field}, t: T }}"));
        self.items.push(format!(
            "fn {rt}<T>(x: {wr}<T>) -> Unit within {bn} {{ match x {{ {wr}(b, e) => {{ {keep}destroy e }} }} }}"
        ));
        let v = format!("{wr}<{targ}> {{ a: {made}, t: {t} }}");
        let call = match self.chance(0.5) {
            true => format!("{rt}<{targ}>({v})"),
            false => {
                self.items.push(format!(
                    "fn {mk}(x: {wr}<{targ}>) -> Unit {{ {rt}<{targ}>(x) }}"
                ));
                format!("{mk}({v})")
            }
        };
        let made_a =
            format!("let {a} = arena[{al}](); with {a} {{ let y = alloc_ref({a}, 1); () }}; ");
        out.push(format!(
            "{{ let {a0} = {owner}; {made_a}{call}; {done} () }};"
        ));
    }

    /// A `with_lock` on an `&Mutex` read out of a holder whose type holds both a `Mutex` and an
    /// `&Mutex` (by a helper returning the field, or the field itself), whose callback stores a
    /// borrow of a block's local; the mutex the borrow reaches outlives the block and is read
    /// after it (decision 14886: the read-out rule took such a holder for the mutex itself, and
    /// the payload landed only on the holder). The neighbour declares the local before the
    /// mutex.
    fn lock_read_out(&mut self, out: &mut Vec<String>) {
        let Some(lk) = self.root_cap(CapK::Lock) else {
            return;
        };
        let (p, get) = (self.fresh("P"), self.fresh("get_r"));
        let (m, h, mx, x, r) = (
            self.fresh("m"),
            self.fresh("h"),
            self.fresh("mx"),
            self.fresh("x"),
            self.fresh("r"),
        );
        let pay = "Option<&Int>";
        self.items.push(format!(
            "struct {p}: destruct {{ own: Mutex[{pay}], r: &Mutex[{pay}] }}"
        ));
        self.items
            .push(format!("fn {get}(s: &{p}) -> &Mutex[{pay}] {{ s.r }}"));
        let none = format!("mutex<{pay}>(None<&Int>())");
        let take = match self.chance(0.5) {
            true => format!("{get}(&{h})"),
            false => format!("{h}.r"),
        };
        let (outer, inner) = match self.chance(0.7) {
            true => (String::new(), format!("let {x} = 5; ")),
            false => (format!("let {x} = 5; "), String::new()),
        };
        out.push(format!(
            "{outer}let {m}: Mutex[{pay}] = {none}; {{ {inner}let {h} = {p} {{ own: {none}, r: &{m} }}; let {mx} = {take}; {lk}.with_lock({mx}, |o: &mut {pay}| -> Unit {{ *o = Some<&Int>(&{x}); }}); }}; let _{r} = {lk}.with_lock(&{m}, |o: &mut {pay}| -> Int {{ match *o {{ Some(q) => *q, None => 0 }} }});"
        ));
    }

    /// A callee handed `&Mutex` locks it and stores into the payload a borrow of the payload
    /// itself (the hole, decision 15317) or of a leaf outside the mutex (the neighbour), the
    /// caller then destroying the mutex, whose payload's glue reads the borrow; or a borrow of a
    /// block's local, stored by a callee through the `&Mutex` a pair held in a block hands out,
    /// the mutex read past the block (a hole) or inside it (decision 15315, hole 14888): the
    /// store lands in the mutex's holder whatever route reaches it.
    fn lock_holder_callee(&mut self, out: &mut Vec<String>) {
        let Some(lk) = self.root_cap(CapK::Lock) else {
            return;
        };
        let (m, put) = (self.fresh("m"), self.fresh("put"));
        if self.chance(0.5) {
            let (leaf, node, s, l) = (
                self.fresh("Leaf"),
                self.fresh("Node"),
                self.fresh("S"),
                self.fresh("l"),
            );
            self.items.push(format!(
                "struct {leaf}: destruct {{ d: u8 }} drop {{ event(\"leaf\") }}"
            ));
            self.items.push(format!(
                "struct {node}: destruct {{ peer: Option<&{leaf}> }} drop {{ match self.peer {{ Some(q) => if q.d == 1u8 {{ event(\"one\") }} else {{ event(\"other\") }}, None => () }} }}"
            ));
            self.items
                .push(format!("struct {s}: destruct {{ a: {leaf}, x: {node} }}"));
            let src = match self.chance(0.6) {
                true => "&p.a",
                false => "o",
            };
            self.items.push(format!(
                "fn {put}[k: Lock](mm: &Mutex[{s}], o: &{leaf}) -> Unit {{ k.with_lock(mm, |p: &mut {s}| -> Unit {{ p.x.peer = Some<&{leaf}>({src}); }}) }}"
            ));
            out.push(format!(
                "let {l} = {leaf} {{ d: 1u8 }}; let {m} = mutex<{s}>({s} {{ a: {leaf} {{ d: 1u8 }}, x: {node} {{ peer: None<&{leaf}>() }} }}); {put}[{lk}](&{m}, &{l}); destroy {m}; destroy {l};"
            ));
            return;
        }
        let (pair, pick, x, h, r) = (
            self.fresh("Pair"),
            self.fresh("pick"),
            self.fresh("x"),
            self.fresh("h"),
            self.fresh("r"),
        );
        let pay = "Option<&Int>";
        self.items.push(format!(
            "struct {pair}: forget {{ a: &Mutex[{pay}], b: &Mutex[{pay}] }}"
        ));
        self.items
            .push(format!("fn {pick}(w: &{pair}) -> &Mutex[{pay}] {{ w.b }}"));
        self.items.push(format!(
            "fn {put}[k: Lock](mm: &Mutex[{pay}], v: &Int) -> Unit {{ k.with_lock(mm, |o: &mut {pay}| -> Unit {{ *o = Some<&Int>(v); }}) }}"
        ));
        // The mutex made here, or by a callee: a holder is found by type as by node (decision
        // 15321).
        let none = match self.chance(0.5) {
            true => format!("mutex<{pay}>(None<&Int>())"),
            false => {
                let mk = self.fresh("mk");
                self.items.push(format!(
                    "fn {mk}() -> Mutex[{pay}] {{ mutex<{pay}>(None<&Int>()) }}"
                ));
                format!("{mk}()")
            }
        };
        let (outer, inner) = match self.chance(0.7) {
            true => (String::new(), format!("let {x} = 5; ")),
            false => (format!("let {x} = 5; "), String::new()),
        };
        out.push(format!(
            "{outer}let {m}: Mutex[{pay}] = {none}; {{ {inner}let {h} = {pair} {{ a: &{m}, b: &{m} }}; {put}[{lk}]({pick}(&{h}), &{x}); }}; let _{r} = {lk}.with_lock(&{m}, |o: &mut {pay}| -> Int {{ match *o {{ Some(q) => *q, None => 0 }} }});"
        ));
    }

    /// A borrow of a block's local (`&Int`, a `dyn` box marked `&` capturing one, or a struct
    /// whose glue reads one) stored into the block's pool by `gen_set` or `gen_new`, read back by
    /// `gen_get`, `*[p] h`, `gen_free` or a second `gen_set`, the value leaving the block or (the
    /// neighbour) used inside it (decisions 11385, 11386): the production owed for an `&` box
    /// stored into an owner. A read out of a node carries what its pool gained from every store.
    fn pool_read_out(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(pn)) = (self.cap(CapK::Alloc), self.cap(CapK::Panic)) else {
            return;
        };
        let (x, k, p, h, b, v) = (
            self.fresh("x"),
            self.fresh("k"),
            self.fresh("p"),
            self.fresh("h"),
            self.fresh("b"),
            self.fresh("v"),
        );
        let (g, a2) = (self.fresh("G"), al.clone());
        // (type is `copy`, a value borrowing `l`, the use of `b`)
        type Make = Box<dyn Fn(&str) -> String>;
        let (copy, mk, use_b): (bool, Make, String) = match self.rng.below(3) {
            0 => (true, Box::new(|l: &str| format!("&{l}")), format!("*{b}")),
            1 => (
                false,
                Box::new(move |l: &str| format!("dyn[{a2}] & |y: Int| -> Int {{ y +% {l} }}")),
                format!("{{ let {v} = {b}(1); destroy {b}; {v} }}"),
            ),
            _ => {
                self.items.push(format!(
                    "struct {g}: destruct {{ r: &Int }} drop {{ let w = *self.r; event(\"g\") }}"
                ));
                let gg = g.clone();
                (
                    false,
                    Box::new(move |l: &str| format!("{gg} {{ r: &{l} }}")),
                    format!("{{ let {v} = *{b}.r; destroy {b}; {v} }}"),
                )
            }
        };
        let dispose = |o: &str| match copy {
            true => String::new(),
            false => format!("destroy {o};"),
        };
        let (init, val) = (mk(&k), mk(&x));
        let (q, g2, hk) = (self.fresh("q"), self.fresh("g"), self.fresh("hk"));
        let (store, take, release) = match self.rng.below(6) {
            0 if copy => (
                format!("let {h} = gen_new({p}, {init}); let o = gen_set[{pn}]({h}, {val});"),
                format!("let {b} = gen_get[{pn}]({h});"),
                format!("let r = gen_free[{pn}]({p}, {h}); destroy {p};"),
            ),
            1 if copy => (
                format!("let {h} = gen_new({p}, {init}); let o = gen_set[{pn}]({h}, {val});"),
                format!("let {b} = *[{pn}] {h};"),
                format!("let r = gen_free[{pn}]({p}, {h}); destroy {p};"),
            ),
            2 => (
                format!("let {h} = gen_new({p}, {val});"),
                format!("let {b} = gen_set[{pn}]({h}, {init});"),
                format!(
                    "let r = gen_free[{pn}]({p}, {h}); {} destroy {p};",
                    dispose("r")
                ),
            ),
            // Through a handle `gen_set` stored in another pool's node, whose gains the read
            // carries too (decision 11851).
            5 if copy => (
                format!(
                    "let {hk} = gen_new({p}, {init}); let {h} = gen_new({p}, {val}); let {q} = pool[{al}](); let {g2} = gen_new({q}, {hk}); let o2 = gen_set[{pn}]({g2}, {h});"
                ),
                format!("let {b} = *[{pn}] (*[{pn}] {g2});"),
                format!("destroy {q}; destroy {p};"),
            ),
            _ => (
                format!(
                    "let {h} = gen_new({p}, {init}); let o = gen_set[{pn}]({h}, {val}); {}",
                    dispose("o")
                ),
                format!("let {b} = gen_free[{pn}]({p}, {h});"),
                format!("destroy {p};"),
            ),
        };
        let own = format!("let {k} = 1; let {p} = pool[{al}]();");
        match self.chance(0.7) {
            true => out.push(format!(
                "{{ {own} let {b} = {{ let {x} = 5; {store} {take} {release} {b} }}; let z = 7; let u = {use_b}; () }};"
            )),
            false => out.push(format!(
                "{{ {own} let {x} = 5; {store} {take} {release} let u = {use_b}; () }};"
            )),
        }
    }

    /// A generic `kb<T>` destroying a `Buf<T>`, whose elements sit behind a raw pointer, so its
    /// drop row names no `T` (decision 6845), instantiated with a type whose glue calls an extern
    /// with no row, loops, or (the neighbour) calls one whose row is `{ block }`, from a function
    /// bounded by `names only {Free} ground {heap, block, halt}` or a `within` block so bounded:
    /// `kb` destroys values of `T` (`glue_of`'s reached type parameters), so its call is charged
    /// the glue's ambient atoms (R-NoAmbient clause 3).
    fn bounded_buf_destroy(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(fr)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        let (x, d, bn, kb, rt, v, n) = (
            self.fresh("poke"),
            self.fresh("D"),
            self.fresh("soft"),
            self.fresh("kb"),
            self.fresh("rtb"),
            self.fresh("v"),
            self.fresh("n"),
        );
        let glue = match self.rng.below(3) {
            0 => {
                self.items
                    .push(format!("extern \"C\" fn {x}(a: Int) -> Int {{ a }}"));
                format!("{x}(self.n); ()")
            }
            1 => "loop { }".to_string(),
            _ => {
                self.items.push(format!(
                    "extern \"C\" fn {x}(a: Int) -> Int with {{ block }} {{ a }}"
                ));
                format!("{x}(self.n); ()")
            }
        };
        self.items.push(format!(
            "struct {d}: destruct {{ n: Int }} drop {{ {glue} }}"
        ));
        self.items.push(format!(
            "limit {bn} = names only {{Free}} ground {{heap, block, halt}};"
        ));
        self.items.push(format!(
            "fn {kb}<T>[fr: Free](v: Buf<T>) -> Unit {{ destroy[fr] v }}"
        ));
        let call = match self.chance(0.5) {
            true => {
                self.items.push(format!(
                    "fn {rt}[fr: Free](v: Buf<{d}>) -> Int within {bn} {{ {kb}<{d}>[fr](v); 1 }}"
                ));
                format!("{rt}[{fr}]({v})")
            }
            false => format!("within {bn} {{ {kb}<{d}>[{fr}]({v}) }}; 1"),
        };
        out.push(format!(
            "let {v} = buf_with_capacity<{d}>[{al}](2usize); buf_push<{d}>[{al}](&mut {v}, {d} {{ n: 1 }}); let {n} = {{ {call} }};"
        ));
    }

    /// An owner over an `Alloc` in scope (an arena, a pool, a tracked arena) whose `alloc` is
    /// supplied to a `realtime` function, or allocated through inside a `within realtime` block
    /// (decisions 5860–5861): each hole variant runs the backing, whose clause row `realtime` may
    /// not hold, inside the bound (R-BoundSupply clauses 3, 7); the neighbour's block only names
    /// a number.
    fn realtime_owner_token(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (q, f, a, n) = (
            self.fresh("Q"),
            self.fresh("rtk"),
            self.fresh("a"),
            self.fresh("n"),
        );
        self.items.push(format!("struct {q}: forget {{ x: Int }}"));
        let alloc = |c: &str| format!("let v = new[{c}] {q} {{ x: 1 }}; let r = v.x; forget v; r");
        self.items.push(format!(
            "fn {f}[x: Alloc]() -> Int within realtime {{ {} }}",
            alloc("x")
        ));
        let owner = ["arena", "pool", "tracked_arena"][self.rng.below(3)];
        let body = match self.rng.below(3) {
            0 => format!("{f}[{a}.alloc]()"),
            1 => format!("within realtime {{ {} }}", alloc(&format!("{a}.alloc"))),
            _ => "within realtime { 1 }".to_string(),
        };
        out.push(format!(
            "{{ let {a} = {owner}[{al}](); let {n} = with {a} {{ {body} }}; destroy {a} }};"
        ));
    }

    /// A pool over an `Alloc` in scope handed to a function bounded by `{ Alloc }` (decision
    /// 4957): the hole variant allocates through it, running a backing whose row the alias may
    /// not hold (R-BoundSupply clause 2); the neighbour only names it.
    fn alias_carried_supply(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (s, f, p, n) = (
            self.fresh("soft"),
            self.fresh("rtc"),
            self.fresh("p"),
            self.fresh("n"),
        );
        let body = if self.chance(0.5) {
            "let g = gen_new(*p, 1); 1"
        } else {
            "1"
        };
        self.items
            .push(format!("limit {s} = names only {{Alloc}} ground {{}};"));
        self.items.push(format!(
            "fn {f}(p: &mut Pool[Int]) -> Int within {s} {{ {body} }}"
        ));
        out.push(format!(
            "{{ let {p} = pool[{al}](); let {n} = {f}(&mut {p}); destroy {p} }};"
        ));
    }

    /// A handler whose state holds an arena over an `Alloc` in scope, installed and handed to a
    /// function bounded by an alias admitting its effect, with `Alloc` or without (decision
    /// 5061): the hole variant's clause allocates through the arena, running its backing inside
    /// the callee (R-BoundSupply clause 2); the neighbour's clause does not use it.
    fn alias_carried_state(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (s, e, h, q) = (
            self.fresh("soft"),
            self.fresh("Bump"),
            self.fresh("K"),
            self.fresh("Q"),
        );
        let (f, k, n) = (self.fresh("rtk"), self.fresh("k"), self.fresh("n"));
        let body = if self.chance(0.5) {
            format!("let q = alloc_ref(self.o, {q} {{ x: 1 }}); q.x")
        } else {
            "1".to_string()
        };
        let row = if self.chance(0.5) {
            format!("names only {{{e}}} ground {{}}")
        } else {
            format!("names only {{{e}, Alloc}} ground {{}}")
        };
        self.items
            .push(format!("struct {q}: forget copy {{ x: Int }}"));
        self.items.push(format!("limit {s} = {row};"));
        self.items
            .push(format!("effect {e} {{ tail op bump() -> Int; }}"));
        self.items.push(format!(
            "handler {h}(o: Arena) for {e} {{ tail bump() {{ {body} }} }}"
        ));
        self.items
            .push(format!("fn {f}[b: {e}]() -> Int within {s} {{ b.bump() }}"));
        out.push(format!(
            "{{ let {n} = with {k} = {h}(arena[{al}]()) {{ {f}[{k}]() }}; () }};"
        ));
    }

    /// A closure capturing an arena over an `Alloc` in scope, handed to a function bounded by
    /// `{ Alloc }` that calls it (decision 5062): the hole variant allocates through the arena,
    /// running its backing inside the callee (R-BoundSupply clause 2); the neighbour only
    /// reads a local.
    fn alias_carried_capture(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (s, f, q, a, n) = (
            self.fresh("soft"),
            self.fresh("rtc"),
            self.fresh("Q"),
            self.fresh("a"),
            self.fresh("n"),
        );
        let body = if self.chance(0.5) {
            format!("let q = alloc_ref({a}, {q} {{ x: 1 }}); q.x")
        } else {
            "1".to_string()
        };
        self.items
            .push(format!("struct {q}: forget copy {{ x: Int }}"));
        self.items
            .push(format!("limit {s} = names only {{Alloc}} ground {{}};"));
        self.items.push(format!(
            "fn {f}(c: fn() -> Int) -> Int within {s} {{ c() }}"
        ));
        out.push(format!(
            "{{ let {a} = arena[{al}](); let {n} = {f}(|| -> Int {{ {body} }}); () }};"
        ));
    }

    /// An executor whose `Slots` table is backed by an `Alloc` in scope or by a `shared`
    /// allocator refusing every request, handed to a function bounded by `{ E, Alloc, diverge }`
    /// (decision 5140): the hole variant spawns a task there, whose frame `task` takes from the
    /// backing inside the callee (R-BoundSupply clause 2, R-FrameAlloc clause 1); the neighbour
    /// only names the executor.
    fn alias_carried_slots(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (s, e, h, f) = (
            self.fresh("soft"),
            self.fresh("Exec"),
            self.fresh("Drain"),
            self.fresh("rts"),
        );
        let (x, r) = (self.fresh("x"), self.fresh("Refuse"));
        let body = if self.chance(0.5) {
            "x.spawn(|| -> Unit { () })"
        } else {
            "()"
        };
        self.items.push(format!(
            "limit {s} = names only {{{e}, Alloc}} ground {{diverge}};"
        ));
        self.items.push(format!(
            "effect {e} {{ tail op spawn(f: held fn() -> Unit) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}(s: Slots[Unit, once]) for {e} shared strict cross {{ tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }} finally {{ loop {{ if slot_next(self.s) {{ let k = slot_take(self.s); resume k(()); slot_done(self.s) }} else {{ break }} }}; slot_drop(self.s) }} }}"
        ));
        self.items.push(format!(
            "fn {f}[x: {e} portable migrates cross]() -> Unit within {s} {{ {body} }}"
        ));
        if self.chance(0.5) {
            out.push(format!("with {x} = {h}(slots[{al}]()) {{ {f}[{x}]() }};"));
            return;
        }
        let b = self.fresh("b");
        self.items.push(format!(
            "handler {r} for Alloc shared {{ fallible alloc(l: Layout) {{ abort(()) }} tail free(p: Mem[_]) {{ discard p }} tail resize(p: &mut Mem[_], l: Layout) {{ () }} }}"
        ));
        out.push(format!(
            "with {b} = {r} {{ with {x} = {h}(slots[{b}]()) {{ {f}[{x}]() }} }};"
        ));
    }

    /// A program effect including the prelude's `Stdout`, a quiet handler of it (every op
    /// answered, `try_write` included, or R-Conform refuses it) supplied to a
    /// function bounded by an alias naming the effect or by `{ Signal }`, which writes through
    /// it (decision 5424): the write is charged `Stdout`, the effect declaring it, which an
    /// alias naming the program effect admits by inclusion and `{ Signal }` does not.
    fn alias_include_prelude(&mut self, out: &mut Vec<String>) {
        let (s, e, h) = (self.fresh("soft"), self.fresh("Ot"), self.fresh("Hq"));
        let (f, k, n) = (self.fresh("rto"), self.fresh("k"), self.fresh("n"));
        let row = if self.chance(0.5) {
            format!("names only {{{e}}} ground {{}}")
        } else {
            "names only {Signal} ground {}".to_string()
        };
        self.items.push(format!("effect {e} : Stdout {{ }}"));
        self.items.push(format!(
            "handler {h} for {e} {{ tail write(s: Str) {{ () }} tail write_bytes(b: &Slice u8) {{ () }} tail try_write(b: &Slice u8) {{ Ok<Unit, Int>(()) }} }}"
        ));
        self.items.push(format!("limit {s} = {row};"));
        self.items.push(format!(
            "fn {f}[x: {e}]() -> Int within {s} {{ x.write(\"hi\"); 1 }}"
        ));
        out.push(format!(
            "{{ let {n} = with {k} = {h} {{ {f}[{k}]() }}; () }};"
        ));
    }

    /// Random statements for the inside of a hole shape's `with`.
    fn hole_filler(&mut self, d: u32) -> Vec<String> {
        if d > 0 && self.chance(0.5) {
            self.sub_block(d - 1, None).0
        } else {
            Vec::new()
        }
    }

    /// A `Throw` capability to abort to: one in scope, or a fresh `Catch` (its `with` header).
    fn abort_target(&mut self) -> (String, Option<String>) {
        if self.chance(0.4)
            && let Some(c) = self.cap(CapK::Throw)
        {
            return (c, None);
        }
        let h = self.catch_item();
        let c = self.fresh("c");
        (c.clone(), Some(format!("with {c} = {h}")))
    }

    /// Opens the `Catch` of `abort_target`, if any, binding its capability for the body.
    fn open_target(&mut self, tc: &str, wrap: Option<String>) -> Option<Open> {
        let o = self.open_with(wrap?);
        self.declare(tc.to_string(), Ty::Cap(CapK::Throw), Deps::new());
        Some(o)
    }

    /// Closes `o` around `inner`, or emits `inner` as is.
    fn close_opt(&mut self, o: Option<Open>, inner: Vec<String>, out: &mut Vec<String>) {
        match o {
            Some(o) => self.close_with(o, inner, None, out),
            None => out.extend(inner),
        }
    }

    /// A statement that may abort to `tc`.
    fn abort_to(&mut self, tc: &str) -> String {
        let g = self.guard();
        match self.rng.below(4) {
            0 => {
                self.need("throw_if");
                format!("throw_if[{tc}](5){g};")
            }
            1 => {
                self.need("boom_c");
                format!("boom_c[{tc}](){g};")
            }
            _ => {
                let c = self.coin_or_true();
                format!("if {c} {{ {tc}.throw(\"b\") }} else {{ () }}{g};")
            }
        }
    }

    /// A fresh `Catch` handler item for an inner `with`.
    fn catch_item(&mut self) -> String {
        let h = self.fresh("Catch");
        self.items.push(throw_handler(&h, ""));
        h
    }

    /// An `Rc[Int]` to read later: a model local, or a fresh one. `None` when no `Alloc`
    /// capability is in scope to allocate one (the hole is skipped).
    fn hole_rc(&mut self, out: &mut Vec<String>) -> Option<String> {
        if self.chance(0.4)
            && let Some(x) = self.pick_ty(Ty::Rc)
        {
            return Some(self.use_var(x));
        }
        let cap = self.cap(CapK::Alloc)?;
        let v = self.simple_int();
        let id = self.let_val(out, Ty::Rc, Val::int(format!("rc[{cap}]({})", v.code)), 0.0);
        Some(self.vars[id].name.clone())
    }

    /// A plain arena of the model (or a fresh one over an `Alloc` in scope, none without one):
    /// its region, owner and binder name.
    pub(super) fn hole_arena(
        &mut self,
        out: &mut Vec<String>,
    ) -> Option<(usize, String, Option<String>)> {
        if self.chance(0.6)
            && let Some(r) = self.pick_region(false, false)
            && r != 0
            && self.regions[r].alive
            && !self.regions[r].tracked
            && let Some(h) = self.holder_of(r)
        {
            let n = self.use_var(h);
            return Some((r, n, self.region_name(r)));
        }
        let (r, id) = self.new_owner(out, false)?;
        let n = self.vars[id].name.clone();
        Some((r, n.clone(), Some(n)))
    }

    /// Where code that moves the strand with probability `p` suspends: one time in five, or
    /// where no `main` executor is visible, on a `WorkStealing` installed here, which moves only
    /// that `with`'s body; else on `main`'s (`CapK::Mv`, or the one a helper is passed), which
    /// moves every frame up to its `with`, the whole task, as an executor moves a parked strand
    /// (decision 13640); with probability `1 - p` on a `LocalExecutor`, which moves nothing. The
    /// binder to suspend on (`io`, or the executor's) and the handler to install over `io`, if
    /// any (`exec_under`).
    fn exec_io(&mut self, io: &str, p: f64) -> (String, Option<&'static str>) {
        if !self.chance(p) {
            return (io.into(), Some("LocalExecutor"));
        }
        if self.chance(0.8)
            && let Some(mv) = self.cap(CapK::Mv)
        {
            return (mv, None);
        }
        (io.into(), Some("WorkStealing"))
    }

    /// `body` run where `exec_io` put it: inside `with {io} = {exec}`, or in a block.
    fn exec_under(io: &str, exec: Option<&str>, body: &str) -> String {
        match exec {
            Some(e) => format!("with {io} = {e} {{ {body} }}"),
            None => format!("{{ {body} }}"),
        }
    }

    /// A suspension that moves the strand with probability `p` (`exec_io`), for code the
    /// current scope runs.
    fn executor_wait(&mut self, io: &str, p: f64) -> String {
        let (io, exec) = self.exec_io(io, p);
        Self::exec_under(&io, exec, &format!("{io}.readable()"))
    }

    /// `WorkStealing` with probability `p`, else `LocalExecutor`: the executor a suspension
    /// installs where `main`'s cannot reach it (an item's body, a task), which moves at most the
    /// `with`'s body.
    fn inline_exec(&mut self, p: f64) -> &'static str {
        if self.chance(p) {
            "WorkStealing"
        } else {
            "LocalExecutor"
        }
    }

    /// `with io = E { io.readable() }`, `E` from `inline_exec(p)`.
    fn inline_wait(&mut self, io: &str, p: f64) -> String {
        format!("with {io} = {} {{ {io}.readable() }}", self.inline_exec(p))
    }

    /// `executor_wait` for the body of an item the current scope calls: the wait and, when it
    /// suspends on `main`'s executor, that executor's binder, which the item takes as `io: Io`
    /// and its call passes.
    fn item_wait(&mut self, p: f64) -> (String, Option<String>) {
        match self.exec_io("io", p) {
            (_, Some(e)) => (format!("with io = {e} {{ io.readable() }}"), None),
            (mv, None) => ("io.readable()".into(), Some(mv)),
        }
    }

    /// `HRl`, or its `shared` twin `HRls`, declared.
    fn rl_handler(&mut self) -> &'static str {
        let hh = if self.chance(0.3) { "HRls" } else { "HRl" };
        self.need(hh);
        hh
    }

    /// A condition that holds on one explored path (`coin()`) or on every one.
    fn coin_or_true(&mut self) -> &'static str {
        self.rng.pick(&["coin()", "true"])
    }

    /// Declares effect `eff`, whose `tail` op `mk` makes a queue, and its handler `m`.
    fn queue_maker(&mut self, eff: &str, m: &str) {
        self.items
            .push(format!("effect {eff} {{ tail op mk() -> {QUEUE}; }}"));
        self.items.push(format!(
            "handler {m} for {eff} {{ tail mk() {{ queue() }} }}"
        ));
    }

    /// Declares handler `h` for `Panic`, whose `raise` clause logs `event` and returns `value`.
    pub(super) fn catch_panic(&mut self, h: &str, event: &str, value: &str) {
        self.items.push(format!(
            "handler {h} for Panic {{ raise panic(m: Str) {{ event(\"{event}\"); {value} }} }}"
        ));
    }

    /// A task handed to a `TExec` installed in a `par` branch of a `shared cross` handler's
    /// clause, capturing an `&mut` or `&` that writes (or only reads) a local declared outside
    /// the `par`, which the branches share, or inside the branch, its own; one branch or two,
    /// the spawn direct or in a closure the branch calls by name (R-spawn-par-branch-shared-mut,
    /// data-race; decision 762; its same-thread `Nursery` form, R-par-branch-pending-child-
    /// shared-write, is retired with deferral, decision 13271).
    fn par_child_mut(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        let (e, h, c) = (self.fresh("Ec"), self.fresh("Hc"), self.fresh("c"));
        let (borrow, use_m) = match self.rng.below(3) {
            0 | 1 => ("&mut", "*m = 1;"),
            _ => (self.rng.pick(&["&mut", "&"]), "let y = *m;"),
        };
        let spawn = format!("n.spawn(|| -> Unit {{ {use_m} }});");
        let spawn = if self.chance(0.3) {
            format!("let f = || -> Unit {{ {spawn} }}; f();")
        } else {
            spawn
        };
        let k = self.rng.pick(&["1", "2"]);
        let decl = format!("let x = 0; let m = {borrow} x;");
        let (outer, inner) = if self.chance(0.6) {
            (decl, String::new())
        } else {
            (String::new(), decl)
        };
        self.need("TExec");
        self.items
            .push(format!("effect {e} {{ tail op go() -> Unit; }}"));
        self.items.push(format!(
            "handler {h}[th: Threads, al: Alloc]() for {e} shared cross {{ tail go() {{ {outer} par[th] i in 0..{k} {{ {inner} with n = TExec[th](slots[al]()) {{ {spawn} () }} }}; () }} }}"
        ));
        out.push(format!("with {c} = {h}[{th}, {al}]() {{ {c}.go() }};"));
    }

    /// A `once` clause of a `shared strict cross` executor with two `par` workers hands its own
    /// continuation to the table (`slot_push_ready` or `slot_park` then `slot_wake`) and then
    /// touches its `&mut` borrow parameter, which points into the task's frame another worker
    /// may already be running (R-cross-handout-frame-write, data-race or cont-capture; decision
    /// 2601); the neighbour touches it before the hand-out. The referent is `main`'s local or
    /// the task's own.
    fn handout_frame_use(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        let bad = self.chance(0.5);
        let (e, h, b, c, y) = (
            self.fresh("Eh"),
            self.fresh("Hh"),
            self.fresh("Bh"),
            self.fresh("c"),
            self.fresh("y"),
        );
        let touch = self.rng.pick(&["b.v = 7", "let z = b.v; ()"]);
        let hand = match self.rng.below(2) {
            0 => "slot_push_ready(self.s, k)",
            _ => {
                "let w = slot_new(self.s); slot_park(self.s, w, k); let n = slot_wake(self.s, w); ()"
            }
        };
        let clause = if bad {
            format!("{hand}; {touch}")
        } else {
            format!("{touch}; {hand}")
        };
        self.items.push(format!("struct {b}: forget {{ v: Int }}"));
        self.items.push(format!(
            "effect {e} {{ tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(b: &mut {b}) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}[th: Threads](s: Slots[Unit, once]) for {e} shared strict cross {{ tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }} once yield(b: &mut {b}) cont k {{ {clause} }} finally {{ par[th] i in 0..2 {{ loop {{ if slot_next(self.s) {{ let k = slot_take(self.s); resume k(()); slot_done(self.s) }} else {{ break }} }} }}; slot_drop(self.s) }} }}"
        ));
        let (r, t) = (self.fresh("r"), self.fresh("t"));
        let task = if self.chance(0.5) {
            format!("let {r} = &mut {y}; {c}.spawn(|| -> Unit {{ {c}.yield({r}); {r}.v = 1; () }})")
        } else {
            format!(
                "{c}.spawn(|| -> Unit {{ let {t} = {b} {{ v: 0 }}; {c}.yield(&mut {t}); let {r} = {t}.v; () }})"
            )
        };
        out.push(format!(
            "{{ let {y} = {b} {{ v: 0 }}; with {c} = {h}[{th}](slots[{al}]()) {{ {task}; () }}; {y}.v }};"
        ));
    }

    /// A `par` branch of a `shared cross` handler's clause writing (or only reading) through a
    /// local of its own bound to an `&mut` of a local declared outside the `par`, which the
    /// branches share, or inside the branch, its own; the alias bound and used in the branch,
    /// in a closure it calls by name or hands to a callee (bound or a literal), nested in a
    /// closure, in a `with_lock` callback, or handed to a callee or a handler instance whose
    /// clause writes through it (R-par-closure-moved-shared-mut, data-race; decision 779).
    fn par_alias_write(&mut self, out: &mut Vec<String>) {
        let Some(th) = self.root_cap(CapK::Threads) else {
            return;
        };
        let lock = self.root_cap(CapK::Lock);
        let (e, h, c) = (self.fresh("Ep"), self.fresh("Hp"), self.fresh("c"));
        let (call, wr) = (self.fresh("par_call"), self.fresh("par_wr"));
        let (ew, hw) = (self.fresh("Ew"), self.fresh("Hw"));
        self.items
            .push(format!("fn {call}(f: fn() -> Unit) -> Unit {{ f() }}"));
        self.items
            .push(format!("fn {wr}(p: &mut Int) -> Unit {{ *p = 1 }}"));
        self.items
            .push(format!("effect {ew} {{ tail op put() -> Unit; }}"));
        self.items.push(format!(
            "handler {hw}(mut p: &mut Int) for {ew} {{ tail put() {{ *self.p = 1 }} }}"
        ));
        let w = self.rng.pick(&["*a = 1;", "*a = 1;", "let y = *a;"]);
        let body = match self.rng.below(if lock.is_some() { 8 } else { 7 }) {
            0 => format!("let a = m; {w}"),
            1 => format!("let f = || -> Unit {{ let a = m; {w} }}; f();"),
            2 => format!("{call}(|| -> Unit {{ let a = m; {w} }});"),
            3 => format!("let f = || -> Unit {{ let a = m; {w} }}; {call}(f);"),
            4 => format!(
                "let f = || -> Unit {{ let g = || -> Unit {{ let a = m; {w} }}; g() }}; f();"
            ),
            5 => format!("let a = m; {wr}(a);"),
            6 => format!("let a = m; with w = {hw}(a) {{ w.put() }};"),
            _ => format!(
                "let mu = mutex(0); lk.with_lock(&mu, |p: &mut Int| -> Unit {{ let a = m; {w} }});"
            ),
        };
        let k = self.rng.pick(&["1", "2", "2"]);
        let decl = "let x = 0; let m = &mut x;";
        let (outer, inner) = if self.chance(0.6) {
            (decl, "")
        } else {
            ("", decl)
        };
        let (lk_param, lk_arg) = match &lock {
            Some(l) => (", lk: Lock", format!(", {l}")),
            None => ("", String::new()),
        };
        self.items
            .push(format!("effect {e} {{ tail op go() -> Unit; }}"));
        self.items.push(format!(
            "handler {h}[th: Threads{lk_param}]() for {e} shared cross {{ tail go() {{ {outer} par[th] i in 0..{k} {{ {inner} {body} () }}; () }} }}"
        ));
        out.push(format!("with {c} = {h}[{th}{lk_arg}]() {{ {c}.go() }};"));
    }

    /// A `par` branch of a `shared cross` handler's clause storing, under `with_lock`, a borrow
    /// into a `Mutex[&Int]` declared outside the `par`, which the clause reads after it: of the
    /// branch's index, or of a local of the branch, both ended with it, or of a local declared
    /// outside the `par` (R-par-index-mutex-escape, borrow-liveness; decision 3666).
    fn par_index_store(&mut self, out: &mut Vec<String>) {
        let (Some(th), Some(lk)) = (self.root_cap(CapK::Threads), self.root_cap(CapK::Lock)) else {
            return;
        };
        let (e, h, c, r) = (
            self.fresh("Epi"),
            self.fresh("Hpi"),
            self.fresh("c"),
            self.fresh("r"),
        );
        let v = self.simple_int().code;
        let k = self.rng.pick(&["1", "2"]);
        let (decl, what) = match self.rng.below(4) {
            0 | 1 => ("", "&i"),
            2 => ("let j = i;", "&j"),
            _ => ("", "&z"),
        };
        self.items
            .push(format!("effect {e} {{ tail op get() -> Int; }}"));
        self.items.push(format!(
            "handler {h}[th: Threads, lk: Lock]() for {e} shared cross {{ tail get() {{ let z = {v}; let m = mutex<&Int>(&z); par[th] i in 0..{k} {{ {decl} lk.with_lock(&m, |p: &mut &Int| -> Unit {{ *p = {what} }}) }}; lk.with_lock(&m, |p: &mut &Int| -> Int {{ **p }}) }} }}"
        ));
        out.push(format!(
            "let {r} = with {c} = {h}[{th}, {lk}]() {{ {c}.get() }};"
        ));
    }

    /// Drop glue writing what a task of a `TExec` reads, where its value is destroyed by the
    /// executor's body after `yield_now()`, beside the task: through an `&mut` field (into an
    /// `N` local: an `Int` local is a task's copy), through a capability whose clause writes the
    /// region a `Ref` in its state points into, or through the `&mut` of a value a tracked arena
    /// stores, by `destroy`, by an `on_abort` guard on an aborting op's unwinding path, by
    /// destroying `replace`'s old value, or by a callee replacing the value behind its `&mut`
    /// parameter and destroying the old one; the neighbour destroys after the executor's `with`
    /// (R-spawn-glue-mut-field-destroy, R-spawn-glue-cap-clause-write,
    /// R-spawn-glue-tracked-release-mut, R-spawn-glue-callee-replaces-lent, data-race;
    /// decision 10270, where a destruction was compared with what runs beside it only by the
    /// region storage its drop row names, and 10271, where an `&mut` borrow wrote its place
    /// alone). The same-thread `spawn_local` neighbour is retired with same-thread children
    /// (decision 13271).
    fn glue_write_beside(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let (w, name) = (self.fresh("Gw"), self.fresh("glue_beside"));
        let glue = self.rng.below(3);
        let (setup, val, val2, read, result, wrap) = if glue == 1 {
            let (n, s, c) = (self.fresh("GwN"), self.fresh("GwSet"), self.fresh("GwCell"));
            self.items
                .push(format!("struct {n}: forget copy {{ v: Int }}"));
            self.items
                .push(format!("effect {s} {{ tail op set(v: Int) -> Unit; }}"));
            self.items.push(format!(
                "handler {c}<r: region>(mut h: Ref[r] {n}) for {s} {{ tail set(v: Int) {{ self.h.v = v }} }}"
            ));
            self.items.push(format!(
                "struct {w}: destruct {{ k: Int }} drop[c: {s}] {{ c.set(5) }}"
            ));
            (
                format!("let a = arena[al](); let r = alloc_ref(a, {n} {{ v: 1 }});"),
                format!("{w} {{ k: 1 }}"),
                format!("{w} {{ k: 2 }}"),
                "let z = r.v;",
                "r.v",
                Some((format!("with c = {c}(r) {{"), "};")),
            )
        } else {
            self.need("N");
            self.items.push(format!(
                "struct {w}: destruct {{ m: &mut Int }} drop {{ *self.m = 5; }}"
            ));
            (
                "let x = N { x: 1 }; let y = N { x: 2 };".to_string(),
                format!("{w} {{ m: &mut x.x }}"),
                format!("{w} {{ m: &mut y.x }}"),
                "let z = x.x;",
                "x.x +% y.x",
                None,
            )
        };
        let route = match glue {
            2 => 3,
            0 => [0, 1, 2, 4][self.rng.below(4)],
            _ => self.rng.below(3),
        };
        let (before, after) = match route {
            0 => (format!("let v = {val};"), "destroy v;".to_string()),
            1 => (
                format!("let v = {val};"),
                "let k = e.op() on_abort { destroy v }; destroy v;".to_string(),
            ),
            2 => (
                format!("let v = {val};"),
                format!("let o = replace(&mut v, {val2}); destroy o; destroy v;"),
            ),
            4 => {
                let set = self.fresh("gw_set");
                self.items.push(format!(
                    "fn {set}(p: &mut {w}, q: {w}) -> Unit {{ let o = replace(p, q); destroy o }}"
                ));
                (format!("let v = {val};"), format!("{set}(&mut v, {val2});"))
            }
            _ => (
                format!("let t = tracked_arena[al](); let h = alloc_ref(t, {val});"),
                "destroy t;".to_string(),
            ),
        };
        // The callee's value outlives the spawning block: only the call runs beside the child.
        let (outside, before, tail) = match route {
            4 => (before, String::new(), "destroy v;"),
            _ => (String::new(), before, ""),
        };
        let mut core = match self.rng.below(4) {
            // The neighbour: a task joined first.
            0 => format!(
                "{outside} {before} with n = TExec[th](slots[al]()) {{ n.spawn(|| -> Unit {{ {read} () }}); () }}; {after} {tail}"
            ),
            _ => format!(
                "{outside} with n = TExec[th](slots[al]()) {{ n.yield_now(); {before} n.spawn(|| -> Unit {{ {read} () }}); {after} () }}; {tail}"
            ),
        };
        if route == 1 {
            let (e, f) = (self.fresh("GwE"), self.fresh("GwF"));
            self.items
                .push(format!("effect {e} {{ fallible op op() -> Int; }}"));
            self.items.push(format!(
                "handler {f} for {e} {{ fallible op() {{ abort(0) }} }}"
            ));
            core = format!("let kk = with e = {f} {{ {core} 0 }};");
        }
        if let Some((open, close)) = wrap {
            core = format!("{open} {core} () {close}");
        }
        self.items.push(format!(
            "fn {name}[al: Alloc, th: Threads]() -> Int {{ {setup} {core} {result} }}"
        ));
        let call = Val::int(format!("{name}[{al}, {th}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A handler's clause hands a task the node its field holds (a `Ref` into an arena, by
    /// value or behind `&`) through its Δ_inst `Tasks`, while the `with` body, run beside the
    /// task after the executor's `yield_now()`, writes the node through a copy of the handle, or
    /// only reads it, or writes it after the executor's `with`: directly, in a closure it calls
    /// by name, or in a closure literal or a bound closure it hands to a callee
    /// (R-spawn-with-body-closure-literal-beside, data-race; decision 780; the task form of the
    /// `elsewhere` child, decision 13275, the review of PortGen's `wb2.w`, whose base hole the
    /// RegionTask branch refuses with R-Escape).
    fn with_beside_ref_write(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let (n, far, go) = (self.fresh("Bn"), self.fresh("Far"), self.fresh("Go"));
        let (call, name) = (self.fresh("bcall"), self.fresh("beside_ref"));
        self.items
            .push(format!("struct {n}: forget copy {{ v: Int }}"));
        self.items
            .push(format!("effect {go} {{ tail op go() -> Unit; }}"));
        let (field, arg, read) = if self.chance(0.5) {
            (format!("r: Ref[q] {n}"), "r", "p.v")
        } else {
            (format!("r: &Ref[q] {n}"), "&r", "(*p).v")
        };
        self.items.push(format!(
            "handler {far}<q: region>[ex: Tasks]({field}) for {go} shared cross {{ tail go() {{ let p = self.r; ex.spawn(|| -> Unit {{ let x = {read}; if x == 5 {{ event(\"b5\") }} else {{ event(\"b1\") }} }}) }} }}"
        ));
        self.items
            .push(format!("fn {call}(f: fn() -> Unit) -> Unit {{ f() }}"));
        let w = self.rng.pick(&["r2.v = 5;", "r2.v = 5;", "let y = r2.v;"]);
        let body = match self.rng.below(4) {
            0 => w.to_string(),
            1 => format!("let f = || -> Unit {{ {w} }}; f();"),
            2 => format!("{call}(|| -> Unit {{ {w} }});"),
            _ => format!("let f = || -> Unit {{ {w} }}; {call}(f);"),
        };
        let (during, after) = if self.chance(0.8) {
            (body, String::new())
        } else {
            (String::new(), body)
        };
        self.items.push(format!(
            "fn {name}[al: Alloc, th: Threads]() -> Int {{ let a = arena[al](); let r = alloc_ref(a, {n} {{ v: 1 }}); let r2 = r; with ex = TExec[th](slots[al]()) {{ ex.yield_now(); with s = {far}[ex]({arg}) {{ s.go(); {during} () }} }}; {after} r.v }}"
        ));
        let call = Val::int(format!("{name}[{al}, {th}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Allocations through one arena from two strands: the `par` branches of a `shared cross`
    /// handler's clause, or a task of a `TExec` and the executor's body after `yield_now()`,
    /// each through the arena itself (`alloc_ref`) or its `alloc` capability (`new`,
    /// `alloc_raw`, `dyn`, `rc`, a call handed it, an inner arena backed by it); the neighbours
    /// allocate through an arena of their own or before the strands start
    /// (R-par-finally-arena-new, R-spawn-arena-new-child-parent, data-race; decision 774).
    fn owner_alloc_race(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (s, g) = (self.fresh("Oa"), self.fresh("oa_box"));
        self.items.push(format!("struct {s}: forget {{ v: Int }}"));
        self.items.push(format!(
            "fn {g}[c: Alloc](v: Int) -> Unit {{ let b = new[c] {s} {{ v: v }}; destroy[c] b }}"
        ));
        // One allocation through owner `o` of a value `v`, its bindings fresh: a child's names
        // may not meet the parent's.
        let alloc = |me: &mut Self, o: &str, v: &str| {
            let (x, t) = (me.fresh("x"), me.fresh("t"));
            match me.rng.below(7) {
                0 => format!(
                    "with {o} {{ let {x} = new[{o}.alloc] {s} {{ v: {v} }}; destroy[] {x} }};"
                ),
                1 => format!("with {o} {{ let {x} = alloc_raw<Int>[{o}.alloc](1usize); () }};"),
                2 => format!(
                    "with {o} {{ let {x} = dyn[{o}.alloc] || -> Int {{ {v} }}; destroy[] {x} }};"
                ),
                3 => format!("let {x} = alloc_ref({o}, {v});"),
                4 => format!("with {o} {{ {g}[{o}.alloc]({v}) }};"),
                5 => format!("with {o} {{ let {x} = rc[{o}.alloc]({v}); destroy[] {x} }};"),
                _ => format!(
                    "let {t} = with {o} {{ arena[{o}.alloc]() }}; let {x} = alloc_ref({t}, {v}); destroy {t};"
                ),
            }
        };
        // Through the shared arena `a`, or through one of the strand's own over `cap`.
        let strand = |me: &mut Self, v: &str, cap: &str| {
            if me.chance(0.7) {
                alloc(me, "a", v)
            } else {
                let b = me.fresh("b");
                format!(
                    "let {b} = arena[{cap}](); {} destroy {b};",
                    alloc(me, &b, v)
                )
            }
        };
        let Some(th) = self.root_cap(CapK::Threads) else {
            return;
        };
        if self.chance(0.4) {
            self.need("TExec");
            let child = strand(self, "1", &al);
            let parent = if self.chance(0.8) {
                strand(self, "2", &al)
            } else {
                String::new()
            };
            let (before, during) = if self.chance(0.2) {
                (parent, String::new())
            } else {
                (String::new(), parent)
            };
            out.push(format!(
                "{{ let a = arena[{al}](); {before} with n = TExec[{th}](slots[{al}]()) {{ n.yield_now(); n.spawn(|| -> Unit {{ {child} }}); {during} () }}; destroy a; () }};"
            ));
            return;
        }
        let (e, h, c) = (self.fresh("Ea"), self.fresh("Ha"), self.fresh("c"));
        let k = self.rng.pick(&["1", "2", "2"]);
        let (before, inside) = if self.chance(0.2) {
            (strand(self, "0", "al"), "()".to_string())
        } else {
            (String::new(), strand(self, "i", "al"))
        };
        self.items
            .push(format!("effect {e} {{ tail op go() -> Unit; }}"));
        self.items.push(format!(
            "handler {h}[th: Threads, al: Alloc]() for {e} shared cross {{ tail go() {{ let a = arena[al](); {before} par[th] i in 0..{k} {{ {inside} }}; destroy a }} }}"
        ));
        out.push(format!("with {c} = {h}[{th}, {al}]() {{ {c}.go() }};"));
    }

    /// A closure that stores `&b.x` into a capture and throws, the store on its body's path or
    /// in a guard its abort runs, then (or not) a second guard replacing `b`; called under a
    /// guard that replaces `b` and reads `*r`, or reads only, and `*r` read past the `with` or
    /// not. The call's abort path holds what the body stored on its way out, and what ended it
    /// there (R-closure-abort-store-caller-guard, R-closure-abort-guards-store-then-end,
    /// object-liveness; decision 725).
    fn closure_abort_store(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, c, name) = (
            self.fresh("Ab"),
            self.fresh("Catch"),
            self.fresh("abort_store"),
        );
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        self.items.push(format!(
            "handler {c} for Throw {{ raise throw(m: Str) {{ 0 }} }}"
        ));
        let store = "let o = replace(&mut r, &b.x); forget o;";
        let write = format!("let m = replace(&mut b, new[a] {p} {{ x: 2 }}); destroy m;");
        let body = match self.rng.below(3) {
            0 => format!("{store} t.throw(\"x\")"),
            1 => format!("t.throw(\"x\") on_abort {{ {store} }}"),
            _ => format!("{{ t.throw(\"x\") on_abort {{ {store} }} }} on_abort {{ {write} }}"),
        };
        let guard = match self.chance(0.5) {
            true => format!("{write} let w = *r; forget w;"),
            false => "let w = *r; forget w;".to_string(),
        };
        let read = if self.chance(0.5) { "*r" } else { "0" };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let b = new[a] {p} {{ x: 1 }};\n    let s = 0;\n    let r = &s;\n    let v = with t = {c} {{\n        let f = || -> Unit {{ {body} }};\n        {{ f() }} on_abort {{ {guard} }};\n        1\n    }};\n    let u = {read};\n    destroy b;\n    v +% u\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A canonical guard whose consumer writes, or only reads, a node through a `Ref` handle
    /// its value holds, crossed by an abort (or not) in a `TExec`'s body after `yield_now()`,
    /// while a task that reads (or does not read) the node may run: the guard is the call of
    /// its consumer, which writes the region's storage beside that task
    /// (R-spawn-canonical-run-ref-write, data-race; decision 720).
    fn canonical_ref_write(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let (n, t, g, name) = (
            self.fresh("Cn"),
            self.fresh("Ctx"),
            self.fresh("undo_c"),
            self.fresh("canon_ref"),
        );
        let body = if self.chance(0.7) {
            "tx.r.v = 5;"
        } else {
            "let y = tx.r.v;"
        };
        self.items.push(format!(
            "struct {n}: forget copy {{ v: Int }}\n#[on_abort = {g}]\nstruct {t}: linear {{ r: Ref[home] {n} }}\nfn {g}(tx: {t}) -> Unit {{ {body} discard tx }}"
        ));
        let child = if self.chance(0.8) {
            "let y = r.v; if y == 5 { event(\"c5\") } else { event(\"c1\") }"
        } else {
            "()"
        };
        let k = self.rng.pick(&["0 -% 1", "1"]);
        // As R-spawn-canonical-run-ref-write's port: the body hands the task over, then yields
        // (`tx` guarded across it) so the rest runs beside the task, with `Catch` inside it.
        let h = self.catch_item();
        self.items.push(format!(
            "fn {name}[al: Alloc, th: Threads]() -> Int {{\n    let a = arena[al]();\n    let r = alloc_ref(a, {n} {{ v: 1 }});\n    let tx = {t} {{ r: r }};\n    with m = TExec[th](slots[al]()) {{\n        m.spawn(|| -> Unit {{ {child}; }});\n        m.yield_now() on_abort tx;\n        with c = {h} {{ let k = (if {k} < 0 {{ c.throw(\"neg\") }} else {{ 1 }}) on_abort tx; discard tx }}\n    }};\n    0\n}}"
        ));
        let call = Val::int(format!("{name}[{al}, {th}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A generic linear struct `P<A, B>` whose canonical consumer spells its own type parameters
    /// alike, swapped or apart and needs `Sk<·>` at one of them, guarded across a `coin()` throw
    /// at `P<Int, Str>` or `P<Str, Int>` under the `Sk<Int>` and `Sk<Str>` handlers, both or
    /// one (sloppy when the consumer's is missing: R-Canonical). The guard supplies the
    /// consumer's instance at the struct's arguments, never by the struct's parameter names
    /// (A-canonical-consumer-own-tparams, R-canonical-consumer-own-tparams-cap-missing,
    /// ambient; decision 3714).
    fn canonical_generic_consumer(&mut self, out: &mut Vec<String>) {
        let (e, hi, hs, p, g, name) = (
            self.fresh("Sk"),
            self.fresh("HSi"),
            self.fresh("HSs"),
            self.fresh("Pc"),
            self.fresh("undo_g"),
            self.fresh("canon_gen"),
        );
        // (consumer type parameters, its parameter's arguments, the `Sk` argument, the field put)
        let (tps, args, sk, field) = match self.rng.below(4) {
            0 => ("A: copy, B: copy", "A, B", "A", "a"),
            1 => ("B: copy, A: copy", "B, A", "B", "a"),
            2 => ("X: copy, Y: copy", "X, Y", "Y", "b"),
            _ => ("B: copy, A: copy", "B, A", "A", "b"),
        };
        self.items
            .push(format!("effect {e}<T> {{ tail op put(x: T) -> Unit; }}"));
        self.items.push(format!(
            "handler {hi} for {e}<Int> {{ tail put(x: Int) {{ event(\"sk-int\") }} }}"
        ));
        self.items.push(format!(
            "handler {hs} for {e}<Str> {{ tail put(x: Str) {{ event(\"sk-str\") }} }}"
        ));
        self.items.push(format!(
            "#[on_abort = {g}]\nstruct {p}<A: copy, B: copy>: linear {{ a: A, b: B }}\nfn {g}<{tps}>[s: {e}<{sk}>](p: {p}<{args}>) -> Unit {{ s.put(p.{field}); discard p }}"
        ));
        let (targs, lit) = if self.chance(0.5) {
            ("Int, Str", "a: 1, b: \"x\"")
        } else {
            ("Str, Int", "a: \"x\", b: 1")
        };
        let (open, close) = match self.rng.below(4) {
            0 | 1 => (format!("with si = {hi} {{ with ss = {hs} {{"), "} }"),
            2 => (format!("with si = {hi} {{"), "}"),
            _ => (format!("with ss = {hs} {{"), "}"),
        };
        self.items.push(format!(
            "fn {name}[t: Throw]() -> Int {{\n    {open}\n        let p = {p}<{targs}> {{ {lit} }};\n        let k = (if coin() {{ t.throw(\"m\") }} else {{ 1 }}) on_abort p;\n        discard p;\n        k\n    {close}\n}}"
        ));
        let (h, c) = (self.fresh("Catchg"), self.fresh("cc"));
        self.items.push(format!(
            "handler {h} for Throw {{ raise throw(m: Str) {{ event(\"{h}\"); 0 }} }}"
        ));
        let call = Val::int(format!("with {c} = {h} {{ {name}[{c}]() }}")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A boxed closure (R-Dyn, corpus.md §5.W.18): a `dyn` literal over a copied capture,
    /// `mut` and writing it or not, called directly, through `&`/`&mut`, with an `Ep`
    /// capability supplied per call, or moved into a second box, then destroyed; its body may
    /// suspend on a `LocalExecutor` it installs. Sloppy variants capture a borrow or the
    /// enclosing `Ep`, write the capture without `mut`, call a `mut` box through `&`, call the
    /// box after `destroy`, leak it, or install `WorkStealing`, which moves the task while the
    /// caller holds the exclusive `HEp` (R-dyn-body-migrates; decision 710).
    fn dyn_box(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(_)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        self.need("HEp");
        let flaw = if self.chance(self.sloppy) {
            self.rng.below(7)
        } else {
            7
        };
        let v = self.simple_int().code;
        let (n, h) = (self.fresh("dn"), self.fresh("dh"));
        let mut c = self.fresh("dc");
        let mut s = vec![format!("let {n} = {v};")];
        let mutable = flaw == 2 || (flaw != 1 && self.chance(0.4));
        let write = flaw == 1 || (mutable && self.chance(0.7));
        let read = if flaw == 0 {
            let r = self.fresh("dr");
            s.push(format!("let {r} = &{n};"));
            format!("*{r}")
        } else {
            n.clone()
        };
        let mut body = Vec::new();
        if write {
            body.push(format!("{n} = {n} +% 1;"));
        }
        let waits = flaw == 6 || (flaw == 7 && self.chance(0.2));
        if waits {
            let exec = if flaw == 6 {
                "WorkStealing"
            } else {
                "LocalExecutor"
            };
            body.push(format!("with io = {exec} {{ io.readable() }};"));
        }
        // How the capability `Ep` reaches the body: not at all, per call, or captured.
        let caps = match (flaw, self.rng.below(3)) {
            (3, _) => {
                body.push(format!("{h}.ping();"));
                ""
            }
            (_, 0) => {
                body.push("e.ping();".to_string());
                "fn[e: Ep] "
            }
            _ => "",
        };
        let per_call = !caps.is_empty();
        let m = if mutable { "mut " } else { "" };
        let body = render_block(&body, Some(&read));
        s.push(format!("let {c} = dyn[{al}] {m}{caps}|| -> Int {body};"));
        let args = if per_call {
            format!("[{h}]")
        } else {
            String::new()
        };
        let how = if flaw == 2 { 0 } else { self.rng.below(4) };
        let call = match how {
            0 if flaw == 2 || (!mutable && !per_call) => {
                let k = if mutable { "dyn_shr_mut" } else { "dyn_shr" };
                self.need(k);
                format!("{k}(&{c})")
            }
            1 if mutable && !per_call => {
                self.need("dyn_excl");
                format!("dyn_excl(&mut {c})")
            }
            2 if !mutable && !per_call => {
                let c2 = self.fresh("dc");
                s.push(format!("let {c2} = dyn[{al}] || -> Int {{ {c}() +% 1 }};"));
                c = c2;
                format!("{c}()")
            }
            _ => format!("{c}{args}()"),
        };
        let a = self.fresh("da");
        s.push(format!("let {a} = {call};"));
        // The exclusive `HEp`, used after a call that may have moved the task.
        if waits {
            s.push(format!("{h}.ping();"));
        }
        match flaw {
            4 => {
                s.push(format!("destroy {c};"));
                let again = self.fresh("da");
                s.push(format!("let {again} = {c}{args}();"));
            }
            5 => {}
            _ => s.push(format!("destroy {c};")),
        }
        let inner = render_block(&s, Some(&a));
        self.bind_int(out, "x", format!("with {h} = HEp(0) {inner}"));
    }

    /// A boxed closure whose type is marked `&` (R-Dyn clauses 3 and 9, decision 9955): it
    /// copies in a borrow of a local, or only the local's `copy` value, `mut` or not, and is
    /// called while the local lives. Sloppy variants box the borrow unmarked (R-Dyn), make the
    /// box in a block whose local it borrows and use it after (R-Escape), or write the local
    /// while the box holds its loan (R-Loan).
    fn dyn_marked(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(_)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        let flaw = if self.chance(self.sloppy) {
            self.rng.below(3)
        } else {
            3
        };
        let v = self.simple_int().code;
        let (n, r, c, a) = (
            self.fresh("mn"),
            self.fresh("mr"),
            self.fresh("mc"),
            self.fresh("ma"),
        );
        let m = if self.chance(0.4) { "mut " } else { "" };
        let mark = if flaw == 0 { "" } else { "& " };
        let by_value = flaw == 3 && self.chance(0.3);
        let read = if by_value { n.clone() } else { format!("*{r}") };
        let lit = format!("dyn[{al}] {m}{mark}|| -> Int {{ {read} +% 1 }}");
        let mut s = Vec::new();
        if flaw == 1 {
            s.push(format!(
                "let {c} = {{ let {n} = {v}; let {r} = &{n}; {lit} }};"
            ));
        } else {
            s.push(format!("let {n} = {v};"));
            if !by_value {
                s.push(format!("let {r} = &{n};"));
            }
            s.push(format!("let {c} = {lit};"));
            if flaw == 2 {
                s.push(format!("{n} = {n} +% 1;"));
            }
        }
        s.push(format!("let {a} = {c}();"));
        s.push(format!("destroy {c};"));
        let inner = render_block(&s, Some(&a));
        self.bind_int(out, "x", inner);
    }

    /// An owner over a user `Alloc`, exclusive or `shared`, used where another thread may run
    /// it: a task of a `TExec`, code after a suspension that may migrate, the release at a
    /// block's end of an owner consumed on only some paths before it (decision 702), a task a
    /// clause hands its Δ_inst `Tasks` (R-Spawn clause 6, R-Owner clause 5; decision 660), the
    /// `finally` of a handler whose state holds
    /// it, which waits and then destroys it, allocates through it or hands it to a callee
    /// (decision 714), or a closure a callee hands it to through a callback parameter (the
    /// caller's owner, passed on or not, or the callee's own), which waits and then allocates
    /// through or releases it (decision 2180). Its allocation or release enters the backing on
    /// the thread it runs on; the `shared` and destroy-before-the-wait variants are the
    /// neighbours (the same-thread nursery's is retired with same-thread children, decision
    /// 13271).
    fn owner_backing_thread(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let h = self.fresh("Bk");
        let mode = if self.chance(0.5) { " shared" } else { "" };
        self.items.push(format!(
            "handler {h}[up: Alloc] for Alloc region up{mode} {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        let (t, s, n) = (self.fresh("bt"), self.fresh("bs"), self.fresh("bn"));
        let size = self.rng.pick(&["8", "5000"]);
        let use_s =
            |s: &str| format!("with {s} {{ let f = alloc_raw<Int>[{s}.alloc]({size}usize); () }}");
        let th = self.root_cap(CapK::Threads);
        let body = match (self.rng.below(5), th) {
            (0, Some(th)) => {
                self.need("TExec");
                format!(
                    "let {s} = arena[{t}](); with {n} = TExec[{th}](slots[{al}]()) {{ {n}.spawn(|| -> Unit {{ {}; }}); () }}; forget {s};",
                    use_s(&s)
                )
            }
            (0 | 1, _) => {
                let io = self.fresh("io");
                let wait = self.executor_wait(&io, 0.7);
                if self.chance(0.5) {
                    format!("let {s} = arena[{t}](); {wait}; {}; forget {s};", use_s(&s))
                } else {
                    // Consumed on some paths only, so released at the block's end, after the
                    // wait, on the others: the release enters the backing there (decision 702).
                    let cond = self.rng.pick(&["coin()", "false"]);
                    let end = self.rng.pick(&["forget", "destroy"]);
                    format!(
                        "let {s} = arena[{t}](); {}; if {cond} {{ {end} {s} }} else {{ () }}; {wait};",
                        use_s(&s)
                    )
                }
            }
            (2, Some(th)) => {
                let (e, v, w) = (self.fresh("Eg"), self.fresh("Vg"), self.fresh("vg"));
                let dispatch = self.rng.pick(&[" cross", ""]);
                self.items
                    .push(format!("effect {e} {{ tail op go() -> Unit; }}"));
                self.need("TExec");
                self.items.push(format!(
                    "handler {v}[a: Alloc, sp: Tasks{dispatch}] for {e} {{ tail go() {{ sp.spawn(|| -> Unit {{ let s = arena[a](); {}; forget s; }}) }} }}",
                    use_s("s")
                ));
                format!(
                    "with {n} = TExec[{th}](slots[{al}]()) {{ with {w} = {v}[{t}, {n}] {{ {w}.go() }} }};"
                )
            }
            (3, _) => {
                let (io, b) = (self.fresh("io"), self.fresh("bb"));
                let wait = self.executor_wait(&io, 0.7);
                let after = if self.chance(0.5) {
                    use_s(&b)
                } else {
                    "()".to_string()
                };
                let closure = format!("|{b}: Arena| -> Unit {{ {}; {wait}; {after} }}", use_s(&b));
                let ap = self.fresh("bap");
                self.items.push(format!(
                    "fn {ap}(a: Arena, f: fn(Arena) -> Unit) -> Unit {{ f(a) }}"
                ));
                match self.rng.below(3) {
                    0 => format!("let {s} = arena[{t}](); {ap}({s}, {closure});"),
                    1 => {
                        let mid = self.fresh("bmid");
                        self.items.push(format!(
                            "fn {mid}(a: Arena, f: fn(Arena) -> Unit) -> Unit {{ {ap}(a, f) }}"
                        ));
                        format!("let {s} = arena[{t}](); {mid}({s}, {closure});")
                    }
                    _ => {
                        let mk = self.fresh("bmk");
                        self.items.push(format!(
                            "fn {mk}[a: Alloc](f: fn(Arena) -> Unit) -> Unit {{ {ap}(arena[a](), f) }}"
                        ));
                        format!("{mk}[{t}]({closure});")
                    }
                }
            }
            _ => {
                let (e, k, kn) = (self.fresh("Eb"), self.fresh("Kb"), self.fresh("kb"));
                let io = self.fresh("io");
                let wait = self.inline_wait(&io, 0.7);
                self.items
                    .push(format!("effect {e} {{ tail op e() -> Unit; }}"));
                let fin = match self.rng.below(4) {
                    0 => format!("let n = self.nodes; {wait}; destroy n"),
                    1 => format!(
                        "{wait}; let g = gen_new(self.nodes, 5); let n = self.nodes; destroy n"
                    ),
                    2 => {
                        let f = self.fresh("bdrop");
                        self.items
                            .push(format!("fn {f}(q: Pool) -> Unit {{ destroy q }}"));
                        format!("let n = self.nodes; {wait}; {f}(n)")
                    }
                    _ => format!("let n = self.nodes; destroy n; {wait}"),
                };
                self.items.push(format!(
                    "handler {k}(nodes: Pool) for {e} {{ tail e() {{ let g = gen_new(self.nodes, 5); () }} finally {{ {fin} }} }}"
                ));
                format!("with {kn} = {k}(pool[{t}]()) {{ {kn}.e() }};")
            }
        };
        out.push(format!("with {t} = {h}[{al}] {{ {body} }};"));
    }

    /// A frame that is a chunk of a user `Alloc`, exclusive (with state) or `shared`, and code
    /// in it that may move the task (`WorkStealing`) or not (`LocalExecutor`): a clause run
    /// above a non-tail `resume` (R-FrameAlloc clause 6). The chunk goes back through the
    /// allocator's `free` where the frame ends, on the thread it ended on (R-Migrate clause 2;
    /// decision 6600): a handler's frame capability is checked at its `with` (`holds_frames`).
    /// The `shared` and `LocalExecutor` variants are the neighbours. A recursive call's chunk
    /// (clause 5) is left out: an unchecked run takes none, so no monitor witnesses it. The
    /// deferred child's task frame (clause 11; decisions 6602, 6604), its nursery a `Nursery`,
    /// a `NurseryOn` or a `cross` `Spawn` handler, is retired with deferral (decision 13271).
    /// `owner_backing_thread`'s children never suspend, and io's pool-backed frames come from
    /// owners or stateless handlers under `LocalExecutor`.
    fn child_frame_thread(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (h, t) = (self.fresh("Fc"), self.fresh("fc"));
        let (decl, args, count) = match self.chance(0.5) {
            true => ("(mut n: Int) for Alloc", "(0)", "self.n = self.n +% 1; "),
            false => (" for Alloc shared", "", ""),
        };
        let ctor = format!("{h}[{al}]{args}");
        self.items.push(format!(
            "handler {h}[up: Alloc]{decl} region up {{ tail alloc(l: Layout) {{ {count}up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        let io = self.fresh("io");
        let wait = self.executor_wait(&io, 0.7);
        let (e, k, kn) = (self.fresh("Ef"), self.fresh("Kf"), self.fresh("kf"));
        self.items
            .push(format!("effect {e} {{ once op y() -> Unit; }}"));
        self.items.push(format!(
            "handler {k}[a: Alloc](mut c: Int) for {e} {{ once y() cont k {{ self.c = self.c +% 1; resume k(()); () }} }}"
        ));
        let body = format!("with {kn} = {k}[{t}](0) {{ {kn}.y(); {kn}.y(); {wait} }}");
        out.push(format!("with {t} = {ctor} {{ {body} }};"));
    }

    /// A handler's clause or `finally` handing an op of its Δ_inst `h` a closure that enters its
    /// Δ_inst `g` (performing on it, or through a handler over `g` it installs; through a
    /// same-thread child it spawns is retired, decision 13271), the `with` supplying one
    /// instance for both, a handler over `h` for `g`, two, or a handler over `g` for `h`
    /// (decision 9750: the
    /// `with` judges the clause's `g ↦ h` as a call judges a function's, R-Loan clause 13).
    /// `run` calls its callback directly, through a local closure or through a helper.
    /// Neighbours: two instances, `h` a handler over `g`, a closure entering nothing.
    fn inst_alias_reentry(&mut self, out: &mut Vec<String>) {
        let (e, hd, fw) = (self.fresh("Eb"), self.fresh("Hb"), self.fresh("Fb"));
        let (ge, w) = (self.fresh("Gb"), self.fresh("Wb"));
        self.items.push(format!(
            "effect {e} {{ tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }}"
        ));
        let run = match self.rng.below(3) {
            0 => "f()".to_string(),
            1 => "let c = || -> Unit { f() }; c()".to_string(),
            _ => {
                let c = self.fresh("callb");
                self.items
                    .push(format!("fn {c}(f: fn() -> Unit) -> Unit {{ f() }}"));
                format!("{c}[](f)")
            }
        };
        self.items.push(format!(
            "handler {hd}(mut n: Int) for {e} {{ tail run(f: fn() -> Unit) {{ self.n = 1; {run}; self.n = self.n +% 1 }} tail ping() {{ self.n = self.n +% 10 }} }}"
        ));
        self.items.push(format!(
            "handler {fw}[h: {e}] for {e} {{ tail run(f: fn() -> Unit) {{ h.ping(); f() }} tail ping() {{ h.ping() }} }}"
        ));
        self.items
            .push(format!("effect {ge} {{ tail op go() -> Unit; }}"));
        let body = match self.rng.below(4) {
            // The closure's same-thread `Nursery` child that enters `g` is retired with
            // same-thread children (decision 13271): the closure enters it itself.
            0 | 1 => "h.run(|| -> Unit { g.ping() })".to_string(),
            2 => format!("with x = {fw}[g] {{ h.run(|| -> Unit {{ x.ping() }}) }}"),
            _ => "h.run(|| -> Unit { () }); g.ping()".to_string(),
        };
        let code = match self.chance(0.3) {
            true => format!("tail go() {{ () }} finally {{ {body} }}"),
            false => format!("tail go() {{ {body} }}"),
        };
        self.items
            .push(format!("handler {w}[h: {e}, g: {e}] for {ge} {{ {code} }}"));
        let (hv, gv, wv) = (self.fresh("hb"), self.fresh("gb"), self.fresh("wb"));
        let inst = |a: &str, b: &str| format!("with {wv} = {w}[{a}, {b}] {{ {wv}.go() }}");
        out.push(match self.rng.below(4) {
            0 => format!("with {hv} = {hd}(0) {{ {} }};", inst(&hv, &hv)),
            1 => format!(
                "with {hv} = {hd}(0) {{ with {gv} = {fw}[{hv}] {{ {} }} }};",
                inst(&hv, &gv)
            ),
            2 => format!(
                "with {hv} = {hd}(0) {{ with {gv} = {hd}(0) {{ {} }} }};",
                inst(&hv, &gv)
            ),
            _ => format!(
                "with {gv} = {hd}(0) {{ with {hv} = {fw}[{gv}] {{ {} }} }};",
                inst(&hv, &gv)
            ),
        });
    }

    /// Code over two capabilities `h` and `d` of one effect that hands a callee, which hands
    /// `h.run` a closure performing on its other parameter, a handler it installs over `d`,
    /// directly or over another handler: a function, a function calling it, a clause, or a
    /// closure handed on over both or over `d` alone, `h` captured and its holder supplying a
    /// handler over what it is given (decisions 16510, 16511: a pair is of all that entering its
    /// first capability enters, and a holder makes what it supplies of what it is given).
    /// Neighbours: two instances, `h` a handler over `d`.
    fn installed_alias_reentry(&mut self, out: &mut Vec<String>) {
        let (e, hd, fw) = (self.fresh("Ed"), self.fresh("Hd"), self.fresh("Fd"));
        let (ge, gw, gg) = (self.fresh("Gd"), self.fresh("Kd"), self.fresh("Jd"));
        let k = self.fresh("calld");
        self.items.push(format!(
            "effect {e} {{ tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {hd}(mut n: Int) for {e} {{ tail run(f: fn() -> Unit) {{ self.n = 1; f(); self.n = self.n +% 1 }} tail ping() {{ self.n = self.n +% 10 }} }}"
        ));
        self.items.push(format!(
            "handler {fw}[h: {e}] for {e} {{ tail run(f: fn() -> Unit) {{ h.ping(); f() }} tail ping() {{ h.ping() }} }}"
        ));
        self.items
            .push(format!("effect {ge} {{ tail op go() -> Unit; }}"));
        self.items.push(format!(
            "handler {gw}[h: {e}] for {ge} {{ tail go() {{ h.ping() }} }}"
        ));
        self.items.push(format!(
            "handler {gg}[g: {ge}] for {ge} {{ tail go() {{ g.go() }} }}"
        ));
        self.items.push(format!(
            "fn {k}[h: {e}, g: {ge}]() -> Unit {{ h.run(|| -> Unit {{ g.go() }}) }}"
        ));
        let deep = self.chance(0.3);
        let body = |h: &str, d: &str| match deep {
            false => format!("with x = {gw}[{d}] {{ {k}[{h}, x]() }}"),
            true => format!("with y = {gw}[{d}] {{ with x = {gg}[y] {{ {k}[{h}, x]() }} }}"),
        };
        let (hv, dv) = (self.fresh("hd"), self.fresh("dd"));
        let (caps, own) = (format!("h: {e}, d: {e}"), body("h", "d"));
        let u = self.fresh("overd");
        let code = match self.rng.below(5) {
            0 => {
                self.items
                    .push(format!("fn {u}[{caps}]() -> Unit {{ {own} }}"));
                format!("{u}[{hv}, {dv}]()")
            }
            1 => {
                let u2 = self.fresh("overd");
                self.items
                    .push(format!("fn {u}[{caps}]() -> Unit {{ {own} }}"));
                self.items
                    .push(format!("fn {u2}[{caps}]() -> Unit {{ {u}[h, d]() }}"));
                format!("{u2}[{hv}, {dv}]()")
            }
            2 => {
                let (w, c) = (self.fresh("Wd"), self.fresh("wd"));
                self.items.push(format!(
                    "handler {w}[{caps}] for {ge} {{ tail go() {{ {own} }} }}"
                ));
                format!("with {c} = {w}[{hv}, {dv}] {{ {c}.go() }}")
            }
            3 => {
                self.items.push(format!(
                    "fn {u}[{caps}](j: fn[h: {e} any, d: {e} any]() -> Unit) -> Unit {{ j[h, d]() }}"
                ));
                let by_name = self.chance(0.5);
                let literal = format!("fn[h: {e} any, d: {e} any] || -> Unit {{ {own} }}");
                match by_name {
                    true => {
                        let j = self.fresh("jd");
                        format!("let {j} = {literal}; {j}[{hv}, {dv}]()")
                    }
                    false => format!("{u}[{hv}, {dv}]({literal})"),
                }
            }
            _ => {
                self.items.push(format!(
                    "fn {u}[d: {e}](j: fn[d: {e} any]() -> Unit) -> Unit {{ with x = {fw}[d] {{ j[x]() }} }}"
                ));
                let own = body(&hv, "d");
                format!("{u}[{dv}](fn[d: {e} any] || -> Unit {{ {own} }})")
            }
        };
        out.push(match self.rng.below(4) {
            0 => {
                let code = code.replace(dv.as_str(), hv.as_str());
                format!("with {hv} = {hd}(0) {{ {code} }};")
            }
            1 => format!("with {hv} = {hd}(0) {{ with {dv} = {fw}[{hv}] {{ {code} }} }};"),
            2 => format!("with {hv} = {hd}(0) {{ with {dv} = {hd}(0) {{ {code} }} }};"),
            _ => format!("with {dv} = {hd}(0) {{ with {hv} = {fw}[{dv}] {{ {code} }} }};"),
        });
    }

    /// A `shared` instance entered by the closure handed to one of its ops, which its receiver
    /// admits where the clause calls it at the perform site (`run`, `trial`) and not where it runs
    /// it at the instance's own delimiter (`park`; decision 16515): directly, through a
    /// function, a callback, or a closure called with the instance as its own parameter.
    /// Neighbour: an exclusive instance, for which each is refused.
    fn shared_reentry(&mut self, out: &mut Vec<String>) {
        let (e, h, f) = (self.fresh("Es"), self.fresh("Hs"), self.fresh("runs"));
        self.items.push(format!(
            "effect {e} {{ tail op run(f: fn() -> Unit) -> Unit; fallible op trial(f: fn() -> Unit) -> Unit; once op park(f: fn() -> Unit within edges {{S}}) -> Unit; tail op ping() -> Unit; }}"
        ));
        let (attr, field, ping) = match self.chance(0.75) {
            true => (
                " shared",
                "n: Atomic[Int]",
                "let v = fetch_add<Int>(&self.n, 1, Relaxed); ()",
            ),
            false => ("", "mut n: Int", "self.n = self.n +% 1"),
        };
        let init = if attr.is_empty() {
            "0"
        } else {
            "atomic<Int>(0)"
        };
        self.items.push(format!(
            "handler {h}({field}) for {e}{attr} {{ tail run(f: fn() -> Unit) {{ {ping}; f(); {ping} }} fallible trial(f: fn() -> Unit) {{ f(); {ping} }} once park(f: fn() -> Unit within edges {{S}}) cont k {{ f(); resume k(()) }} tail ping() {{ {ping} }} }}"
        ));
        let op = match self.rng.below(5) {
            0 | 1 => "run",
            2 | 3 => "trial",
            _ => "park",
        };
        let hv = self.fresh("hs");
        let code = match self.rng.below(4) {
            0 => format!("{hv}.{op}(|| -> Unit {{ {hv}.ping() }})"),
            1 => {
                self.items.push(format!(
                    "fn {f}[c: {e}{attr}, d: {e}{attr}]() -> Unit {{ c.{op}(|| -> Unit {{ d.ping() }}) }}"
                ));
                format!("{f}[{hv}, {hv}]()")
            }
            2 => {
                self.items.push(format!(
                    "fn {f}[c: {e}{attr}](g: fn() -> Unit) -> Unit {{ c.{op}(|| -> Unit {{ g() }}) }}"
                ));
                format!("{f}[{hv}](|| -> Unit {{ {hv}.ping() }})")
            }
            _ => {
                self.items.push(format!(
                    "fn {f}[c: {e}{attr}](g: fn[d: {e}{attr}]() -> Unit) -> Unit {{ g[c]() }}"
                ));
                format!(
                    "{f}[{hv}](fn[d: {e}{attr}] || -> Unit {{ d.{op}(|| -> Unit {{ {hv}.ping() }}) }})"
                )
            }
        };
        out.push(format!("with {hv} = {h}({init}) {{ {code} }};"));
    }

    /// Code holding a loan of `a` (a borrow `peek` lent, or `run`'s receiver) where the backing
    /// of an arena over an `Alloc` handler that performs on `b` runs: a closure handed the arena
    /// by a function or op that makes it, a function handing its callee one it makes over its
    /// parameter, or an op of its parameter `s` whose clause holds the loan (decisions 16513,
    /// 16514). `b` is `a`, or, the neighbour, another instance.
    fn owner_over_loan(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, hd, tr) = (self.fresh("Eo"), self.fresh("Ho"), self.fresh("To"));
        let (v, uses, mk) = (self.fresh("Vo"), self.fresh("useo"), self.fresh("mko"));
        self.items.push(format!(
            "effect {e} {{ tail op run(f: fn() -> Int) -> Int; tail op ping() -> Int; tail op peek() -> &Int; }}"
        ));
        self.items.push(format!(
            "handler {hd}(k: Int, mut n: Int) for {e} {{ tail run(f: fn() -> Int) {{ self.n = 1; let v = f(); self.n = self.n +% 1; v }} tail ping() {{ self.n = self.n +% 10; self.n }} tail peek() {{ &self.k }} }}"
        ));
        self.items.push(format!(
            "handler {tr}[up: Alloc, k: {e}] for Alloc region up {{ tail alloc(l: Layout) {{ let r = k.ping(); up.alloc(l) }} tail free(m: Mem[_]) {{ let r = k.ping(); up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items
            .push(format!("struct {v}: forget copy {{ x: Int }}"));
        let put = format!("let p = alloc_ref(r, {v} {{ x: 1 }}); p.x");
        let body = match self.chance(0.5) {
            true => format!("c.run(|| -> Int {{ {put} }})"),
            false => format!("let q = c.peek(); let n = {{ {put} }}; n +% *q"),
        };
        self.items
            .push(format!("fn {uses}[c: {e}](r: &Arena) -> Int {{ {body} }}"));
        self.items.push(format!(
            "fn {mk}[t: Alloc](j: fn(&Arena) -> Int) -> Int {{ let r = arena[t](); let n = j(&r); destroy r; n }}"
        ));
        let (a, b, t) = (self.fresh("ao"), self.fresh("bo"), self.fresh("to"));
        let (x, s) = (self.fresh("xo"), self.fresh("so"));
        let code = match self.rng.below(4) {
            0 => format!("{mk}[{t}](|r: &Arena| -> Int {{ {uses}[{a}](r) }})"),
            1 => {
                let (o, h) = (self.fresh("Oo"), self.fresh("Qo"));
                self.items.push(format!(
                    "effect {o} {{ tail op o(j: fn(&Arena) -> Int) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {h}[t: Alloc] for {o} {{ tail o(j: fn(&Arena) -> Int) {{ {mk}[t](j) }} }}"
                ));
                format!("with {s} = {h}[{t}] {{ {s}.o(|r: &Arena| -> Int {{ {uses}[{a}](r) }}) }}")
            }
            2 => {
                let f = self.fresh("ovo");
                self.items.push(format!(
                    "fn {f}[c: {e}, t: Alloc]() -> Int {{ let r = arena[t](); let n = {uses}[c](&r); destroy r; n }}"
                ));
                format!("{f}[{a}, {t}]()")
            }
            _ => {
                let (o, h, f) = (self.fresh("Oo"), self.fresh("Qo"), self.fresh("ovo"));
                self.items
                    .push(format!("effect {o} {{ tail op o(r: Arena) -> Int; }}"));
                self.items.push(format!(
                    "fn {f}b(r: Arena, j: fn(&Arena) -> Int) -> Int {{ let n = j(&r); destroy r; n }}"
                ));
                self.items.push(format!(
                    "handler {h}[k: {e}] for {o} {{ tail o(r: Arena) {{ {f}b(r, |r: &Arena| -> Int {{ {uses}[k](r) }}) }} }}"
                ));
                self.items.push(format!(
                    "fn {f}[s: {o}, t: Alloc]() -> Int {{ s.o(arena[t]()) }}"
                ));
                format!("with {s} = {h}[{a}] {{ {f}[{s}, {t}]() }}")
            }
        };
        let over = if self.chance(0.5) { &a } else { &b };
        out.push(format!(
            "with {a} = {hd}(0, 0) {{ with {b} = {hd}(0, 0) {{ with {t} = {tr}[{al}, {over}] {{ let {x} = {code}; }} }} }};"
        ));
    }

    /// Drop glue over two capability parameters `h` and `g` (of one effect, or `g` of a second
    /// effect whose handler may forward to `h`) that hands `h.run` a closure performing on `g`
    /// (a same-thread child that does is retired, decision 13271), holds a borrow of `h`'s
    /// state (`peek`, of a field no clause writes: R-HandOut clause 8) across `g.ping()`, or,
    /// the neighbour, enters `g` after `h.run(|| ())`; destroyed by `destroy[h, g]`, by a
    /// `destroy` with the scope supplying, as a field, by a generic function given the
    /// capabilities for its `drops` bound, or by a function over its own parameters, with one
    /// instance, two, or `g` a forwarder over `h` (decision 9930: the destruction judges the
    /// glue's `g ↦ h` and its loans against what R-DropRow clause 15 gives it).
    fn glue_alias_reentry(&mut self, out: &mut Vec<String>) {
        let (e, hd, ge) = (self.fresh("Ec"), self.fresh("Hc"), self.fresh("Gc"));
        let (gh, fw, d) = (self.fresh("Kc"), self.fresh("Fc"), self.fresh("Dc"));
        self.items.push(format!(
            "effect {e} {{ tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; tail op peek() -> &Int; }}"
        ));
        self.items.push(format!(
            "handler {hd}(k: Int, mut n: Int) for {e} {{ tail run(f: fn() -> Unit) {{ self.n = 1; f(); self.n = self.n +% 1 }} tail ping() {{ self.n = self.n +% 10 }} tail peek() {{ &self.k }} }}"
        ));
        // `g`'s effect: `{e}` itself, or `{ge}`, whose `{fw}` forwards to an `{e}`.
        let split = self.chance(0.4);
        let gty = match split {
            true => {
                self.items
                    .push(format!("effect {ge} {{ tail op ping() -> Unit; }}"));
                self.items.push(format!(
                    "handler {gh}(mut n: Int) for {ge} {{ tail ping() {{ self.n = self.n +% 1 }} }}"
                ));
                self.items.push(format!(
                    "handler {fw}[h: {e}] for {ge} {{ tail ping() {{ h.ping() }} }}"
                ));
                ge.clone()
            }
            false => {
                self.items.push(format!(
                    "handler {fw}[h: {e}] for {e} {{ tail run(f: fn() -> Unit) {{ h.ping(); f() }} tail ping() {{ h.ping() }} tail peek() {{ h.peek() }} }}"
                ));
                e.clone()
            }
        };
        let body = match self.rng.below(4) {
            0 | 1 => "h.run(|| -> Unit { g.ping() })",
            2 => "let q = h.peek(); g.ping(); let v = *q; ()",
            _ => "h.run(|| -> Unit { () }); g.ping()",
        };
        let (caps, names) = (format!("h: {e}, g: {gty}"), "h, g");
        self.items.push(format!(
            "struct {d}: destruct {{ x: Int }} drop[{caps}] {{ {body} }}"
        ));
        let (hv, gv) = (self.fresh("hc"), self.fresh("gc"));
        let args = format!("{hv}, {gv}");
        let site = match self.rng.below(5) {
            0 => format!("let dv = {d} {{ x: 1 }}; destroy[{args}] dv;"),
            1 => format!("let dv = {d} {{ x: 1 }}; destroy dv;"),
            2 => {
                let s = self.fresh("Sc");
                self.items
                    .push(format!("struct {s}: destruct {{ d: {d} }}"));
                format!("let sv = {s} {{ d: {d} {{ x: 1 }} }}; destroy[{args}] sv;")
            }
            3 => {
                let k = self.fresh("killc");
                self.items.push(format!(
                    "fn {k}<T: drops {{{names}}}>[{caps}](x: T) -> Unit {{ destroy x }}"
                ));
                format!("{k}<{d}>[{args}]({d} {{ x: 1 }});")
            }
            _ => {
                let k = self.fresh("destc");
                self.items.push(format!(
                    "fn {k}[{caps}]() -> Unit {{ let dv = {d} {{ x: 1 }}; destroy[{names}] dv }}"
                ));
                format!("{k}[{args}]();")
            }
        };
        let g_ctor = match split {
            true => format!("{gh}(0)"),
            false => format!("{hd}(0, 0)"),
        };
        out.push(match (split, self.rng.below(3)) {
            (false, 0) => {
                let site = site.replace(gv.as_str(), hv.as_str());
                format!("with {hv} = {hd}(0, 0) {{ {site} }};")
            }
            (_, 1) => format!("with {hv} = {hd}(0, 0) {{ with {gv} = {fw}[{hv}] {{ {site} }} }};"),
            _ => format!("with {hv} = {hd}(0, 0) {{ with {gv} = {g_ctor} {{ {site} }} }};"),
        });
    }

    /// A closure calling a closure, two or three deep, the innermost using a frame capability
    /// (an exclusive or `shared` `Alloc`) it captures: handing a task to a `TExec` whose `Slots`
    /// table the capability backs, a counted recursion whose frames are chunks of it, or an
    /// allocation through it held across a wait (decisions 6863, 13276): a call by name runs the
    /// captured literal's body in the caller's numbering, so the frame capability is renamed at
    /// each closure boundary, as is a closure handed to a callee or moved into a `cross`
    /// executor's held task. Up to eight `let`s before the capability put its node past a
    /// closure's locals, where the pre-6863 checker read it in the enclosing code's numbering
    /// and panicked. A chunk goes back through the allocator's `free` where its frame ends,
    /// under `WorkStealing` on another thread (R-Migrate clause 2; an exclusive table backing is
    /// R-FrameAlloc); the `shared` and `LocalExecutor` variants are the neighbours.
    fn child_frame_closure_chain(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let (h, t) = (self.fresh("Fk"), self.fresh("fk"));
        let (decl, args, count) = match self.chance(0.5) {
            true => ("(mut n: Int) for Alloc", "(0)", "self.n = self.n +% 1; "),
            false => (" for Alloc shared", "", ""),
        };
        self.items.push(format!(
            "handler {h}[up: Alloc]{decl} region up {{ tail alloc(l: Layout) {{ {count}up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        let io = self.fresh("io");
        let wait = self.inline_wait(&io, 0.7);
        let n = self.fresh("fn");
        for _ in 0..self.rng.below(9) {
            let z = self.fresh("zk");
            out.push(format!("let {z} = 0;"));
        }
        // How code reaches closure `f`: a call by name, or a callee or `cross` task running it.
        let reach = |me: &mut Self, f: &str, moved: bool| match me.rng.below(4) {
            0 => {
                let g = me.fresh("fkrun");
                me.items
                    .push(format!("fn {g}(cb: fn() -> Unit) -> Unit {{ cb() }}"));
                format!("{g}({f})")
            }
            1 if moved => {
                let (e, r, x) = (me.fresh("Ek"), me.fresh("Rk"), me.fresh("xk"));
                me.items.push(format!(
                    "effect {e} {{ tail op spawn(f: held fn() -> Unit) -> Unit; }}"
                ));
                me.items.push(format!(
                    "handler {r}(s: Slots[Unit, once]) for {e} shared strict cross {{ tail spawn(f: fn() -> Unit) {{ slot_push_ready(self.s, task(f)) }} finally {{ loop {{ if slot_next(self.s) {{ let k = slot_take(self.s); resume k(()); slot_done(self.s) }} else {{ break }} }}; slot_drop(self.s) }} }}"
                ));
                format!(
                    "with {x} = {r}(slots[{al}]()) {{ {x}.spawn(move({f}) || -> Unit {{ {f}() }}) }}"
                )
            }
            _ => format!("{f}()"),
        };
        // The innermost closure's use of the captured frame capability `t` (cfp-port's
        // actions, decision 13276): a task handed to a `TExec` over a table `t` backs, a
        // recursion whose frames are chunks of `t` suspending under the executor, or an
        // allocation through `t` held across the wait.
        let action = self.rng.below(3);
        let inner = match action {
            0 => format!("{n}.spawn(|| -> Unit {{ {wait}; }})"),
            1 => {
                let rec = self.fresh("fkrec");
                let exec = self.inline_exec(0.7);
                self.items.push(format!(
                    "fn {rec}[io: Io, a: Alloc](k: Int) -> Unit {{ if k > 0 {{ {rec}[io, a](k -% 1); io.readable() }} else {{ io.readable() }} }}"
                ));
                format!("with {io} = {exec} {{ {rec}[{io}, {t}](2) }}")
            }
            _ => format!(
                "let m = {t}.alloc(unsafe {{ layout_new(64usize, 8usize) }}); {wait}; {t}.free(m)"
            ),
        };
        let mut f = self.fresh("fk");
        let mut chain = format!("let {f} = || -> Unit {{ {inner} }};");
        for _ in 0..1 + self.rng.below(2) {
            let g = self.fresh("fk");
            let run = reach(self, &f, false);
            chain += &format!(" let {g} = || -> Unit {{ {run} }};");
            f = g;
        }
        let run = reach(self, &f, true);
        let body = format!("{chain} {run}; ()");
        let body = match action {
            0 => format!("with {n} = TExec[{th}](slots[{t}]()) {{ {body} }}"),
            _ => body,
        };
        out.push(format!("with {t} = {h}[{al}]{args} {{ {body} }};"));
    }

    /// An owner an op result hands out, made by the clause over its capability parameter `c`
    /// (an exclusive or `shared` user `Alloc` over the context's), held by a function across
    /// a suspension and released implicitly at its end or explicitly after the suspension:
    /// under `WorkStealing` the release runs the backing on another thread (R-Bound at the
    /// call, decision 2901; migration). The neighbours release it before the suspension or
    /// wait under `LocalExecutor`.
    fn owner_cap_instance(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (tr, e, g, u) = (
            self.fresh("Tro"),
            self.fresh("Gvo"),
            self.fresh("Go"),
            self.fresh("uo"),
        );
        let mode = if self.chance(0.3) { " shared" } else { "" };
        self.items.push(format!(
            "handler {tr}[up: Alloc] for Alloc region up{mode} {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        self.items
            .push(format!("effect {e} {{ tail op give() -> Arena; }}"));
        self.items.push(format!(
            "handler {g}[c: Alloc] for {e} {{ tail give() {{ let a = arena[c](); with a {{ let x = rc[a.alloc](5); destroy x; }}; a }} }}"
        ));
        let (wait, mv) = self.item_wait(0.7);
        let (cap, arg) = match &mv {
            Some(mv) => (", io: Io".to_string(), format!(", {mv}")),
            None => Default::default(),
        };
        let body = match self.rng.below(4) {
            0 | 1 => format!("let b = g.give(); {wait}; 0"),
            2 => format!("let b = g.give(); destroy b; {wait}; 0"),
            _ => format!("let b = g.give(); {wait}; destroy b; 0"),
        };
        self.items
            .push(format!("fn {u}[g: {e}{cap}]() -> Int {{ {body} }}"));
        let (t, gv) = (self.fresh("to"), self.fresh("go"));
        self.bind_int(
            out,
            "x",
            format!("with {t} = {tr}[{al}] {{ with {gv} = {g}[{t}] {{ {u}[{gv}{arg}]() }} }}"),
        );
    }

    /// A `shared` handler holding a `Pool` or `Arena` owner by value, whose clause allocates
    /// through it (`gen_new(self.o, …)`, `alloc_ref(self.o, …)`), which writes the owner's
    /// allocator state: performed from two tasks of a `TExec` (R-Spawn, decision 2906;
    /// data-race) or from two `par` workers of a `shared cross` handler's clause (R-Par).
    /// The neighbour performs from one task (the same-thread `Nursery` one is retired with
    /// same-thread children, decision 13271).
    fn shared_owner_field(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (v, e, h) = (self.fresh("Vso"), self.fresh("Mso"), self.fresh("Hso"));
        let (own, make, alloc) = if self.chance(0.5) {
            ("Pool", "pool", "gen_new")
        } else {
            ("Arena", "arena", "alloc_ref")
        };
        let use_o = format!("let g = {alloc}(self.o, {v} {{ x: 5 }});");
        let fin = "finally { let o = self.o; destroy o }";
        self.items
            .push(format!("struct {v}: forget copy {{ x: Int }}"));
        self.items
            .push(format!("effect {e} {{ tail op mk() -> Int; }}"));
        let c = self.fresh("cso");
        let code = if self.chance(0.25)
            && let Some(th) = self.root_cap(CapK::Threads)
        {
            self.items.push(format!(
                "handler {h}[th: Threads](o: {own}) for {e} shared cross {{ tail mk() {{ par[th] i in 0..2 {{ {use_o} () }}; 0 }} {fin} }}"
            ));
            format!("with {c} = {h}[{th}]({make}[{al}]()) {{ {c}.mk() }}")
        } else if let Some(ex) = self.texec(&al) {
            self.items.push(format!(
                "handler {h}(o: {own}) for {e} shared {{ tail mk() {{ {use_o} 0 }} {fin} }}"
            ));
            let n = self.fresh("nso");
            let k = if self.chance(0.7) { 2 } else { 1 };
            let spawns = format!("{n}.spawn(|| -> Unit {{ let v = {c}.mk(); () }}); ").repeat(k);
            format!(
                "{{ with {c} = {h}({make}[{al}]()) {{ with {n} = {ex} {{ {spawns}() }} }}; 1 }}"
            )
        } else {
            return;
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// An owner over `Tr`, whose `alloc` and `free` clauses perform on `p`, released or used
    /// while `r` borrows `p`'s state (decisions 699, 702, 704, 708, 715): released at the end of
    /// a block that binds it (also one that consumes it on only some paths), as a statement's
    /// value, as the old value of an assignment to a `Mutex` local or an owner field, as the rest
    /// of a projected temporary, as a payload a `_` drops, with the handler state that holds it
    /// at its `with`'s end, or as a pending operand a `break` abandons; allocated through by a
    /// clause of a handler whose state holds it; or destroyed as a type parameter's value by a
    /// generic function (directly or through another) or a generic handler's `finally`. Each
    /// enters `Tr` and its Δ_inst (R-Loan). The neighbour reads `*r` before.
    fn owner_release_loan(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let ill = self.chance(self.sloppy);
        let (pe, ph, tr) = (self.fresh("Pe"), self.fresh("Ph"), self.fresh("Tr"));
        self.items
            .push(format!("effect {pe} {{ tail op peek() -> &Int; }}"));
        // The clauses `t`'s refill and release run may catch an abort of their own or leave a
        // `loop` by `return` (decision 707): nothing leaves the clause.
        let (peek_pre, alloc_pre) = if self.chance(0.3) {
            let (c, f) = (self.fresh("RC"), self.fresh("rpick"));
            self.items.push(format!(
                "handler {c} for Throw {{ raise throw(m: Str) {{ 0 }} }}"
            ));
            self.items
                .push(format!("fn {f}(n: Int) -> Int {{ loop {{ return n }} }}"));
            (
                format!("let z = with c = {c} {{ c.throw(\"x\") }}; "),
                format!("let k = {f}(1); "),
            )
        } else {
            (String::new(), String::new())
        };
        self.items.push(format!(
            "handler {ph}(n: Int) for {pe} {{ tail peek() {{ {peek_pre}&self.n }} }}"
        ));
        self.items.push(format!(
            "handler {tr}[up: Alloc, p: {pe}] for Alloc region up {{ tail alloc(l: Layout) {{ {alloc_pre}let r = p.peek(); up.alloc(l) }} tail free(m: Mem[_]) {{ let r = p.peek(); up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        let (p, t, a, r, y) = (
            self.fresh("rp"),
            self.fresh("rt"),
            self.fresh("ra"),
            self.fresh("rr"),
            self.fresh("ry"),
        );
        let fill =
            format!("let {a} = arena[{t}](); with {a} {{ let x = rc[{a}.alloc](5); destroy x; }};");
        let (pre, site) = match self.rng.below(12) {
            0 => (String::new(), format!("{{ let b = {a}; }};")),
            1 => (
                String::new(),
                format!("{{ let b = {a}; if coin() {{ destroy b }} else {{ () }}; }};"),
            ),
            2 => (String::new(), format!("{{ {a} }};")),
            3 => {
                let m = self.fresh("rm");
                (
                    format!("let {m} = mutex({a}); let {m}2 = mutex(arena[{al}]());"),
                    format!("{m} = {m}2;"),
                )
            }
            4 | 5 => {
                let (hs, mk, h) = (self.fresh("RHold"), self.fresh("rmk"), self.fresh("rh"));
                self.items
                    .push(format!("struct {hs}: forget {{ o: Arena, n: Int }}"));
                self.items.push(format!(
                    "fn {mk}(o: Arena) -> {hs} {{ {hs} {{ o: o, n: 1 }} }}"
                ));
                if self.chance(0.5) {
                    (
                        format!("let {h} = {mk}({a}); let {h}2 = arena[{al}]();"),
                        format!("{h}.o = {h}2;"),
                    )
                } else {
                    (String::new(), format!("let {h} = {mk}({a}).n;"))
                }
            }
            6 => {
                let o = self.fresh("ro");
                (
                    format!("let {o} = Some<Arena>({a});"),
                    format!("let {o}n = match {o} {{ Some(_) => 1, None => 0 }};"),
                )
            }
            7 => {
                let (e, k, kn) = (self.fresh("Re"), self.fresh("RK"), self.fresh("rk"));
                self.items
                    .push(format!("effect {e} {{ tail op e() -> Unit; }}"));
                self.items.push(format!(
                    "handler {k}(o: Arena) for {e} {{ tail e() {{ () }} }}"
                ));
                (
                    String::new(),
                    format!("with {kn} = {k}({a}) {{ {kn}.e() }};"),
                )
            }
            // A clause allocates through the pool its state holds while a loan of `p`'s state,
            // taken in the body, is live across the perform (decision 708).
            8 => {
                let (e, k, kn, q) = (
                    self.fresh("Re"),
                    self.fresh("RK"),
                    self.fresh("rk"),
                    self.fresh("rq"),
                );
                self.items
                    .push(format!("effect {e} {{ tail op e() -> Unit; }}"));
                self.items.push(format!(
                    "handler {k}(nodes: Pool) for {e} {{ tail e() {{ let g = gen_new(self.nodes, 5); () }} finally {{ let n = self.nodes; destroy n }} }}"
                ));
                let inner = if ill {
                    format!("let r2 = {p}.peek(); {kn}.e(); *r2")
                } else {
                    format!("let r2 = {p}.peek(); let z = *r2; {kn}.e(); z")
                };
                (
                    format!("let {q} = pool[{t}]();"),
                    format!("let {q}n = with {kn} = {k}({q}) {{ {inner} }};"),
                )
            }
            // A generic function destroys its `T`, instantiated with the pool, directly or
            // through another generic function (decision 715).
            9 => {
                let (f, q) = (self.fresh("rkill"), self.fresh("rq"));
                self.items
                    .push(format!("fn {f}<T: destruct>(x: T) -> Unit {{ destroy x }}"));
                let callee = if self.chance(0.5) {
                    let g = self.fresh("rpass");
                    self.items
                        .push(format!("fn {g}<T: destruct>(x: T) -> Unit {{ {f}<T>(x) }}"));
                    g
                } else {
                    f
                };
                (
                    format!("let {q} = pool[{t}](); let {q}g = gen_new({q}, 5);"),
                    format!("{callee}<Pool>({q});"),
                )
            }
            // A generic handler's `finally` destroys the `T` its state holds (decision 715).
            10 => {
                let (e, k, kn, q) = (
                    self.fresh("Re"),
                    self.fresh("RK"),
                    self.fresh("rk"),
                    self.fresh("rq"),
                );
                self.items
                    .push(format!("effect {e} {{ tail op e() -> Unit; }}"));
                self.items.push(format!(
                    "handler {k}<T: destruct portable>(x: T) for {e} {{ tail e() {{ () }} finally {{ let n = self.x; destroy n }} }}"
                ));
                (
                    format!("let {q} = pool[{t}](); let {q}g = gen_new({q}, 5);"),
                    format!("let {q}n = with {kn} = {k}<Pool>({q}) {{ {kn}.e(); 1 }};"),
                )
            }
            _ => {
                let f = self.fresh("rtake");
                self.items
                    .push(format!("fn {f}(o: Arena, n: Int) -> Int {{ forget o; n }}"));
                (
                    String::new(),
                    format!("let {f}n = loop {{ break {f}({a}, {{ break 3 }}) }};"),
                )
            }
        };
        let body = if ill {
            format!("{fill} {pre} let {r} = {p}.peek(); {site} *{r}")
        } else {
            format!("{fill} {pre} let {y} = {{ let {r} = {p}.peek(); *{r} }}; {site} {y}")
        };
        out.push(format!(
            "with {p} = {ph}(1) {{ with {t} = {tr}[{al}, {p}] {{ {body} }} }};"
        ));
    }

    /// A binder whose spelling the checker and the interpreter resolve differently (decisions
    /// 271, 274): a local spelled like a variant in a placed operand, a closure spelled `self` in
    /// drop glue, a clause borrowing `self` whole, a type parameter spelled like a function, a
    /// local spelled like a capability of its unit. The neighbour spells it apart; the type
    /// parameter's neighbour, with a `comptime for` binder beside it, is spelled like variants
    /// its body reads, the prelude's `SeqCst` among them, which stay the variants
    /// (A-tparam-named-like-variant, ill-formed before decision 3854).
    fn binder_names(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(self.sloppy);
        let v = self.simple_int().code;
        match self.rng.below(5) {
            0 => {
                let Some(al) = self.cap(CapK::Alloc) else {
                    return;
                };
                let (e, full, empty) = (self.fresh("Bn"), self.fresh("Full"), self.fresh("Empty"));
                self.items
                    .push(format!("enum {e}: forget copy {{ {full}(Int), {empty} }}"));
                let (bind, arg) = if ill {
                    (format!("let {empty} = {v};"), empty.clone())
                } else {
                    (format!("let w = {empty};"), "w".to_string())
                };
                out.push(format!(
                    "{{ let p = arena[{al}](); {bind} let r = alloc_ref(p, {arg}); match *r {{ {full}(x) => x, {empty} => 0 }} }};"
                ));
            }
            1 => {
                let s = self.fresh("Gs");
                let f = if ill { "self" } else { "f" };
                self.items.push(format!(
                    "struct {s}: destruct {{ n: Int }} drop {{ let {f} = || -> Int {{ self.n }}; self.n = 0; event(\"drop\") }}"
                ));
                out.push(format!("{{ let s = {s} {{ n: {v} }}; destroy s }};"));
            }
            2 => {
                let (eff, h) = (self.fresh("Rs"), self.fresh("Hs"));
                let body = if ill {
                    "let r = &self; self.n"
                } else {
                    "let r = &self.n; *r"
                };
                self.items.push(read_effect(&eff));
                self.items.push(format!(
                    "handler {h}(n: Int) for {eff} {{ tail read() {{ {body} }} }}"
                ));
                let x = self.fresh("x");
                out.push(format!("with {x} = {h}({v}) {{ {x}.read() }};"));
            }
            3 => {
                let (f, g) = (self.fresh("idt"), self.fresh("one"));
                self.items.push(format!("fn {g}() -> Int {{ 1 }}"));
                if ill {
                    self.items
                        .push(format!("fn {f}<{g}: copy>(x: {g}) -> {g} {{ x }}"));
                    out.push(format!("{f}<Int>({v}) +% {g}();"));
                } else {
                    let (e, a, b) = (self.fresh("Vn"), self.fresh("Va"), self.fresh("Vb"));
                    self.items
                        .push(format!("enum {e}: forget copy {{ {a}, {b} }}"));
                    self.items.push(format!(
                        "fn {f}<{a}: copy, SeqCst: copy>(x: {a}) -> Int {{\n    let c = atomic(0);\n    comptime for {b} in variants<{e}>() {{\n        let _ = fetch_add(&c, match ({b}) {{ {a} => 1, {b} => 2 }}, (SeqCst));\n    }};\n    atomic_load(&c, (SeqCst)) +% match ({a}) {{ {a} => 0, {b} => 4 }}\n}}"
                    ));
                    out.push(format!("{f}<Int, Bool>({v}) +% {g}();"));
                }
            }
            _ => {
                let (eff, h, c) = (self.fresh("Rc"), self.fresh("Hc"), self.fresh("c"));
                let inner = if ill { c.clone() } else { self.fresh("y") };
                self.items.push(read_effect(&eff));
                self.items.push(format!(
                    "handler {h}(n: Int) for {eff} {{ tail read() {{ self.n }} }}"
                ));
                out.push(format!(
                    "with {c} = {h}({v}) {{ let y = {{ let {inner} = 1; {inner} }}; {c}.read() +% y }};"
                ));
            }
        }
    }

    /// A binder that ends while something may outlive it (decisions 256–261): an owner bound by
    /// a `match` arm, a spawned child or a `held` task capturing what the body ends (handed
    /// over directly, in a literal a helper runs or in a literal called by name with the
    /// executor as its capability parameter, decision 2661), a borrow an `on_abort` guard
    /// stores, a `self` field glue moves while borrowed, a clause's owner parameter, a task in
    /// `finally` reading `self` through the own capability (decision 2660); a task writing
    /// through an `&mut` its move list moves in, read beside it (decision 2721); and a task a
    /// loop's first iteration hands over, written by a later one (decision 2723). The sloppy
    /// variant lets the survivor outlive the binder, or the read meet the write; the other is
    /// the neighbour the fix keeps accepting.
    fn binder_ends(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(self.sloppy);
        let v = self.simple_int().code;
        let res = self.fresh("be");
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        self.need("N");
        match self.rng.below(7) {
            0 => {
                let o = self.fresh("oa");
                out.push(format!("let {o} = Some<Arena>(arena[{al}]());"));
                if ill {
                    let r = self.fresh("ar");
                    out.push(format!(
                        "let {r} = match {o} {{ Some(a) => alloc_ref(a, N {{ x: {v} }}), None => loop {{ () }} }};"
                    ));
                    out.push(format!("let {res} = {r}.x;"));
                } else {
                    out.push(format!(
                        "let {res} = match {o} {{ Some(a) => {{ let r = alloc_ref(a, N {{ x: {v} }}); r.x }}, None => 0 }};"
                    ));
                }
            }
            1 => {
                let Some(ex) = self.texec(&al) else {
                    return;
                };
                let (n, s, r) = (self.fresh("n"), self.fresh("s"), self.fresh("r"));
                let end = if ill {
                    format!("destroy {s};")
                } else {
                    String::new()
                };
                out.push(format!(
                    "with {n} = {ex} {{ let {s} = arena[{al}](); let {r} = alloc_ref({s}, N {{ x: {v} }}); {n}.spawn(|| -> Unit {{ let w = {r}.x; event(\"child\") }}); {end} () }};"
                ));
                out.push(format!("let {res} = {v};"));
            }
            2 => {
                let (Some(rx), Some(th), Some(al)) = (
                    self.root_cap(CapK::Reactor),
                    self.root_cap(CapK::Threads),
                    self.root_cap(CapK::Alloc),
                ) else {
                    return;
                };
                self.need("Workers1");
                self.need("G");
                let (b, ex) = (self.fresh("hb"), self.fresh("ex"));
                let route = self.rng.below(4);
                if route == 1 {
                    // The task writes `x` through an `&mut` its move list moves in, a copy of
                    // its frame (R-Held clause 5, R-Spawn clause 19; decision 2721): the
                    // sloppy variant reads `x` beside it in the `with` body, after a `readable`
                    // that hands the body's rest to the table, so a worker may run it beside
                    // the task (decision 2722); the other reads it after the `with`.
                    let (x, r, y) = (self.fresh("mx"), self.fresh("mr"), self.fresh("my"));
                    let beside = if ill {
                        format!("let {y} = {x};")
                    } else {
                        String::new()
                    };
                    out.push(format!("let {x} = {v};"));
                    out.push(format!(
                        "with {ex} = Workers1[{rx}, {th}](slots[{al}]()) {{ let {r} = &mut {x}; {ex}.spawn(move({r}) || -> Unit {{ *{r} = 1; event(\"task\") }}); {ex}.readable(1); {beside} () }};"
                    ));
                    out.push(format!("let {res} = {x};"));
                    self.declare(res, Ty::Int, Deps::new());
                    return;
                }
                out.push(format!("let {b} = G {{ n: {v} }};"));
                if route == 3 {
                    // A first iteration hands over a task reading `b.n`, a later one writes it
                    // (the sloppy variant) or reads it, after a `readable` that lets a worker
                    // run it beside the task: the task runs beside every later iteration
                    // (R-Held clause 6, R-Spawn clause 14; decision 2723).
                    let (go, y) = (self.fresh("go"), self.fresh("ly"));
                    let later = if ill {
                        format!("{b}.n = 1;")
                    } else {
                        format!("let {y} = {b}.n;")
                    };
                    out.push(format!("let {go} = true;"));
                    out.push(format!(
                        "with {ex} = Workers1[{rx}, {th}](slots[{al}]()) {{ loop {{ if {go} {{ {ex}.spawn(|| -> Unit {{ let w = {b}.n; event(\"task\") }}); {go} = false }} else {{ {ex}.readable(1); {later} break }} }}; () }};"
                    ));
                    out.push(format!("destroy {b};"));
                    out.push(format!("let {res} = {v};"));
                    self.declare(res, Ty::Int, Deps::new());
                    return;
                }
                if route == 0 {
                    // The task owns `b` through a move list (R-Held clauses 4, 9); without its
                    // guard a cancellation before the task starts would leave it owned.
                    let guard = if ill {
                        String::new()
                    } else {
                        format!(" on_abort {{ destroy {b} }}")
                    };
                    out.push(format!(
                        "with {ex} = Workers1[{rx}, {th}](slots[{al}]()) {{ {ex}.spawn(move({b}{guard}) || -> Unit {{ let w = {b}.n; destroy {b}; event(\"task\") }}); () }};"
                    ));
                } else {
                    let (inside, after) = if ill {
                        (format!("destroy {b};"), String::new())
                    } else {
                        (String::new(), format!("destroy {b};"))
                    };
                    let lit = format!("|| -> Unit {{ let w = {b}.n; event(\"task\") }}");
                    // A guard keeps `b` consumed where a call taking the executor aborts.
                    let guard = if ill {
                        format!(" on_abort {{ destroy {b} }}")
                    } else {
                        String::new()
                    };
                    let hand = self.task_route(&ex, &lit, None, &guard);
                    out.push(format!(
                        "with {ex} = Workers1[{rx}, {th}](slots[{al}]()) {{ {hand} {inside} () }};"
                    ));
                    if !after.is_empty() {
                        out.push(after);
                    }
                }
                out.push(format!("let {res} = {v};"));
            }
            3 => {
                self.need("throw_if");
                let h = self.catch_item();
                let (y, z, q, c) = (
                    self.fresh("gy"),
                    self.fresh("gz"),
                    self.fresh("gq"),
                    self.fresh("c"),
                );
                let target = if ill { "x".to_string() } else { z.clone() };
                out.push(format!("let {y} = 1;"));
                out.push(format!("let {z} = {v};"));
                out.push(format!("let {q} = &{y};"));
                out.push(format!(
                    "with {c} = {h} {{ let x = 2; throw_if[{c}](5) on_abort {{ {q} = &{target} }} }};"
                ));
                out.push(format!("let {res} = *{q};"));
            }
            4 => {
                self.need("G");
                let dt = self.fresh("DG");
                let body = match (ill, self.rng.below(2)) {
                    (true, 0) => "let r = &self.a; let x = self.a; destroy x; let n = r.n; ()",
                    (true, _) => "let x = self.a; destroy x; let r = &self; let n = r.k; ()",
                    (false, 0) => "let r = &self.a; let n = r.n; let x = self.a; destroy x; ()",
                    (false, _) => "let x = self.a; destroy x; let r = &self.b; let n = r.n; ()",
                };
                self.items.push(format!(
                    "struct {dt}: destruct {{ a: G, b: G, k: Int }} drop {{ {body} }}"
                ));
                let d = self.fresh("dg");
                out.push(format!(
                    "let {d} = {dt} {{ a: G {{ n: {v} }}, b: G {{ n: 1 }}, k: 0 }};"
                ));
                out.push(format!("destroy {d};"));
                out.push(format!("let {res} = {v};"));
            }
            5 => self.finally_own_task(out, ill, (&res, &v)),
            _ => {
                let (e, h, b) = (self.fresh("Bm"), self.fresh("HBm"), self.fresh("b"));
                // An item: only a literal is in scope there.
                let k = self.lit().code;
                let (value, with_ty) = if ill {
                    (format!("alloc_ref(a, N {{ x: {k} }})"), true)
                } else {
                    (
                        format!("{{ let r = alloc_ref(a, N {{ x: {k} }}); r.x }}"),
                        false,
                    )
                };
                self.items.push(format!(
                    "effect {e} {{ raise op boom(a: Arena) -> !; }}\nhandler {h} for {e} {{ raise boom(a: Arena) {{ {value} }} }}"
                ));
                let call = format!("with {b} = {h} {{ {b}.boom(arena[{al}]()) }}");
                if with_ty {
                    let r = self.fresh("cr");
                    out.push(format!("let {r} = {call};"));
                    out.push(format!("let {res} = {r}.x;"));
                } else {
                    out.push(format!("let {res} = {call};"));
                }
            }
        }
        self.declare(res, Ty::Int, Deps::new());
    }

    /// A statement handing the task literal `lit` to executor `ex` by one of R-Held clause 5's
    /// routes: a `held` argument, a literal's body that a helper runs (decision 1848), or a
    /// literal called by name whose capability parameter is the executor, bound
    /// `inside(captures)` (decision 2661). Given `own`, the own capability of a `finally` and
    /// its effect, also a callee or a called literal whose executor parameter is bound inside
    /// the capability its task performs on (decisions 1820, 2660). A called literal may abort
    /// through the executor's `once` ops, so its call takes `guard`.
    fn task_route(
        &mut self,
        ex: &str,
        lit: &str,
        own: Option<(&str, &str)>,
        guard: &str,
    ) -> String {
        let routes = if own.is_some() { 5 } else { 3 };
        match (self.rng.below(routes), own) {
            (1, _) => {
                self.need("run_unit");
                format!("run_unit(|| -> Unit {{ {ex}.spawn({lit}) }});")
            }
            (2, _) => {
                let f = self.fresh("tf");
                format!(
                    "let {f} = fn[e: Exec inside(captures)] || -> Unit {{ e.spawn({lit}) }}; {f}[{ex}](){guard};"
                )
            }
            (3, Some((c, eff))) => {
                let go = self.fresh("tgo");
                self.items.push(format!(
                    "fn {go}[g: {eff}, e: Exec]() -> Unit {{ e.spawn(|| -> Unit {{ let v = g.get(); event(\"task\") }}) }}"
                ));
                format!("{go}[{c}, {ex}]();")
            }
            (4, Some((c, eff))) => {
                let f = self.fresh("tf");
                format!(
                    "let {f} = fn[e: Exec inside(g), g: {eff} portable] || -> Unit {{ e.spawn(|| -> Unit {{ let v = g.get(); event(\"task\") }}) }}; {f}[{ex}, {c}](){guard};"
                )
            }
            _ => format!("{ex}.spawn({lit});"),
        }
    }

    /// A `shared` handler's `finally[c]` hands a `Workers1` executor a task performing on `c`,
    /// whose clause reads `self.b`, by any route (`task_route`); the sloppy variant destroys
    /// `self.b` inside the executor's `with`, before its `finally` runs the task
    /// (R-finally-own-op-held-task-literal, R-finally-own-op-held-task-inside-cap; decision
    /// 2660), the other after it.
    fn finally_own_task(&mut self, out: &mut Vec<String>, ill: bool, (res, v): (&str, &str)) {
        let (Some(rx), Some(th), Some(al)) = (
            self.root_cap(CapK::Reactor),
            self.root_cap(CapK::Threads),
            self.root_cap(CapK::Alloc),
        ) else {
            out.push(format!("let {res} = {v};"));
            return;
        };
        self.need("Workers1");
        self.need("G");
        let (eff, h, c) = (self.fresh("FtGet"), self.fresh("HFt"), self.fresh("ft"));
        self.items
            .push(format!("effect {eff} {{ tail op get() -> Int; }}"));
        let lit = "|| -> Unit { let v = c.get(); event(\"task\") }";
        let (inside, after, guard) = if ill {
            (
                "let x = self.b; destroy x;",
                " ()",
                " on_abort { let x = self.b; destroy x }",
            )
        } else {
            ("", " let x = self.b; destroy x", "")
        };
        let hand = self.task_route("ex", lit, Some(("c", &eff)), guard);
        self.items.push(format!(
            "handler {h}[al: Alloc, rx: Reactor, th: Threads](b: G) for {eff} shared {{\n    tail get() {{ self.b.n }}\n    finally[c] {{\n        with ex = Workers1[rx, th](slots[al]()) {{ {hand} {inside} () }};{after}\n    }}\n}}"
        ));
        out.push(format!(
            "let {res} = with {c} = {h}[{al}, {rx}, {th}](G {{ n: {v} }}) {{ {c}.get() }};"
        ));
    }

    // ------------------------------------------------------------ edges at `resume`

    /// A scheduler parking `park()` continuations in its queue; `kick()` (tail) or `die()`
    /// (terminal) resumes one. `finally` resumes the parked body directly, through a `Poker`
    /// handler, from drop glue, an `on_abort` block or an extern callback, or from a terminal
    /// clause; the resumed body then aborts to an outer `Throw` or suspends on an outer
    /// `linear` handler (R-tail-clause-resume-aborts/-suspends, R-terminal-clause-resume-aborts).
    fn with_sched(&mut self, out: &mut Vec<String>, d: u32) {
        let linear = self.chance(0.65);
        let pk = if linear { "linear" } else { "once" };
        let pr = self.cap(CapK::Process);
        let fin_kind = self.rng.below(if pr.is_some() { 9 } else { 7 });
        let (tc, wrap) = self.abort_target();
        // 0: the resumed body aborts; 1: it suspends (across the extern frame of kinds 4-5);
        // 2: it returns.
        let end = self.rng.weighted(if matches!(fin_kind, 4 | 5) {
            &[3, 6, 1]
        } else {
            &[6, 3, 1]
        });
        let clause_throw = !linear && self.chance(0.25);
        let eff = self.fresh("Sk");
        let h = self.fresh("Sched");
        let die = if fin_kind == 7 {
            " terminal op die() -> !;"
        } else {
            ""
        };
        self.items.push(format!(
            "effect {eff} {{ {pk} op park() -> Unit; tail op kick() -> Unit;{die} }}"
        ));
        let poker = if matches!(fin_kind, 1..=5 | 8) {
            self.need("Kick");
            let p = self.fresh("Poker");
            self.items.push(format!(
                "handler {p}[s: {eff}] for Kick {{ tail kick() {{ s.kick() }} }}"
            ));
            p
        } else {
            String::new()
        };
        let fin = match fin_kind {
            0 => "s.kick(); drop_empty(self.q)".to_string(),
            1 => format!("with p = {poker}[s] {{ p.kick() }}; drop_empty(self.q)"),
            2 => {
                self.need("DK");
                format!(
                    "with p = {poker}[s] {{ let d = DK {{}}; destroy[p] d }}; drop_empty(self.q)"
                )
            }
            3 => {
                let c = self.catch_item();
                format!(
                    "with p = {poker}[s] {{ with c = {c} {{ c.throw(\"inner\") on_abort {{ p.kick() }} }} }}; drop_empty(self.q)"
                )
            }
            4 | 5 => {
                let ext = if fin_kind == 4 { "call_c" } else { "call_cu" };
                self.need(ext);
                format!(
                    "with p = {poker}[s] {{ let r = {ext}(0, |a: Int| -> Int {{ p.kick(); a }}); () }}; drop_empty(self.q)"
                )
            }
            6 => {
                let c = self.catch_item();
                format!(
                    "with c = {c} {{ c.throw(\"inner\") on_abort {{ s.kick() }} }}; drop_empty(self.q)"
                )
            }
            7 => "s.die()".to_string(),
            _ => {
                self.need("FailK");
                format!(
                    "with p = {poker}[s] {{ with f = FailK[p, pr] {{ f.die() }} }}; drop_empty(self.q)"
                )
            }
        };
        let mut caps_decl = Vec::new();
        let mut caps_arg = Vec::new();
        if clause_throw {
            caps_decl.push("t: Throw".to_string());
            caps_arg.push(tc.clone());
        }
        if fin_kind >= 7 {
            caps_decl.push("pr: Process".to_string());
            caps_arg.push(pr.clone().expect("process"));
        }
        let throw = if clause_throw {
            "; t.throw(\"clause\")"
        } else {
            ""
        };
        let die_clause = if fin_kind == 7 {
            "\n    terminal die() { let k = pop(self.q); resume k(()); pr.abort() }"
        } else {
            ""
        };
        self.items.push(format!(
            "handler {h}{}(mut q: Queue[Unit, {pk}]) for {eff} {{\n    {pk} park() cont k {{ push(self.q, k){throw} }}\n    tail kick() {{ let k = pop(self.q); resume k(()) }}{die_clause}\n    finally[s] {{ {fin} }}\n}}",
            bracket(&caps_decl)
        ));
        let target = self.open_target(&tc, wrap);
        let nap = if end == 1 {
            self.need("Napper");
            let nn = self.fresh("nn");
            let o = self.open_with(format!("with {nn} = Napper"));
            self.declare(nn.clone(), Ty::Cap(CapK::LPark), Deps::new());
            Some((o, nn))
        } else {
            None
        };
        let s = self.fresh("s");
        let o = self.open_with(format!("with {s} = {h}{}(queue())", bracket(&caps_arg)));
        let mut body = vec![format!("{s}.park();")];
        body.extend(self.hole_filler(d));
        match &nap {
            _ if end == 0 => body.push(self.abort_to(&tc)),
            Some((_, nn)) => {
                let g = self.guard();
                body.push(format!("{nn}.lpark(){g};"));
            }
            None => body.push(format!("event(\"{s}\");")),
        }
        let mut inner = Vec::new();
        self.close_with(o, body, None, &mut inner);
        let mut wrapped = Vec::new();
        self.close_opt(nap.map(|(o, _)| o), inner, &mut wrapped);
        self.close_opt(target, wrapped, out);
    }

    /// A clause holds a linear value across `resume` while the body re-enters the handler's
    /// own `raise` clause, which aborts further out (R-resume-reentered-clause-aborts).
    fn with_reenter(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Tok");
        let (tc, wrap) = self.abort_target();
        let eff = self.fresh("Re");
        let h = self.fresh("Reent");
        let kind = self.rng.pick(&["once", "linear"]);
        self.items.push(format!(
            "effect {eff} {{ {kind} op a() -> Unit; raise op b() -> !; }}"
        ));
        // Guarded, the clause's linear value survives the abort (the legitimate neighbour).
        let guard = if self.chance(0.3) { " on_abort l" } else { "" };
        self.need("FrameA");
        self.items.push(format!(
            "handler {h}[t: Throw, fa: Alloc] for {eff} {{\n    {kind} a() cont k {{ let l = Tok {{ n: 0 }}; resume k(()){guard}; finish(l); () }}\n    raise b() {{ t.throw(\"x\") }}\n}}"
        ));
        let target = self.open_target(&tc, wrap);
        let (hn, fa) = (self.fresh("h"), self.fresh("fa"));
        let of = self.open_with(format!(
            "with {fa} = FrameA(array_repeat(0u8, 65536), 0usize)"
        ));
        let o = self.open_with(format!("with {hn} = {h}[{tc}, {fa}]"));
        let mut body = vec![format!("{hn}.a();")];
        body.extend(self.hole_filler(d));
        let g = self.guard();
        let c = self.coin_or_true();
        body.push(format!("if {c} {{ {hn}.b() }} else {{ () }}{g};"));
        let mut inner = Vec::new();
        self.close_with(o, body, None, &mut inner);
        let mut framed = Vec::new();
        self.close_with(of, inner, None, &mut framed);
        self.close_opt(target, framed, out);
    }

    /// An `on_abort` block in a clause resumes the continuation, whose body aborts out of the
    /// cleanup (R-onabort-resume-body-aborts); `cancel k` there is the legitimate neighbour.
    fn with_onabort_resume(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Park");
        let (tc, wrap) = self.abort_target();
        let h = self.fresh("Oa");
        let cleanup = if self.chance(0.75) {
            "resume k(())"
        } else {
            "cancel k"
        };
        let thr = if self.chance(0.5) {
            "t.throw(\"clause\")".to_string()
        } else {
            "if coin() { t.throw(\"clause\") } else { () }".to_string()
        };
        self.items.push(format!(
            "handler {h}[t: Throw] for Park {{ once park() cont k {{ {thr} on_abort {{ {cleanup} }}; resume k(()) }} }}"
        ));
        let target = self.open_target(&tc, wrap);
        let p = self.fresh("p");
        let o = self.open_with(format!("with {p} = {h}[{tc}]"));
        let mut body = vec![format!("{p}.park();")];
        body.extend(self.hole_filler(d));
        body.push(self.abort_to(&tc));
        let mut inner = Vec::new();
        self.close_with(o, body, None, &mut inner);
        self.close_opt(target, inner, out);
    }

    /// A `terminal` clause calls its op's callback argument, which may abort or loop. The op is
    /// `terminal` or `raise` (which a `terminal` clause implements), performed here or by a
    /// helper that sees only its declared kind, given the closure or a callback parameter
    /// (R-terminal-clause-callback-aborts, R-raise-op-terminal-clause-callback-aborts,
    /// R-terminal-callback-arg-loops, R-terminal-callback-param-passed-on).
    fn with_die_callback(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(pr) = self.cap(CapK::Process) else {
            return self.with_sched(out, d);
        };
        let (tc, wrap) = self.abort_target();
        let eff = self.fresh("DieCb");
        let h = self.fresh("FailCb");
        let kind = self.rng.pick(&["terminal", "raise"]);
        self.items.push(format!(
            "effect {eff} {{ {kind} op die(f: fn() -> Unit) -> !; }}"
        ));
        self.items.push(format!(
            "handler {h}[pr: Process] for {eff} {{ terminal die(f: fn() -> Unit) {{ f(); pr.abort() }} }}"
        ));
        let target = self.open_target(&tc, wrap);
        // 0: performed here; 1: by a helper given the closure's captures; 2: by a helper given
        // the closure as a callback parameter.
        let site = self.rng.below(3);
        let fixed = |t: &str, c: &str, n: usize| match n {
            0 => "|| -> Unit { event(\"cb\") }".to_string(),
            1 => "|| -> Unit { loop {} }".to_string(),
            _ => format!("|| -> Unit {{ if {c} {{ {t}.throw(\"cb\") }} else {{ () }} }}"),
        };
        let c = self.coin_or_true();
        let n = self.rng.below(4);
        let cb = match n {
            3 if site == 0 => self.closure_lit(ClosK::Unit, d.min(1)).0.code,
            _ => fixed(&tc, c, n),
        };
        let gn = self.fresh("g");
        let dn = self.fresh("d");
        let call = match site {
            0 => format!("{dn}.die({gn})"),
            1 => {
                let f = self.fresh("diecb");
                let cb = fixed("t", c, n);
                self.items.push(format!(
                    "fn {f}[t: Throw, dd: {eff}]() -> Unit {{ dd.die({cb}) }}"
                ));
                format!("{f}[{tc}, {dn}]()")
            }
            _ => {
                let f = self.fresh("diecb");
                self.items.push(format!(
                    "fn {f}[dd: {eff}](g: fn() -> Unit) -> Unit {{ dd.die(g) }}"
                ));
                format!("{f}[{dn}]({gn})")
            }
        };
        let mut inner = Vec::new();
        if site != 1 {
            inner.push(format!("let {gn} = {cb};"));
        }
        let o = self.open_with(format!("with {dn} = {h}[{pr}]"));
        let mut body = self.hole_filler(d);
        let c = self.coin_or_true();
        body.push(format!("if {c} {{ {call} }} else {{ () }};"));
        self.close_with(o, body, None, &mut inner);
        self.close_opt(target, inner, out);
    }

    /// A handler whose clause or `finally` installs a handler: itself, one that installs it
    /// back, itself through a function, or one that does not. Every shape is accepted: a
    /// `with` reads its handler's published summary, so a cycle of installations is recursion
    /// through summaries (decision 334; A-with-installs-itself,
    /// A-with-finally-installs-itself, A-with-mutual-install-closure, A-with-installs-through-fn,
    /// A-with-clause-installs-other).
    fn install_cycle(&mut self, out: &mut Vec<String>) {
        let eff = self.fresh("Rd");
        let h = self.fresh("Inst");
        let g = self.fresh("Other");
        self.items.push(read_effect(&eff));
        let n = self.rng.below(4);
        let (clause, fin) = match self.rng.below(5) {
            0 => (format!("with i = {h}({n}) {{ i.read() }}"), String::new()),
            1 => (
                "self.n".to_string(),
                format!(" finally {{ with i = {h}(0) {{ i.read(); () }} }}"),
            ),
            k @ (2 | 3) => {
                let back = if k == 2 {
                    format!("with j = {h}(0) {{ j.read() }}")
                } else {
                    "2".to_string()
                };
                self.items.push(format!(
                    "handler {g} for {eff} {{ tail read() {{ {back} }} }}"
                ));
                let f = format!("let f = || -> Int {{ with o = {g} {{ o.read() }} }}; f()");
                (f, String::new())
            }
            _ => {
                let f = self.fresh("mk");
                self.items.push(format!(
                    "fn {f}(n: Int) -> Int {{ with i = {h}(n) {{ i.read() }} }}"
                ));
                let c = format!("if self.n == 0 {{ 0 }} else {{ {f}(self.n -% 1) +% 1 }}");
                (c, String::new())
            }
        };
        self.items.push(format!(
            "handler {h}(n: Int) for {eff} {{ tail read() {{ {clause} }}{fin} }}"
        ));
        let r = self.fresh("r");
        out.push(format!("with {r} = {h}({n}) {{ {r}.read() }};"));
    }

    // ------------------------------------------------------------ origins of resume/abort values

    /// A suspending clause resumes with a borrow of a clause local, a field or the handler's
    /// state (R-resume-value-clause-local, -field-borrow, -state-escape, -state-loan,
    /// -state-shared).
    fn resume_value(&mut self, out: &mut Vec<String>, d: u32) {
        let eff = self.fresh("Rv");
        let h = self.fresh("RvH");
        let hn = self.fresh("h");
        let v = self.simple_int().code;
        match self.rng.below(5) {
            0 => {
                self.items.push(format!(
                    "effect {eff} {{ once op get() -> &Int; once op park() -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}(mut q: Queue[Unit, once]) for {eff} {{\n    once get() cont k {{ let x = {v}; resume k(&x); 0 }}\n    once park() cont k {{ push(self.q, k); 0 }}\n    finally {{ {RESUME_PARKED} }}\n}}"
                ));
                let o = self.open_with(format!("with {hn} = {h}(queue())"));
                let mut body = self.hole_filler(d);
                let r = self.fresh("r");
                body.push(format!("let {r} = {hn}.get();"));
                body.push(format!("{hn}.park();"));
                self.close_with(o, body, Some(format!("*{r}")), out);
            }
            1 | 2 => {
                // The result outlives the `with` (and, for a field, the field's referent).
                let field = self.rng.below(2) == 0;
                let kind = self.rng.pick(&["once", "linear"]);
                self.items
                    .push(format!("effect {eff} {{ {kind} op get() -> &Int; }}"));
                let q = match self.pick_ty(Ty::Ref) {
                    Some(q) if self.chance(0.5) => self.use_var(q),
                    _ => {
                        let r = self.reference(d.saturating_sub(1));
                        let id = self.let_val(out, Ty::Ref, r, 0.0);
                        self.vars[id].name.clone()
                    }
                };
                let mut blk = Vec::new();
                let arg = if field {
                    self.items.push(format!(
                        "handler {h}(r: &Int) for {eff} {{ {kind} get() cont k {{ resume k(self.r) }} }}"
                    ));
                    // A block local (the hole) or an outer one (fine).
                    if self.chance(0.8) {
                        let x = self.fresh("x");
                        blk.push(format!("let {x} = {v};"));
                        format!("&{x}")
                    } else {
                        self.reference(d.saturating_sub(1)).code
                    }
                } else {
                    self.items.push(format!(
                        "handler {h}(n: Int) for {eff} {{ {kind} get() cont k {{ resume k(&self.n) }} }}"
                    ));
                    v.clone()
                };
                let o = self.open_with(format!("with {hn} = {h}({arg})"));
                let mut body = self.hole_filler(d);
                body.push(format!("{q} = {hn}.get();"));
                let mut inner = Vec::new();
                self.close_with(o, body, None, &mut inner);
                blk.extend(inner);
                blk.push("()".into());
                out.push(format!("{};", render_block(&blk, None)));
                self.bind_int(out, "x", format!("*{q}"));
            }
            3 => {
                self.items.push(format!(
                    "effect {eff} {{ once op get() -> &Int; tail op bump() -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}(mut n: Int) for {eff} {{ once get() cont k {{ resume k(&self.n) }} tail bump() {{ self.n = self.n +% 1 }} }}"
                ));
                let o = self.open_with(format!("with {hn} = {h}({v})"));
                let mut body = self.hole_filler(d);
                let p = self.fresh("p");
                body.push(format!("let {p} = {hn}.get();"));
                // Reading before the re-entry is the legitimate neighbour.
                let tail = if self.chance(0.8) {
                    body.push(format!("{hn}.bump();"));
                    format!("*{p}")
                } else {
                    let y = self.fresh("y");
                    body.push(format!("let {y} = *{p};"));
                    body.push(format!("{hn}.bump();"));
                    y
                };
                self.close_with(o, body, Some(tail), out);
            }
            _ => {
                self.items.push(format!(
                    "effect {eff} {{ once op get() -> &mut Int; tail op bump() -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}(mut n: Int) for {eff} shared {{ once get() cont k {{ resume k(&mut self.n) }} tail bump() {{ self.n = self.n +% 1 }} }}"
                ));
                let o = self.open_with(format!("with {hn} = {h}({v})"));
                let mut body = self.hole_filler(d);
                let p = self.fresh("p");
                body.push(format!("let {p} = {hn}.get();"));
                body.push(format!("{hn}.bump();"));
                body.push(format!("*{p} = 3;"));
                self.close_with(o, body, Some("0".into()), out);
            }
        }
    }

    /// `abort(v)` with a borrow of the handler's state or of a field's referent: the value
    /// outlives the `with` (R-abort-value-state-escape, R-abort-value-field-borrow).
    fn abort_value(&mut self, out: &mut Vec<String>, d: u32) {
        let eff = self.fresh("Av");
        let h = self.fresh("AvH");
        let hn = self.fresh("h");
        let v = self.simple_int().code;
        self.items
            .push(format!("effect {eff} {{ fallible op peek() -> &Int; }}"));
        let q = self.fresh("q");
        if self.chance(0.5) {
            self.items.push(format!(
                "handler {h}(n: Int) for {eff} {{ fallible peek() {{ abort(&self.n) }} }}"
            ));
            out.push(format!("let {q} = with {hn} = {h}({v}) {{ {hn}.peek() }};"));
        } else {
            self.items.push(format!(
                "handler {h}(r: &Int) for {eff} {{ fallible peek() {{ abort(self.r) }} }}"
            ));
            if self.chance(0.8) {
                let x = self.fresh("x");
                out.push(format!(
                    "let {q} = {{ let {x} = {v}; with {hn} = {h}(&{x}) {{ {hn}.peek() }} }};"
                ));
            } else {
                // A field borrowing an outer local: the value may outlive the `with`.
                let r = self.reference(d.saturating_sub(1));
                out.push(format!(
                    "let {q} = with {hn} = {h}({}) {{ {hn}.peek() }};",
                    r.code
                ));
            }
        }
        self.bind_int(out, "x", format!("*{q}"));
    }

    /// A handler whose `finally`, or whose clause in tail position, cancels its body and resumes
    /// the suspension of the body's cleanup, which ends with no value (R-Clause clause 13;
    /// R-cancelled-answer-guard, -finally, -callee, -callback, -tail). The neighbours answer
    /// `()`, or have cleanup that waits on nothing.
    fn cancelled_answer(&mut self, out: &mut Vec<String>) {
        let (e, h, hn) = (self.fresh("Ca"), self.fresh("CaH"), self.fresh("h"));
        let unit = self.chance(0.3);
        let quiet = self.chance(0.2);
        let (ty, v, end) = match unit {
            true => ("Unit", "()", "()"),
            false => ("Int", "5", "1"),
        };
        self.items.push(format!(
            "effect {e} {{ once op a() -> Unit; linear op b() -> Unit; }}"
        ));
        let last = match quiet {
            true => "()".to_string(),
            false => format!("let j = pop(self.q); let z: {ty} = resume j(())"),
        };
        // A clause's own `cancel` outside its tail takes a frame for the clause its cleanup runs
        // (R-FrameAlloc clause 8).
        let alloc = match self.chance(0.4) {
            true => self.cap(CapK::Alloc),
            false => None,
        };
        let (pre, a, fin) = match (&alloc, quiet) {
            (None, _) => (
                String::new(),
                format!("push(self.p, k); {v}"),
                format!("let k = pop(self.p); cancel k; {last}; "),
            ),
            (Some(_), true) => (
                "[al: Alloc]".into(),
                format!("cancel k; {v}"),
                String::new(),
            ),
            (Some(_), false) => (
                "[al: Alloc]".into(),
                "cancel k; let j = pop(self.q); resume j(())".into(),
                String::new(),
            ),
        };
        let given = alloc.map_or_else(String::new, |al| format!("[{al}]"));
        self.items.push(format!(
            "handler {h}{pre}(mut p: Queue[Unit, once], mut q: Queue[Unit, linear]) for {e} {{\n    once a() cont k {{ {a} }}\n    linear b() cont k {{ push(self.q, k); {v} }}\n    finally {{ {fin}drop_empty(self.p); drop_empty(self.q) }}\n}}"
        ));
        let guard = |c: &str| match quiet {
            true => "event(\"cut\")".to_string(),
            false => format!("{c}.b()"),
        };
        let body = match self.rng.below(4) {
            0 => format!("{hn}.a() on_abort {{ {} }}", guard(&hn)),
            1 => {
                let (f, g, gn) = (self.fresh("Cf"), self.fresh("CfG"), self.fresh("g"));
                self.items.push(format!("effect {f} {{ }}"));
                let (cap, given) = match quiet {
                    true => (String::new(), String::new()),
                    false => (format!("[e: {e}]"), format!("[{hn}]")),
                };
                self.items.push(format!(
                    "handler {g}{cap} for {f} {{ finally {{ {} }} }}",
                    guard("e")
                ));
                format!("with {gn} = {g}{given} {{ {hn}.a() }}")
            }
            2 => {
                let f = self.fresh("ca");
                self.items.push(format!(
                    "fn {f}[e: {e}]() -> Unit {{ e.a() on_abort {{ {} }} }}",
                    guard("e")
                ));
                format!("{f}[{hn}]()")
            }
            _ => {
                let f = self.fresh("ca");
                self.items.push(format!(
                    "fn {f}[e: {e}](f: fn[x: {e} any]() -> Unit) -> Unit {{ f[e]() }}"
                ));
                format!(
                    "{f}[{hn}](fn[x: {e} any] || -> Unit {{ x.a() on_abort {{ {} }} }})",
                    guard("x")
                )
            }
        };
        let with = format!("with {hn} = {h}{given}(queue(), queue()) {{ {body}; {end} }}");
        match unit {
            true => out.push(format!("{with};")),
            false => self.bind_int(out, "x", with),
        }
    }

    /// A slice of the elements a field holds elsewhere, kept in a loop, ends where one of them
    /// is written through a call that writes nothing itself (R-Loan clause 28;
    /// R-loan-field-elements-written). The neighbours write another field, or none.
    fn field_elements_written(&mut self, out: &mut Vec<String>) {
        let (b, s, mk) = (self.fresh("Fb"), self.fresh("Fs"), self.fresh("FbN"));
        let (view, at, at_mut) = (self.fresh("FbV"), self.fresh("FbE"), self.fresh("FbM"));
        let (x, g, c) = (self.fresh("x"), self.fresh("g"), self.fresh("c"));
        let (q, i, p) = (self.fresh("q"), self.fresh("i"), self.fresh("p"));
        self.items.push(format!(
            "struct {b}: forget {{ p: Ptr[home] Int }}\nstruct {s}: forget {{ l: {b}, u: Int }}\n\
             fn {mk}(v: &mut Slice Int) -> {b}[_] {{ unsafe {{ {b} {{ p: slice_ptr(v) }} }} }}\n\
             fn {view}(b: &{b}[_]) -> &{{b[0..2]}} Slice Int {{ unsafe {{ ptr_slice((*b).p, 2usize) }} }}\n\
             fn {at}(v: &Slice Int, i: usize) -> &{{v[i]}} Int requires i < v.len {{ unsafe {{ ptr_ref(ptr_offset(slice_ptr(v), i)) }} }}\n\
             fn {at_mut}(b: &mut {b}[_], i: usize) -> &mut {{b[i]}} Int requires i < 2 {{ unsafe {{ ptr_mut(ptr_offset((*b).p, i)) }} }}"
        ));
        out.push(format!("let {x} = [1, 2]; let {g} = [5, 6];"));
        out.push(format!(
            "let {c} = {s} {{ l: {mk}(array_view_mut(&mut {x})), u: 0 }};"
        ));
        out.push(format!(
            "let {q} = array_view(&{g}); for {i} in 0..2 {{ {q} = {view}(&{c}.l) }};"
        ));
        let write = match self.rng.below(5) {
            0 => String::new(),
            1 => format!("{c}.u = 9;"),
            _ => format!("let {p} = {at_mut}(&mut {c}.l, 0usize); *{p} = 9;"),
        };
        self.bind_int(
            out,
            "x",
            format!("if 0usize < {q}.len {{ {write} let e = {at}({q}, 0usize); *e }} else {{ 0 }}"),
        );
    }

    /// An element of the slice a call lent out of an array field stays borrowed while the field,
    /// or what holds it, is written (R-Loan clause 28; R-loan-element-of-result), as one that may
    /// lie in either of two (R-loan-element-of-either). The neighbours write a field the slice,
    /// taken of a field written out, does not lie in, or nothing.
    fn element_of_result(&mut self, out: &mut Vec<String>) {
        let (s, all, at) = (self.fresh("Er"), self.fresh("ErA"), self.fresh("ErE"));
        let (c, v, p) = (self.fresh("c"), self.fresh("v"), self.fresh("p"));
        self.items.push(format!(
            "struct {s}: forget {{ t: Array[2] Int, u: Int }}\nfn {all}(c: &{s}) -> &Slice Int {{ array_view(&(*c).t) }}\nfn {at}(v: &Slice Int, i: usize) -> &{{v[i]}} Int requires i < v.len {{ unsafe {{ ptr_ref(ptr_offset(slice_ptr(v), i)) }} }}"
        ));
        let own = self.chance(0.3);
        let view = match own {
            true => format!("array_view(&{c}.t)"),
            false if self.chance(0.4) => {
                let (pick, d) = (self.fresh("ErP"), self.fresh("d"));
                self.items.push(format!(
                    "fn {pick}(a: &{s}, b: &{s}) -> &Slice Int {{ if a.u < 1 {{ {all}(a) }} else {{ {all}(b) }} }}"
                ));
                out.push(format!("let {d} = {s} {{ t: [5, 6], u: 0 }};"));
                match self.rng.below(3) {
                    0 => format!("{pick}(&{c}, &{d})"),
                    1 => format!("{pick}(&{d}, &{c})"),
                    _ => format!(
                        "{{ let r = &{d}; if {d}.u < 1 {{ r = &{c} }} else {{ () }}; {all}(r) }}"
                    ),
                }
            }
            false => format!("{all}(&{c})"),
        };
        let write = match (own, self.rng.below(3)) {
            (true, _) => format!("{c}.u = 9;"),
            (false, 0) => format!("{c}.t = [3, 4];"),
            (false, 1) => format!("{c} = {s} {{ t: [3, 4], u: 1 }};"),
            (false, _) => String::new(),
        };
        out.push(format!("let {c} = {s} {{ t: [1, 2], u: 0 }};"));
        out.push(format!("let {v} = {view};"));
        self.bind_int(
            out,
            "x",
            format!(
                "if 0usize < {v}.len {{ let {p} = {at}({v}, 0usize); {write} *{p} }} else {{ 0 }}"
            ),
        );
    }

    /// A closure handed on tests a local lent `&mut` where it is made, writes it through the
    /// borrow, then relies on the test (R-OverflowFact clause 10; R-closure-fact-lent-nested).
    /// The neighbours test a copy of their own, or write nothing.
    fn closure_fact_lent(&mut self, out: &mut Vec<String>) {
        let (f, need) = (self.fresh("Fl"), self.fresh("FlN"));
        let (i, r) = (self.fresh("i"), self.fresh("r"));
        self.items.push(format!(
            "fn {need}(n: Int) -> Int requires n < 4 {{ n }}\nfn {f}(f: fn() -> Int) -> Int {{ f() }}"
        ));
        let (first, read) = match self.chance(0.3) {
            true => (format!("let c = {i}; "), "c".to_string()),
            false => (String::new(), i.clone()),
        };
        let write = match self.chance(0.2) {
            true => String::new(),
            false => format!("*{r} = 9; "),
        };
        let mut lit = format!(
            "|| -> Int {{ {first}if {read} < 4 {{ {write}{need}({read}) }} else {{ 0 }} }}"
        );
        if self.chance(0.3) {
            lit = format!("|| -> Int {{ {f}({lit}) }}");
        }
        let run = match self.rng.below(3) {
            0 => format!("{f}({lit})"),
            1 => {
                let (e, h, hn) = (self.fresh("FlE"), self.fresh("FlH"), self.fresh("h"));
                self.items.push(format!(
                    "effect {e} {{ tail op run(f: fn() -> Int) -> Int; }}\nhandler {h} for {e} {{ tail run(f: fn() -> Int) {{ f() }} }}"
                ));
                format!("with {hn} = {h} {{ {hn}.run({lit}) }}")
            }
            _ => {
                let g = self.fresh("g");
                format!("{{ let {g} = {lit}; {f}({g}) }}")
            }
        };
        out.push(format!("let {i} = 0;"));
        out.push(format!("let {r} = &mut {i};"));
        self.bind_int(out, "x", run);
    }

    /// A value a clause hands or stores out of itself borrows a clause local that one arm of an
    /// `if` moved and the other did not, unowned after the join but live on the other path: an
    /// `abort` value, a `resume` value the parked body reads after the clause ended, a store
    /// into the handler's state (R-handout-abort-maybe-moved, R-handout-resume-maybe-moved,
    /// R-store-self-maybe-moved; decisions 3650, 3651). The neighbours hand out what the
    /// handler's field borrows.
    fn handed_maybe_moved(&mut self, out: &mut Vec<String>) {
        let p = self.fresh("Mm");
        let eat = self.fresh("mm_eat");
        let eff = self.fresh("Mme");
        let h = self.fresh("MmH");
        let hn = self.fresh("h");
        let z = self.fresh("z");
        let q = self.fresh("q");
        let v = self.simple_int().code;
        let c = self.rng.pick(&["coin()", "false", "true"]);
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        self.items
            .push(format!("fn {eat}(v: {p}) -> Int {{ v.x }}"));
        let locals = format!("let a = {p} {{ x: 7 }}; let b = {p} {{ x: 9 }};");
        let value = match self.chance(0.7) {
            true => format!("if c {{ {eat}(a); &b }} else {{ {eat}(b); &a }}"),
            false => format!("if c {{ {eat}(a); self.o }} else {{ {eat}(b); self.o }}"),
        };
        out.push(format!("let {z} = {p} {{ x: {v} }};"));
        // A non-tail `resume` takes its frame from a Δ_inst `Alloc` (R-FrameAlloc).
        let x = match (self.rng.below(3), self.cap(CapK::Alloc)) {
            (0, _) | (1, None) => {
                self.items.push(format!(
                    "effect {eff} {{ fallible op peek(c: Bool) -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}(o: &{p}) for {eff} {{ fallible peek(c: Bool) {{ {locals} abort({value}) }} }}"
                ));
                out.push(format!(
                    "let {q} = with {hn} = {h}(&{z}) {{ {hn}.peek({c}); &{z} }};"
                ));
                format!("{q}.x")
            }
            (1, Some(al)) => {
                self.items.push(format!(
                    "effect {eff} {{ once op get(c: Bool) -> &{p}; once op park() -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}[al: Alloc](o: &{p}, mut q: Queue[Unit, once]) for {eff} {{\n    once get(c: Bool) cont k {{ {locals} resume k({value}); 0 }}\n    once park() cont k {{ push(self.q, k); 0 }}\n    finally {{ {RESUME_PARKED} }}\n}}"
                ));
                out.push(format!(
                    "let {q} = with {hn} = {h}[{al}](&{z}, queue()) {{ let r = {hn}.get({c}); {hn}.park(); r.x }};"
                ));
                q
            }
            _ => {
                let s = self.fresh("MmS");
                self.items.push(format!("struct {s}: forget {{ r: &{p} }}"));
                self.items.push(format!(
                    "effect {eff} {{ tail op put(c: Bool) -> Unit; tail op get() -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {h}(mut s: {s}, o: &{p}) for {eff} {{\n    tail put(c: Bool) {{ {locals} let m = &mut self.s; m.r = {value}; }}\n    tail get() {{ self.s.r.x }}\n}}"
                ));
                out.push(format!(
                    "let {q} = with {hn} = {h}({s} {{ r: &{z} }}, &{z}) {{ {hn}.put({c}); {hn}.get() }};"
                ));
                q
            }
        };
        self.bind_int(out, "x", x);
    }

    /// A `linear` or `once` clause's value, the `with`'s, is a literal whose first field borrows
    /// the perform site's frame (a borrow parameter) and whose second ends that frame by `cancel
    /// k` or a non-tail `resume`, so the frame is gone with the value still holding it unread
    /// (R-handout-value-frame-literal-cancel, -resume, -linear; decision 3661). The neighbours
    /// borrow the handler's field, the frame read before it ends.
    fn value_frame_literal(&mut self, out: &mut Vec<String>) {
        let s = self.fresh("Vf");
        let eff = self.fresh("Vfe");
        let h = self.fresh("VfH");
        let hn = self.fresh("h");
        let y = self.fresh("y");
        let q = self.fresh("q");
        let v = self.simple_int().code;
        self.items
            .push(format!("struct {s}: forget {{ a: &Int, b: Int }}"));
        let first = match self.chance(0.7) {
            true => "x",
            false => "self.o",
        };
        // A non-tail `resume` takes its frame from a Δ_inst `Alloc` (R-FrameAlloc).
        let (kind, end, al) = match (self.rng.below(3), self.cap(CapK::Alloc)) {
            (0, _) | (_, None) => ("once", "let n = *x; cancel k; n", None),
            (1, Some(al)) => ("once", "let t = resume k(()); t.b", Some(al)),
            (_, Some(al)) => ("linear", "let t = resume k(()); t.b", Some(al)),
        };
        let (params, args) = match &al {
            Some(al) => ("[al: Alloc]".to_string(), format!("[{al}]")),
            None => (String::new(), String::new()),
        };
        self.items.push(format!(
            "effect {eff} {{ {kind} op peek(x: &Int) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}{params}(o: &Int) for {eff} {{ {kind} peek(x: &Int) cont k {{ {s} {{ a: {first}, b: {{ {end} }} }} }} }}"
        ));
        out.push(format!("let {y} = {v};"));
        out.push(format!(
            "let {q} = with {hn} = {h}{args}(&{y}) {{ let z = 5; {hn}.peek(&z); {s} {{ a: &{y}, b: 0 }} }};"
        ));
        self.bind_int(out, "x", format!("*{q}.a +% {q}.b"));
    }

    /// R-HandOut clause 8's third condition (decision 14955): a handler field, declared `mut` or
    /// not, whose type reaches an `&mut` (`&mut &Int`, or `&mut S` with `S` holding `&Int`), handed
    /// to a function whose result the clause returns or resumes with; a callee that sees only the
    /// capability stores a block local's borrow through it, and a later op reads it after the
    /// block (R-handout-state-lend-mut-field-call, -method, -resume). The neighbour lends the
    /// field inward, to the perform site's callback (A-handout-state-lend-mut-field-inward).
    fn handout_mut_field(&mut self, out: &mut Vec<String>) {
        let (e, h, g, reb) = (
            self.fresh("Hmf"),
            self.fresh("HmfH"),
            self.fresh("hmf"),
            self.fresh("reb"),
        );
        let (hn, z, r) = (self.fresh("h"), self.fresh("z"), self.fresh("r"));
        let mutf = if self.chance(0.2) { "mut " } else { "" };
        let v = self.simple_int().code;
        out.push(format!("let {z} = {v};"));
        let (fty, read) = if self.chance(0.4) {
            let s = self.fresh("Hms");
            self.items
                .push(format!("struct {s}: forget copy {{ p: &Int }}"));
            self.items
                .push(format!("fn {reb}(c: &mut {s}) -> &mut &Int {{ &mut c.p }}"));
            out.push(format!("let {r} = {s} {{ p: &{z} }};"));
            (format!("&mut {s}"), "*self.k.p")
        } else {
            self.items
                .push(format!("fn {reb}(p: &mut &Int) -> &mut &Int {{ p }}"));
            out.push(format!("let {r} = &{z};"));
            ("&mut &Int".to_string(), "**self.k")
        };
        let use_site = if self.chance(0.25) {
            self.items.push(format!(
                "effect {e} {{ tail op peek(f: fn(&mut &Int) -> Int) -> Int; tail op rd() -> Int; }}"
            ));
            self.items.push(format!(
                "handler {h}({mutf}k: {fty}) for {e} {{ tail peek(f: fn(&mut &Int) -> Int) {{ f({reb}(self.k)) }} tail rd() {{ {read} }} }}"
            ));
            "let a = e.peek(|p: &mut &Int| -> Int { **p +% 1 }); a +% e.rd()".to_string()
        } else {
            let (kind, clause) = match self.chance(0.3) {
                true => ("once", format!("cont c {{ resume c({reb}(self.k)) }}")),
                false => ("tail", format!("{{ {reb}(self.k) }}")),
            };
            self.items.push(format!(
                "effect {e} {{ {kind} op get() -> &mut &Int; tail op rd() -> Int; }}"
            ));
            self.items.push(format!(
                "handler {h}({mutf}k: {fty}) for {e} {{ {kind} get() {clause} tail rd() {{ {read} }} }}"
            ));
            "{ let x = 5; let q = e.get(); *q = &x; 0 }; let y = 9; e.rd()".to_string()
        };
        self.items
            .push(format!("fn {g}[e: {e}]() -> Int {{ {use_site} }}"));
        self.bind_int(
            out,
            "x",
            format!("with {hn} = {h}(&mut {r}) {{ {g}[{hn}]() }}"),
        );
    }

    /// Hole 14965 (decision 15320): a clause's result reborrows the `&mut` a non-`mut` `Box`
    /// field holds, so the perform site's store through it lands in what that field borrows.
    /// Stored by a function handed the capability (its own local: R-Store at the store), by a
    /// callee handed a borrow, or by another handler's clause from its field, a borrow of a
    /// block local (R-Escape where the block ends) or, the neighbour, of an outer one.
    fn handler_state_box(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(fr)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        let (e, h, g, reb) = (
            self.fresh("Hsb"),
            self.fresh("HsbH"),
            self.fresh("hsb"),
            self.fresh("reb"),
        );
        let (f, v, hn, vn) = (
            self.fresh("Hsf"),
            self.fresh("HsbV"),
            self.fresh("h"),
            self.fresh("v"),
        );
        let (z, r, x) = (self.fresh("z"), self.fresh("r"), self.fresh("x"));
        let (kind, clause) = match self.chance(0.3) {
            true => ("once", format!("cont c {{ resume c({reb}(*self.k)) }}")),
            false => ("tail", format!("{{ {reb}(*self.k) }}")),
        };
        self.items.push(format!(
            "effect {e} {{ {kind} op get() -> &mut &Int; tail op rd() -> Int; }}"
        ));
        self.items
            .push(format!("fn {reb}(p: &mut &Int) -> &mut &Int {{ p }}"));
        self.items.push(format!(
            "handler {h}[f: Free](k: Box[_] &mut &Int) for {e} {{ {kind} get() {clause} tail rd() {{ ***self.k }} finally {{ let b = self.k; destroy b }} }}"
        ));
        let n = self.simple_int().code;
        out.push(format!("let {z} = {n}; let {r} = &{z};"));
        let ctor = format!("{h}[{fr}](new[{al}] (&mut {r}))");
        let inner = self.chance(0.6);
        let (before, within) = match inner {
            true => (String::new(), format!("let {x} = 5; ")),
            false => (format!("let {x} = 5; "), String::new()),
        };
        let body = match self.rng.below(3) {
            0 => {
                let stored = if inner { "&y" } else { "p" };
                self.items.push(format!(
                    "fn {g}[e: {e}](p: &Int) -> Unit {{ let y = 7; let q = e.get(); *q = {stored}; () }}"
                ));
                format!("with {hn} = {ctor} {{ {g}[{hn}](&{z}); {hn}.rd() }}")
            }
            1 => {
                self.items.push(format!(
                    "fn {g}[e: {e}](p: &Int) -> Unit {{ let q = e.get(); *q = p; () }}"
                ));
                format!(
                    "{before}with {hn} = {ctor} {{ {{ {within}{g}[{hn}](&{x}) }}; let y = 9; {hn}.rd() }}"
                )
            }
            _ => {
                self.items
                    .push(format!("effect {f} {{ tail op go() -> Unit; }}"));
                self.items.push(format!(
                    "handler {v}[e: {e}](b: &Int) for {f} {{ tail go() {{ let q = e.get(); *q = self.b; () }} }}"
                ));
                format!(
                    "{before}with {hn} = {ctor} {{ {{ {within}with {vn} = {v}[{hn}](&{x}) {{ {vn}.go() }} }}; let y = 9; {hn}.rd() }}"
                )
            }
        };
        self.bind_int(out, "x", format!("{{ {body} }}"));
    }

    /// A `resume`'s value, the answer (the `with` body's value), stored into what a field
    /// borrows, directly or through a local copy of the field's borrow, or the storage it
    /// borrows written a borrow of the handler's state (R-resume-answer-store-self,
    /// R-resume-answer-store-referent, R-resume-answer-store-into; decision 3662). The body's
    /// value borrows a block local that ends before the field's referent, or an outer local;
    /// the neighbours read the answer or hold it in a clause local.
    fn resume_answer_store(&mut self, out: &mut Vec<String>) {
        // A non-tail `resume` takes its frame from a Δ_inst `Alloc` (R-FrameAlloc).
        let Some(al) = self.cap(CapK::Alloc) else {
            return self.handed_maybe_moved(out);
        };
        let s = self.fresh("Ra");
        let eff = self.fresh("Rae");
        let h = self.fresh("RaH");
        let hn = self.fresh("h");
        let (z, hd, q) = (self.fresh("z"), self.fresh("hd"), self.fresh("q"));
        let v = self.simple_int().code;
        self.items.push(format!("struct {s}: forget {{ p: &Int }}"));
        out.push(format!("let {z} = {v};"));
        out.push(format!("let {hd} = {s} {{ p: &{z} }};"));
        let x = if self.chance(0.7) {
            let kind = self.rng.pick(&["once", "linear"]);
            let w = self.fresh("w");
            let ans = if self.chance(0.7) {
                w.clone()
            } else {
                z.clone()
            };
            // A store or a struct literal fixes the answer type at `&Int`.
            let after = match self.rng.below(4) {
                0 => "self.r.p = v; v".to_string(),
                1 => "let m = &mut *self.r; m.p = v; v".to_string(),
                2 => format!("let l = {s} {{ p: v }}; let n = *l.p; l.p"),
                _ => format!("let n = *self.r.p; let l = {s} {{ p: v }}; l.p"),
            };
            self.items
                .push(format!("effect {eff} {{ {kind} op go() -> Unit; }}"));
            self.items.push(format!(
                "handler {h}[al: Alloc](mut r: &mut {s}) for {eff} {{ {kind} go() cont k {{ let v = resume k(()); {after} }} }}"
            ));
            let u = self.simple_int().code;
            out.push(format!(
                "let {q} = {{ let {w} = {u}; let o = with {hn} = {h}[{al}](&mut {hd}) {{ {hn}.go(); &{ans} }}; *o }};"
            ));
            format!("{q} +% *{hd}.p")
        } else {
            // The answer is `&mut hd2`, storage outside the `with` that outlives the state.
            let hd2 = self.fresh("hd");
            let after = self.rng.pick(&["v.p = &self.n;", "let n = *v.p;"]);
            self.items.push(format!(
                "effect {eff} {{ linear op go() -> Unit; once op fix() -> Unit; }}"
            ));
            self.items.push(format!(
                "handler {h}[al: Alloc](n: Int, mut r: &mut {s}) for {eff} {{\n    linear go() cont k {{ let v = resume k(()); {after} &mut *self.r }}\n    once fix() cont k {{ cancel k; &mut *self.r }}\n}}"
            ));
            out.push(format!("let {hd2} = {s} {{ p: &{z} }};"));
            out.push(format!(
                "let {q} = with {hn} = {h}[{al}]({v}, &mut {hd}) {{ {hn}.go(); &mut {hd2} }};"
            ));
            format!("*{hd2}.p")
        };
        self.bind_int(out, "x", x);
    }

    /// A clause's value borrowing the clause's own parameter, which ends with the clause: the
    /// op result of a `tail` or `fallible` clause, or the value of a `raise` or `once` clause,
    /// which becomes the `with`'s, borrowing a by-value parameter, a field of one, or a copy of
    /// such a borrow (R-clause-value-param, decision 3480). The neighbours borrow what outlives
    /// the clause: a borrow parameter's or a field's referent, the handler's state.
    fn clause_value_param(&mut self, out: &mut Vec<String>, d: u32) {
        let eff = self.fresh("Cv");
        let h = self.fresh("CvH");
        let s = self.fresh("CvS");
        let hn = self.fresh("h");
        let v = self.simple_int().code;
        let to_with = self.chance(0.4);
        let kind = match to_with {
            true => self.rng.pick(&["raise", "once"]),
            false => self.rng.pick(&["tail", "fallible"]),
        };
        let bad = [
            "&x",
            "{ let b = &x; b }",
            "&s.a",
            "if x > 0 { &x } else { y }",
        ];
        let good: &[&str] = match to_with {
            true => &["self.r"],
            false => &[
                "y",
                "s.r",
                "&self.n",
                "self.r",
                "if x > 0 { y } else { s.r }",
            ],
        };
        let value = match self.chance(0.6) {
            true => self.rng.pick(&bad),
            false => self.rng.pick(good),
        };
        let (ret, cont, value) = match kind {
            "once" => ("Unit", " cont k", format!("cancel k; {value}")),
            "raise" => ("Unit", "", value.to_string()),
            _ => ("&Int", "", value.to_string()),
        };
        let params = format!("x: Int, s: {s}, y: &Int");
        self.items
            .push(format!("struct {s}: forget {{ a: Int, r: &Int }}"));
        self.items.push(format!(
            "effect {eff} {{ {kind} op peek({params}) -> {ret}; }}"
        ));
        self.items.push(format!(
            "handler {h}(n: Int, r: &Int) for {eff} {{ {kind} peek({params}){cont} {{ {value} }} }}"
        ));
        let field = self.reference(d.saturating_sub(1)).code;
        let header = format!("with {hn} = {h}({v}, {field})");
        let args = |g: &mut Self| {
            let x = g.simple_int().code;
            let a = g.simple_int().code;
            let r = g.reference(d.saturating_sub(1)).code;
            let y = g.reference(d.saturating_sub(1)).code;
            format!("{hn}.peek({x}, {s} {{ a: {a}, r: {r} }}, {y})")
        };
        if to_with {
            // The `with`'s value is the clause's, or the body's borrow of an outer local.
            let q = self.fresh("q");
            let perform = args(self);
            let outer = self.reference(d.saturating_sub(1)).code;
            out.push(format!("let {q} = {header} {{ {perform}; {outer} }};"));
            self.bind_int(out, "x", format!("*{q}"));
        } else {
            let o = self.open_with(header);
            let mut body = self.hole_filler(d);
            let p = self.fresh("p");
            body.push(format!("let {p} = {};", args(self)));
            self.close_with(o, body, Some(format!("*{p}")), out);
        }
    }

    /// A user iterator over a pair: a trait effect whose unlent `tail op next(__self: &mut
    /// Self_) -> Option<T>` a canonical handler serves at `T = &Int` for a cursor holding `&Two`
    /// or `&mut Two`. The clause hands out a field of what the cursor's borrow points to, read
    /// out of `*__self` (writing through an `&mut` first, or not), a borrow of the receiver
    /// itself, a call result taking `__self`, or (a stateful handler) a borrow of its state;
    /// the perform site keeps one or two items past the cursor's scope and the `with`, across a
    /// second pull, a generic consumer destroying the cursor, a write to the source or the
    /// source's `destroy`, and reads them after. Only the item read through a shared borrow
    /// holds what the referent holds, the loan of the source (A-iter-unlent-shared-item,
    /// R-iter-unlent-shared-item-written, R-iter-unlent-mut-referent-item,
    /// R-iter-unlent-state-item, R-iter-unlent-referent-through-call,
    /// R-iter-lending-impl-unlent-decl; decision 6930).
    fn unlent_shared_item(&mut self, out: &mut Vec<String>) {
        let (e, two, cur, h, name) = (
            self.fresh("Itu"),
            self.fresh("Twu"),
            self.fresh("Cru"),
            self.fresh("ItuH"),
            self.fresh("unlent"),
        );
        let shared = self.chance(0.6);
        // 0 the end of the cursor and the `with`, 1 a second pull, 2 a generic consumer
        // destroying the cursor, 3 a write to the source, 4 the source's `destroy`.
        let site = [0, 0, 0, 1, 1, 1, 2, 2, 3, 4][self.rng.below(10)];
        let (bt, bp) = if shared {
            (format!("&{two}"), "&p")
        } else {
            (format!("&mut {two}"), "&mut p")
        };
        let kind = |dropped: bool, n: &str, fields: &str| {
            if dropped {
                format!("struct {n}: destruct {{ {fields} }} drop {{ event(\"{n}\") }}")
            } else {
                format!("struct {n}: forget {{ {fields} }}")
            }
        };
        self.items.push(kind(site == 4, &two, "a: Int, b: Int"));
        self.items
            .push(kind(site == 2, &cur, &format!("t: {bt}, i: Int")));
        self.items.push(format!(
            "effect {e}<Self_, T> {{ tail op next(__self: &mut Self_) -> Option<T>; }}"
        ));
        let pre = if !shared && self.chance(0.5) {
            "let t = __self.t; (*t).a = 9; "
        } else {
            ""
        };
        // 0 the referent's field, 1 the receiver itself, 2 a call taking `__self`, 3 the state.
        let clause = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3][self.rng.below(10)];
        let body = match clause {
            1 => format!("{pre}Some<&Int>(&__self.i)"),
            2 => {
                let pick = self.fresh("pick");
                self.items
                    .push(format!("fn {pick}(r: &mut {cur}) -> &Int {{ &(*r).i }}"));
                format!("{pre}Some<&Int>({pick}(__self))")
            }
            _ => {
                let load = if pre.is_empty() {
                    "let t = __self.t; "
                } else {
                    pre
                };
                if self.chance(0.5) {
                    format!("{load}Some<&Int>(&(*t).a)")
                } else {
                    format!(
                        "{load}let i = __self.i; __self.i = 1; if i == 0 {{ Some<&Int>(&(*t).a) }} else {{ Some<&Int>(&(*t).b) }}"
                    )
                }
            }
        };
        self.items.push(format!(
            "handler {h} for {e}<{cur}, &Int> {{\n    tail next(__self: &mut {cur}) {{ {body} }}\n}}"
        ));
        self.items.push(format!("canon {e}<{cur}, &Int> = {h};"));
        let inst = if clause == 3 {
            let hs = self.fresh("ItuS");
            self.items.push(format!(
                "handler {hs}(n: Int) for {e}<{cur}, &Int> {{ tail next(__self: &mut {cur}) {{ Some<&Int>(&self.n) }} }}"
            ));
            format!("{hs}(5)")
        } else {
            format!("canon {e}<{cur}, &Int>")
        };
        let lit = format!("{cur} {{ t: {bp}, i: 0 }}");
        let inner = match site {
            1 => format!(
                "let it = {lit}; let x = h.next(&mut it); let y = h.next(&mut it); match x {{ Some(r) => match y {{ Some(s) => if *r < *s {{ y }} else {{ x }}, None => x }}, None => y }}"
            ),
            2 => {
                let first = self.fresh("first");
                self.items.push(format!(
                    "fn {first}<I, T>[it: {e}<I, T> row {{diverge}}](i: I) -> Option<T> {{ let j = i; let r = it.next(&mut j); destroy j; r }}"
                ));
                format!("{first}<{cur}, &Int>[h]({lit})")
            }
            _ => format!("let it = {lit}; h.next(&mut it)"),
        };
        let post = match site {
            3 => "p.a = 9;\n    ",
            4 => "destroy p;\n    ",
            _ => "",
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let p = {two} {{ a: 3, b: 4 }};\n    let q = with h = {inst} {{ {inner} }};\n    {post}match q {{ Some(r) => *r, None => 0 }}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A clause running its `portable` callback parameter, which captures a body local of the
    /// perform site by reference, after that frame ended: a `raise` clause's call, a call after
    /// `cancel k` or a non-tail `resume k`, `abort(f)` (R-clause-portable-callback-raise,
    /// -cancel, -abort; decision 3668). The neighbours call it while the frame is alive: a
    /// `tail` or `fallible` clause, a `once` clause before its tail `resume`.
    fn clause_portable_callback(&mut self, out: &mut Vec<String>) {
        let eff = self.fresh("Pc");
        let h = self.fresh("PcH");
        let hn = self.fresh("h");
        let y = self.fresh("y");
        let q = self.fresh("q");
        let v = self.simple_int().code;
        let ft = "fn() -> Int portable";
        // The callback captures the body's `y`, or (rarely) nothing.
        let cb = match self.chance(0.85) {
            true => format!("|| -> Int {{ {y} +% 1 }}"),
            false => "|| -> Int { 6 }".to_string(),
        };
        // (kind, op result, clause after its parameters, the `with` body after the perform, the
        // Δ_inst `Alloc` a non-tail `resume` takes its frame from, R-FrameAlloc)
        let (kind, ret, clause, tail, al) = match (self.rng.below(7), self.cap(CapK::Alloc)) {
            (0, _) => ("raise", "Unit", "{ f() }", "; 0", None),
            (1, _) => ("once", "Unit", "cont k { cancel k; f() }", "; 0", None),
            (2, Some(al)) => (
                "linear",
                "Unit",
                "cont k { let v = resume k(()); f() +% v }",
                "; 0",
                Some(al),
            ),
            (2 | 3, _) => {
                self.items.push(format!(
                    "effect {eff} {{ fallible op go(f: {ft}) -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h} for {eff} {{ fallible go(f: {ft}) {{ abort(f) }} }}"
                ));
                let g = self.fresh("g");
                out.push(format!(
                    "let {g} = with {hn} = {h} {{ let {y} = {v}; {hn}.go({cb}); || -> Int {{ 0 }} }};"
                ));
                self.bind_int(out, "x", format!("{g}()"));
                return;
            }
            (4, _) => ("tail", "Int", "{ f() }", "", None),
            (5, _) => ("fallible", "Unit", "{ let v = f(); () }", "; 0", None),
            _ => (
                "once",
                "Int",
                "cont k { let v = f() on_abort { cancel k }; resume k(v) }",
                "",
                None,
            ),
        };
        let (params, caps) = match al {
            Some(al) => ("[al: Alloc]".to_string(), format!("[{al}]")),
            None => (String::new(), String::new()),
        };
        self.items.push(format!(
            "effect {eff} {{ {kind} op go(f: {ft}) -> {ret}; }}"
        ));
        self.items.push(format!(
            "handler {h}{params} for {eff} {{ {kind} go(f: {ft}) {clause} }}"
        ));
        out.push(format!(
            "let {q} = with {hn} = {h}{caps} {{ let {y} = {v}; {hn}.go({cb}){tail} }};"
        ));
        self.bind_int(out, "x", q);
    }

    /// A store of a borrow of a unit local into the storage an `&mut` parameter points to, then
    /// the parameter reassigned to another one on every path, so its origins no longer reach
    /// that storage: through the parameter or a reborrow of it, in a function or a `tail` clause
    /// (the other parameter `keep` or not), through a by-value struct holding the `&mut`, or an
    /// `&Mutex` payload by `with_lock` (R-store-through-reassigned-param, decision 3663); or the
    /// parameter reassigned to borrow a local on one path only, then `replace` storing through
    /// it, which on the other path lands in the caller's storage
    /// (R-store-through-maybe-reassigned-param, decision 3713). The neighbours store what
    /// outlives the unit, or reassign the parameter to a local first, on every path.
    fn stored_reassigned_param(&mut self, out: &mut Vec<String>) {
        let f = self.fresh("sr_f");
        let (z, r, r2) = (self.fresh("z"), self.fresh("r"), self.fresh("r"));
        let v = self.simple_int().code;
        let bad = self.chance(0.6);
        out.push(format!("let {z} = {v}; let {r} = &{z}; let {r2} = &{z};"));
        let lock = match self.chance(0.2) {
            true => self.root_cap(CapK::Lock),
            false => None,
        };
        let read = match (self.rng.below(5), lock) {
            (0, _) => {
                let (e, h, hn) = (self.fresh("Sre"), self.fresh("SrH"), self.fresh("h"));
                let keep = if self.chance(0.5) { "keep " } else { "" };
                let store = match bad {
                    true => "*p = &x;",
                    false => "*p = self.r;",
                };
                self.items.push(format!(
                    "effect {e} {{ tail op put(p: &mut &Int, p2: {keep}&mut &Int) -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}(r: &Int) for {e} {{\n    tail put(p: &mut &Int, p2: &mut &Int) {{ let x = 5; {store} p = p2; }}\n}}"
                ));
                out.push(format!(
                    "with {hn} = {h}(&{z}) {{ {hn}.put(&mut {r}, &mut {r2}) }};"
                ));
                format!("*{r}")
            }
            (1, Some(lk)) => {
                let (m, m2) = (self.fresh("m"), self.fresh("m"));
                let store = match bad {
                    true => "*s = &x",
                    false => "*s = y",
                };
                self.items.push(format!(
                    "fn {f}[l: Lock](m: &Mutex[&Int], m2: &Mutex[&Int], y: &Int) -> Int {{ let x = 5; l.with_lock(m, |s: &mut &Int| -> Int {{ {store}; 0 }}); m = m2; 0 }}"
                ));
                out.push(format!(
                    "let {m} = mutex({r}); let {m2} = mutex({r2}); {f}[{lk}](&{m}, &{m2}, &{z});"
                ));
                format!("{lk}.with_lock(&{m}, |s: &mut &Int| -> Int {{ **s }})")
            }
            (2, _) => {
                let s = self.fresh("SrS");
                let store = match bad {
                    true => "*s.m = &x;",
                    false => "*s.m = y;",
                };
                self.items
                    .push(format!("struct {s}: forget {{ m: &mut &Int }}"));
                self.items.push(format!(
                    "fn {f}(s: {s}, p2: &mut &Int, y: &Int) -> Int {{ let x = 5; {store} s = {s} {{ m: p2 }}; 0 }}"
                ));
                out.push(format!("{f}({s} {{ m: &mut {r} }}, &mut {r2}, &{z});"));
                format!("*{r}")
            }
            // An op result borrowing the caller's local through the handler's field, re-pointed
            // at a block local on one path, then stored through (decision 3893).
            (4, _) => {
                let (e, h, hn) = (self.fresh("Srq"), self.fresh("SrqH"), self.fresh("h"));
                self.items
                    .push(format!("effect {e} {{ tail op get() -> &mut &Int; }}"));
                self.items.push(format!(
                    "handler {h}(mut r: &mut &Int) for {e} {{\n    tail get() {{ &mut *self.r }}\n}}"
                ));
                let stored = if bad { "x".to_string() } else { z.clone() };
                out.push(format!(
                    "with {hn} = {h}(&mut {r}) {{ let x = 5; let w = 7; let y = &w; let q = {hn}.get(); if coin() {{ q = &mut y; }} else {{ () }}; {{ let m = replace(&mut *q, &{stored}); destroy m }}; () }};"
                ));
                format!("*{r}")
            }
            _ => {
                let body = match (bad, self.rng.below(4)) {
                    (true, 0) => "*p = &x; p = p2;",
                    (true, 1) => {
                        "let w = &x; if coin() { p = &mut w; } else { () }; { let o = replace(&mut *p, &x); destroy o };"
                    }
                    (true, _) => "let q = &mut *p; *q = &x; p = p2;",
                    (false, 0) => "*p = y; p = p2;",
                    (false, 1) => "*p = *p2; p = p2;",
                    (false, 2) => "let w = &x; p = &mut w; *p = &x;",
                    (false, _) => {
                        "let w = &x; let w2 = &x; if coin() { p = &mut w; } else { p = &mut w2; }; { let o = replace(&mut *p, &x); destroy o };"
                    }
                };
                self.items.push(format!(
                    "fn {f}(p: &mut &Int, p2: &mut &Int, y: &Int) -> Int {{ let x = 5; {body} 0 }}"
                ));
                out.push(format!("{f}(&mut {r}, &mut {r2}, &{z});"));
                format!("*{r}")
            }
        };
        self.bind_int(out, "x", read);
    }

    /// An outer copy local borrows a block local, then an abort leaves the block before it is
    /// re-pointed (R-abort-path-copy-local).
    fn abort_path_copy(&mut self, out: &mut Vec<String>, d: u32) {
        let q = match self.pick_ty(Ty::Ref) {
            Some(q) if self.chance(0.5) => q,
            _ => {
                let r = self.reference(d.saturating_sub(1));
                self.let_val(out, Ty::Ref, r, 0.0)
            }
        };
        let qn = self.use_var(q);
        let back = self.reference(d.saturating_sub(1));
        let v = self.simple_int().code;
        // A block local (the hole), or one declared outside the `with` (fine).
        let outer = self.chance(0.2);
        let x = self.fresh("xab");
        if outer {
            out.push(format!("let {x} = {v};"));
        }
        let (header, op) = if self.chance(0.5) {
            self.need("Ab");
            let h = self.fresh("AbPath");
            let c = self.coin_or_true();
            self.items.push(format!(
                "handler {h} for Ab {{ fallible f() {{ if {c} {{ abort(()) }} else {{ () }} }} }}"
            ));
            let hn = self.fresh("h");
            (format!("with {hn} = {h}"), format!("{hn}.f();"))
        } else {
            let h = self.catch_item();
            let c = self.fresh("c");
            let op = if self.chance(0.5) {
                self.need("boom_c");
                format!("boom_c[{c}]();")
            } else {
                format!("if coin() {{ {c}.throw(\"e\") }} else {{ () }};")
            };
            (format!("with {c} = {h}"), op)
        };
        let decl = if outer {
            String::new()
        } else {
            format!("let {x} = {v}; ")
        };
        let g = self.guard();
        out.push(format!(
            "{header} {{ {{ {decl}{qn} = &{x}; {op} {qn} = {}; () }}; () }}{g};",
            back.code
        ));
        self.store_into(q, back.deps, true);
        self.bind_int(out, "y", format!("*{qn}"));
    }

    /// A borrow of a block's copy local stored in an `&mut` parameter's referent (through a
    /// copy `q = &mut *p` or a callee; by a block, by a `with` body an abort unwinds, or by a
    /// guard on an abort landing at that `with`; in a function or a `tail` clause) is read past
    /// the block on a path that then halts, which reaches no exit of the unit
    /// (R-store-param-referent-block-dies, R-store-param-referent-block-dies-clause,
    /// R-store-param-referent-unwound, R-store-param-referent-guard-lands; decision 3664). The
    /// neighbours declare the local before the block, so it outlives the read.
    fn param_referent_dies(&mut self, out: &mut Vec<String>) {
        let Some(pr) = self.cap(CapK::Process) else {
            return self.handed_maybe_moved(out);
        };
        let (x, q) = (self.fresh("x"), self.fresh("q"));
        let decl = format!("let {x} = {}; ", self.lit().code);
        let (inner, before) = match self.chance(0.3) {
            true => (String::new(), decl),
            false => (decl, String::new()),
        };
        let store = match self.chance(0.6) {
            true => format!("let {q} = &mut *p; *{q} = &{x};"),
            false => {
                let set = self.fresh("rf_set");
                self.items.push(format!(
                    "fn {set}(dst: &mut &Int, src: &Int) -> Unit {{ *dst = src }}"
                ));
                format!("{set}(&mut *p, &{x});")
            }
        };
        let block = match self.rng.below(3) {
            0 => format!("{{ {inner}{store} }};"),
            n => {
                self.need("boom_c");
                let (h, t) = (self.catch_item(), self.fresh("t"));
                match n {
                    1 => format!("with {t} = {h} {{ {inner}{store} boom_c[{t}](); () }};"),
                    _ => format!(
                        "with {t} = {h} {{ boom_c[{t}]() on_abort {{ {inner}{store} }}; () }};"
                    ),
                }
            }
        };
        let body = format!("if c {{ {before}{block} let w = **p; pr.abort() }} else {{ 0 }}");
        let (z, r) = (self.fresh("z"), self.fresh("r"));
        let v = self.simple_int().code;
        let c = self.coin_or_true();
        out.push(format!("let {z} = {v}; let {r} = &{z};"));
        let call = if self.chance(0.7) {
            let f = self.fresh("rf_dies");
            self.items.push(format!(
                "fn {f}[pr: Process](p: &mut &Int, c: Bool) -> Int {{ {body} }}"
            ));
            format!("{f}[{pr}](&mut {r}, {c})")
        } else {
            let (eff, h, hn) = (self.fresh("Rf"), self.fresh("RfH"), self.fresh("h"));
            self.items.push(format!(
                "effect {eff} {{ tail op put(p: &mut &Int, c: Bool) -> Int; }}"
            ));
            self.items.push(format!(
                "handler {h}[pr: Process] for {eff} {{ tail put(p: &mut &Int, c: Bool) {{ {body} }} }}"
            ));
            format!("with {hn} = {h}[{pr}] {{ {hn}.put(&mut {r}, {c}) }}")
        };
        self.bind_int(out, "x", call);
        self.bind_int(out, "x", format!("*{r}"));
    }

    // ------------------------------------------------------------ boxes, owners, regions

    /// A `forget` struct holding a `Box[home]`, dropped implicitly, assigned over, or kept in
    /// handler state (R-forget-struct-box-dropped); moving the box out is the neighbour.
    fn forget_box(&mut self, out: &mut Vec<String>) {
        self.need("WB");
        let Some((_, a, name)) = self.hole_arena(out) else {
            return;
        };
        let v = self.simple_int().code;
        let lit = format!("with {a} {{ WB {{ b: new[{a}.alloc] N {{ x: {v} }} }} }}");
        let w = self.fresh("w");
        match self.rng.below(4) {
            0 | 1 => {
                let ann = match &name {
                    Some(n) if self.chance(0.5) => format!(": WB[{n}]"),
                    _ => String::new(),
                };
                out.push(format!("let {w}{ann} = {lit};"));
                if self.chance(0.3) {
                    let v2 = self.simple_int().code;
                    out.push(format!(
                        "{w} = with {a} {{ WB {{ b: new[{a}.alloc] N {{ x: {v2} }} }} }};"
                    ));
                }
                if self.chance(0.2) {
                    let b = self.fresh("bx");
                    out.push(format!("let {b} = {w}.b;"));
                    out.push(format!("destroy {b};"));
                }
            }
            2 if name.is_some() => {
                self.need("Nop");
                let h = self.fresh("HW");
                let n = name.expect("region name");
                self.items.push(format!(
                    "handler {h}(w: WB[{n}]) for Nop {{ tail nop() {{ () }} }}"
                ));
                let hn = self.fresh("h");
                out.push(format!(
                    "with {a} {{ with {hn} = {h}(WB {{ b: new[{a}.alloc] N {{ x: {v} }} }}) {{ {hn}.nop() }} }};"
                ));
            }
            _ => out.push(format!("let {w} = {lit};")),
        }
    }

    /// A borrow of one `Buf` element stored into another element's `Mutex` behind `&`, by code
    /// the caller cannot see (decisions 13030, 13031): a generic `tie<T>` handed `&Buf<T>`, or
    /// a generic struct's drop glue holding it, performing a `keep` op whose clause, for
    /// `T = W`, does the store; or a handler's `finally` or clause, or a struct's drop glue,
    /// holding `&Buf<W>` and doing it; the caller then grows the buffer or not, and reads the
    /// payload. The neighbours store the element's value into a `Mutex[Int]`, or bound
    /// `T: owned` with that payload.
    fn keep_store_behind_ref(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(pn), Some(lk)) = (
            self.cap(CapK::Alloc),
            self.cap(CapK::Panic),
            self.root_cap(CapK::Lock),
        ) else {
            return;
        };
        let (w, put, xs, k, b) = (
            self.fresh("W"),
            self.fresh("put_w"),
            self.fresh("xs"),
            self.fresh("k"),
            self.fresh("b"),
        );
        let v = format!("_{}", self.fresh("v"));
        let borrow = self.chance(0.6);
        let (payload, none, store, read) = match borrow {
            true => (
                format!("Option<&{w}>"),
                format!("None<&{w}>()"),
                format!("*p = Some<&{w}>(a)"),
                "match *p { Some(r) => r.i, None => 0 }".to_string(),
            ),
            false => (
                "Int".to_string(),
                "0".to_string(),
                "*p = a.i".to_string(),
                "*p".to_string(),
            ),
        };
        self.items.push(format!(
            "struct {w}: destruct {{ i: Int, m: Mutex[{payload}] }}"
        ));
        self.items.push(format!(
            "fn {put}[l: Lock](a: &{w}, b: &{w}) -> Unit {{ l.with_lock(&b.m, |p: &mut {payload}| -> Unit {{ {store} }}) }}"
        ));
        let mk = |i: &str| format!("{w} {{ i: {i}, m: mutex<{payload}>({none}) }}");
        let build = format!(
            "let {xs}: Buf<{w}>[_] = buf_with_capacity<{w}>[{al}](2usize); buf_push<{w}>[{al}](&mut {xs}, {}); buf_push<{w}>[{al}](&mut {xs}, {});",
            mk("4"),
            mk("5")
        );
        let grow = match self.chance(0.7) {
            true => format!(
                "let {k} = 0; loop {{ if {k} < 40 {{ buf_push<{w}>[{al}](&mut {xs}, {}); {k} = {k} +% 1; }} else {{ break }} }};",
                mk(&k)
            ),
            false => String::new(),
        };
        let tail = format!(
            "let {b} = buf_ref_checked<{w}>[{pn}](&{xs}, 1usize); let {v} = {lk}.with_lock(&(*{b}).m, |p: &mut {payload}| -> Int {{ {read} }}); destroy {xs};"
        );
        let h = self.fresh("h");
        if self.chance(0.5) {
            let (e, hl, tie) = (self.fresh("Link"), self.fresh("LinkW"), self.fresh("tie"));
            let bound = if !borrow && self.chance(0.5) {
                ": owned"
            } else {
                ""
            };
            self.items.push(format!(
                "effect {e}<T> {{ tail op link(a: keep &T, b: keep &T) -> Unit; }}"
            ));
            self.items.push(format!(
                "handler {hl}[l: Lock] for {e}<{w}> shared {{ tail link(a: &{w}, b: &{w}) {{ {put}[l](a, b) }} }}"
            ));
            let perform = if self.chance(0.5) {
                self.items.push(format!(
                    "fn {tie}<T{bound}>[c: {e}<T> shared, q: Panic](xs: &Buf<T>[_]) -> Unit {{ c.link(buf_ref_checked<T>[q](xs, 0usize), buf_ref_checked<T>[q](xs, 1usize)); }}"
                ));
                format!("{tie}<{w}>[{h}, {pn}](&{xs});")
            } else {
                // The perform in a generic struct's drop glue (decision 13030's glue route).
                let (dn, dd) = (self.fresh("D"), self.fresh("dd"));
                self.items.push(format!(
                    "struct {dn}<T{bound}>: destruct {{ xs: &Buf<T>[home] }} drop[c: {e}<T> shared, q: Panic] {{ c.link(buf_ref_checked<T>[q](self.xs, 0usize), buf_ref_checked<T>[q](self.xs, 1usize)) }}"
                ));
                format!("{{ let {dd} = {dn}<{w}> {{ xs: &{xs} }}; destroy[{h}, {pn}] {dd}; }};")
            };
            out.push(format!(
                "with {h} = {hl}[{lk}] {{ {build} {perform} {grow} {tail} }};"
            ));
        } else {
            let (e, fh) = (self.fresh("Nop"), self.fresh("Fin"));
            let doit = format!(
                "{put}[l](buf_ref_checked<{w}>[q](self.xs, 0usize), buf_ref_checked<{w}>[q](self.xs, 1usize));"
            );
            let (clause, fin, body) = match self.rng.below(3) {
                0 => (
                    "{ () }".to_string(),
                    format!(" finally {{ {doit} }}"),
                    "()".to_string(),
                ),
                1 => (format!("{{ {doit} }}"), String::new(), format!("{h}.nop()")),
                // The store in a struct's drop glue (decision 13031's glue route).
                _ => (String::new(), String::new(), String::new()),
            };
            out.push(build);
            if clause.is_empty() {
                self.items.push(format!(
                    "struct {fh}: destruct {{ xs: &Buf<{w}>[home] }} drop[l: Lock, q: Panic] {{ {doit} }}"
                ));
                let dd = self.fresh("dd");
                out.push(format!(
                    "{{ let {dd} = {fh} {{ xs: &{xs} }}; destroy[{lk}, {pn}] {dd}; }};"
                ));
            } else {
                self.items
                    .push(format!("effect {e} {{ tail op nop() -> Unit; }}"));
                self.items.push(format!(
                    "handler {fh}[l: Lock, q: Panic](xs: &Buf<{w}>[_]) for {e} {{ tail nop() {clause}{fin} }}"
                ));
                out.push(format!("with {h} = {fh}[{lk}, {pn}](&{xs}) {{ {body} }};"));
            }
            if !grow.is_empty() {
                out.push(grow);
            }
            out.push(tail);
        }
    }

    /// A prelude `OnceCell`'s synchronised field borrowed shared (decision 2282): the hole
    /// variants write the state word through `&c.state` outside `unsafe` (a store, a strong or
    /// weak `compare_exchange` or a `fetch_or`, a callee storing through the `&Atomic[u8]` it
    /// is handed, or a field step through `&c`), so a later `once_get` may lend the slot unset
    /// (R-UnsafeScope clause 6); the neighbours load the state inside `unsafe`, copy the plain
    /// `data` field, or borrow the cell whole for `once_get`. The cell is set before or after,
    /// or not at all.
    fn oncecell_field_borrow(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let v = self.simple_int().code;
        let (c, x, y) = (self.fresh("oc"), self.fresh("x"), self.fresh("y"));
        let (e, z, w) = (self.fresh("e"), self.fresh("z"), self.fresh("w"));
        let poke = match (self.chance(0.5), self.rng.below(4)) {
            (true, 0) => format!("atomic_store(&{c}.state, 2u8, Release);"),
            (true, 1) => match self.rng.below(3) {
                0 => format!(
                    "match compare_exchange(&{c}.state, 0u8, 2u8, AcqRel, Relaxed) {{ Ok(_) => (), Err(_) => () }};"
                ),
                1 => format!(
                    "match compare_exchange_weak(&{c}.state, 0u8, 2u8, AcqRel, Relaxed) {{ Ok(_) => (), Err(_) => () }};"
                ),
                _ => format!("let {y} = fetch_or(&{c}.state, 2u8, Release);"),
            },
            (true, 2) => {
                let f = self.fresh("poke");
                self.items.push(format!(
                    "fn {f}(a: &Atomic[u8]) -> Unit {{ atomic_store(a, 2u8, Release) }}"
                ));
                format!("{f}(&{c}.state);")
            }
            (true, _) => {
                let r = self.fresh("r");
                format!("let {r} = &{c}; atomic_store(&(*{r}).state, 2u8, Release);")
            }
            (false, 0) => format!("let {y} = atomic_load(unsafe {{ &{c}.state }}, Acquire);"),
            (false, 1) => format!("let {y} = {c}.data;"),
            (false, _) => format!(
                "let {y} = &{c}; match once_get<Int>({y}) {{ Some({z}) => (), None => () }};"
            ),
        };
        let set = format!("match once_try_set<Int>(&{c}, {v}) {{ Ok(_) => (), Err({e}) => () }};");
        out.push(format!("let {c} = once_new<Int>[{al}]();"));
        match self.rng.below(3) {
            0 => out.extend([set, poke]),
            1 => out.extend([poke, set]),
            _ => out.push(poke),
        }
        out.push(format!(
            "let {x} = match once_get<Int>(&{c}) {{ Some({w}) => *{w}, None => 0 }};"
        ));
        out.push(format!("destroy[{al}] {c};"));
    }

    /// A helper releases its arena while a box in it is still owed, and its path then never
    /// ends: a `loop` no `break` leaves (a tail, a statement, both arms of an `if`) or an empty
    /// `match` on a call that never returns (R-region-destroy-before-endless-loop, -if-of-loops,
    /// -empty-match; decision 3667). The neighbours leave such a `loop` by a `return`: one owes
    /// the box on the back edge with its region live and destroys both there, one destroys the
    /// box before the region.
    fn release_then_spin(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return self.box_in_region(out);
        };
        self.need("N");
        let f = self.fresh("rs_fn");
        let v = self.simple_int().code;
        let count = |exit: &str| {
            format!(
                "let i = 0; loop {{ if i == 2 {{ {exit}return i +% n }} else {{ () }}; i = i +% 1 }}"
            )
        };
        let rest = match self.rng.below(7) {
            0 => "destroy a; loop {}".to_string(),
            1 => "destroy a; loop { event(\"spin\") }; 0".to_string(),
            2 => "destroy a; if coin() { loop {} } else { loop { event(\"spin\") } }".to_string(),
            3 => {
                let void = self.fresh("RsVoid");
                let never = self.fresh("rs_never");
                self.items.push(format!("enum {void}: forget {{}}"));
                self.items
                    .push(format!("fn {never}() -> {void} {{ loop {{}} }}"));
                format!("destroy a; match {never}() {{}}")
            }
            4 | 5 => count("destroy b; destroy a; "),
            _ => format!("destroy b; destroy a; {}", count("")),
        };
        self.items.push(format!(
            "fn {f}[al: Alloc](n: Int) -> Int {{ let a = arena[al](); let b = with a {{ new[a.alloc] N {{ x: n }} }}; {rest} }}"
        ));
        self.bind_int(out, "x", format!("{f}[{al}]({v})"));
    }

    /// A box stored in an arena or an `Rc`, or leaked into an arena (R-arena-stores-box,
    /// R-rc-of-box, A-leak-ref-box); or a callback whose type names `_` called inside a `with`
    /// of a local arena (R-callback-ambient-result-in-with, -arg-in-with; decision 377).
    fn box_in_region(&mut self, out: &mut Vec<String>) {
        self.need("N");
        let v = self.simple_int().code;
        let k = self.rng.below(6);
        let Some((_, a, _)) = self.hole_arena(out) else {
            return;
        };
        let x = self.fresh("x");
        match k {
            0 | 1 => {
                let r = self.fresh("rbox");
                let (open, src) = match self.rng.below(3) {
                    0 if self.cap(CapK::Alloc).is_some() => {
                        (String::new(), self.cap(CapK::Alloc).expect("alloc"))
                    }
                    _ => (format!("with {a} "), format!("{a}.alloc")),
                };
                let e = format!("alloc_ref({a}, new[{src}] N {{ x: {v} }})");
                let e = if open.is_empty() {
                    e
                } else {
                    format!("{open}{{ {e} }}")
                };
                out.push(format!("let {r} = {e};"));
                out.push(format!("let {x} = {r}.x;"));
            }
            2 => {
                self.need("WB");
                let r = self.fresh("rbox");
                out.push(format!(
                    "let {r} = with {a} {{ alloc_ref({a}, WB {{ b: new[{a}.alloc] N {{ x: {v} }} }}) }};"
                ));
                out.push(format!("let {x} = {r}.b.x;"));
            }
            3 => {
                let r = self.fresh("rcbox");
                out.push(format!(
                    "let {r} = with {a} {{ rc[{a}.alloc](new[{a}.alloc] N {{ x: {v} }}) }};"
                ));
                out.push(format!("let {x} = 0;"));
            }
            4 => {
                let r = self.fresh("lbox");
                out.push(format!(
                    "let {r} = with {a} {{ leak_ref({a}, new[{a}.alloc] N {{ x: {v} }}) }};"
                ));
                out.push(format!("let {x} = {r}.x;"));
            }
            _ => match (self.cap(CapK::Alloc), self.cap(CapK::Free)) {
                (Some(al), Some(fr)) => {
                    let f = self.fresh("cbamb");
                    // `fr` is redundant beside `al`, an `Alloc` freeing its own region; a callee
                    // with neither cannot free the reply: the R-DropRow neighbour.
                    let with_fr = self.chance(0.7);
                    let (fcap, farg) = if with_fr {
                        (", fr: Free", format!(", {fr}"))
                    } else {
                        ("", String::new())
                    };
                    if self.chance(0.5) {
                        if with_fr || self.chance(0.5) {
                            self.items.push(format!(
                                "fn {f}[al: Alloc{fcap}](g: fn() -> Box[_] N) -> Int {{ let s = arena[al](); with s {{ let b = g(); let n = b.x; destroy b; n }} }}"
                            ));
                            out.push(format!(
                                "let {x} = {f}[{al}{farg}](|| -> Box[_] N {{ new[{al}] N {{ x: {v} }} }});"
                            ));
                        } else {
                            self.items.push(format!(
                                "fn {f}(g: fn() -> Box[_] N) -> Int {{ let b = g(); let n = b.x; destroy b; n }}"
                            ));
                            out.push(format!(
                                "let {x} = {f}(|| -> Box[_] N {{ new[{al}] N {{ x: {v} }} }});"
                            ));
                        }
                    } else {
                        // A box in the callee's arena is not in its entry `_` (R-Home); one
                        // from `al` is the neighbour.
                        let src = if self.chance(0.5) { "s.alloc" } else { "al" };
                        self.items.push(format!(
                            "fn {f}[al: Alloc{fcap}](g: fn(Box[_] N) -> Int) -> Int {{ let s = arena[al](); with s {{ g(new[{src}] N {{ x: 5 }}) }} }}"
                        ));
                        out.push(format!(
                            "let {x} = {f}[{al}{farg}](|b: Box[_] N| -> Int {{ let n = b.x; destroy b; n }});"
                        ));
                    }
                }
                _ => out.push(format!("let {x} = 0;")),
            },
        }
        self.declare(x, Ty::Int, Deps::new());
    }

    /// An arena owner replaced through `&mut` while a reference into it lives on
    /// (R-owner-reassign-through-mut).
    fn owner_reassign(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(al) = self.arena_alloc() else {
            return;
        };
        let Some((r, a, _)) = self.hole_arena(out) else {
            return;
        };
        if self.regions[r].active > 0 {
            return self.forget_box(out);
        }
        let held = self
            .pick_var(|g, id| g.vars[id].ty == Ty::RefN(r))
            .filter(|_| self.chance(0.4));
        let rn = match held {
            Some(id) => self.use_var(id),
            None => {
                let v = self.int(d.saturating_sub(1));
                self.need("N");
                let id = self.let_val(
                    out,
                    Ty::RefN(r),
                    Val::new(
                        format!("alloc_ref({a}, N {{ x: {} }})", v.code),
                        deps1(Dep::Reg(r)),
                    ),
                    0.0,
                );
                self.vars[id].name.clone()
            }
        };
        if self.chance(0.5) {
            let m = self.fresh("mown");
            out.push(format!("let {m} = &mut {a};"));
            out.push(format!("*{m} = arena[{al}]();"));
        } else {
            self.need("swap_arena");
            out.push(format!("swap_arena[{al}](&mut {a});"));
        }
        self.bind_int(out, "x", format!("{rn}.x"));
    }

    /// Two sibling blocks bind the same arena name; a tracked owner stores a box of the first
    /// and is released in the second (R-region-sibling-identity).
    fn sibling_identity(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.arena_alloc() else {
            return;
        };
        let s = if self.chance(0.6) { "WD" } else { "WB" };
        self.need(s);
        let t = self.fresh("tsib");
        let a = self.fresh("a");
        // A different name in the second block is the neighbour.
        let a2 = if self.chance(0.8) {
            a.clone()
        } else {
            self.fresh("a")
        };
        let v = self.simple_int().code;
        out.push(format!("let {t} = tracked_arena[{al}]();"));
        out.push(format!(
            "{{\n    let {a} = arena[{al}]();\n    let w = with {a} {{ {s} {{ b: new[{a}.alloc] N {{ x: {v} }} }} }};\n    alloc_ref({t}, w);\n    ()\n}};"
        ));
        let extra = if self.chance(0.4) {
            format!("let z = alloc_ref({a2}, N {{ x: 2 }});\n    ")
        } else {
            String::new()
        };
        out.push(format!(
            "{{\n    let {a2} = arena[{al}]();\n    {extra}destroy {t};\n    ()\n}};"
        ));
    }

    /// Drop glue hands a `Ref[home]` to a function that reads it, and the referent is
    /// released first (R-tracked-peer-helper); reading in the glue itself is the neighbour.
    fn tracked_peer(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.arena_alloc() else {
            return;
        };
        let s = if self.chance(0.8) {
            "Notify"
        } else {
            "NotifyD"
        };
        self.need(s);
        let t = self.fresh("tp");
        let (a, n, b) = (self.fresh("lf"), self.fresh("nt"), self.fresh("lf"));
        out.push(format!("let {t} = tracked_arena[{al}]();"));
        out.push(format!("let {a} = alloc_ref({t}, Leaf {{ n: 1 }});"));
        if self.chance(0.5) {
            out.push(format!("let {n} = alloc_ref({t}, {s} {{ target: {a} }});"));
            out.push(format!("let {b} = alloc_ref({t}, Leaf {{ n: 2 }});"));
        } else {
            out.push(format!("let {b} = alloc_ref({t}, Leaf {{ n: 2 }});"));
            out.push(format!("let {n} = alloc_ref({t}, {s} {{ target: {a} }});"));
        }
        if self.chance(0.7) {
            out.push(format!("{n}.target = {b};"));
        }
        out.push(format!("destroy {t};"));
    }

    /// A tracked owner seen at two release lists: a `Gen` handle widened by an annotation, an
    /// `if` or a struct argument, through which `gen_set` stores a `File`-holding owner that
    /// `gen_free` hands back through the narrow copy (R-gen-widen-annotation, -join,
    /// -named-join); a clause parameter narrower than its op's (R-clause-param-narrower). An
    /// exact `Gen` slot and a clause covering the op's list are the neighbours (decisions 238, 239).
    fn release_list_views(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(pn)) = (self.cap(CapK::Alloc), self.cap(CapK::Panic)) else {
            return self.tracked_peer(out);
        };
        self.need("File");
        self.need("FsLog");
        let g = self.guard();
        let (fs, s, t) = (self.fresh("fs"), self.fresh("s"), self.fresh("t"));
        let setup = format!(
            "let {t} = tracked_arena[{al}](); let {t}x = alloc_ref({t}, File {{ fd: 1 }});"
        );
        if self.chance(0.4) {
            let (eff, h) = (self.fresh("Sink"), self.fresh("Eat"));
            let (caps, ty, args) = match self.rng.below(3) {
                0 => ("", "Tracked", String::new()),
                1 => ("[fs: Fs]", "Tracked[File]", format!("[{fs}]")),
                _ => {
                    self.need("G");
                    ("[fs: Fs]", "Tracked[File, G]", format!("[{fs}]"))
                }
            };
            let body = if caps.is_empty() {
                "destroy x"
            } else {
                "destroy[fs] x"
            };
            self.items.push(format!(
                "effect {eff} {{ tail op put(x: Tracked[File]) -> Unit; }}"
            ));
            self.items.push(format!(
                "handler {h}{caps} for {eff} {{ tail put(x: {ty}) {{ {body} }} }}"
            ));
            out.push(format!(
                "with {fs} = FsLog {{ with {s} = {h}{args} {{ {setup} {s}.put({t}) }} }}{g};"
            ));
            return;
        }
        let (p, ge, gf, w) = (
            self.fresh("p"),
            self.fresh("ge"),
            self.fresh("gf"),
            self.fresh("w"),
        );
        let wide = format!(
            "let {w}f: Tracked[File] = tracked_arena[{al}](); let {gf} = gen_new({p}, {w}f);"
        );
        let free_gf = format!("let {w}c = gen_free[{pn}]({p}, {gf}); destroy {w}c;");
        let (exact, views, target, free) = match self.rng.below(4) {
            0 => (
                false,
                format!("let {w}: Gen[{p}] Tracked[File] = {ge};"),
                w.clone(),
                String::new(),
            ),
            1 => (
                false,
                format!("{wide} let {w} = if coin() {{ {ge} }} else {{ {gf} }};"),
                w.clone(),
                free_gf,
            ),
            2 => {
                self.need("HG");
                (
                    false,
                    format!(
                        "{wide} let {w} = if coin() {{ HG<Tracked> {{ g: {ge} }} }} else {{ HG<Tracked[File]> {{ g: {gf} }} }};"
                    ),
                    format!("{w}.g"),
                    free_gf,
                )
            }
            _ => (true, format!("let {w} = {ge};"), w.clone(), String::new()),
        };
        let elem = if exact { "Tracked[File]" } else { "Tracked" };
        // The value read back through `ge` is released outside `FsLog`, as its type says it may.
        let (keep, back) = if exact {
            (format!("{{ destroy {w}b; () }}"), String::new())
        } else {
            (format!("{w}b"), format!("destroy {w}k;"))
        };
        out.push(format!(
            "{{ let {w}k = with {fs} = FsLog {{ let {p} = pool[{al}](); let {ge}: Gen[{p}] {elem} = gen_new({p}, tracked_arena[{al}]()); {views} {setup} let {w}o = gen_set[{pn}]({target}, {t}); destroy {w}o; {free} let {w}b = gen_free[{pn}]({p}, {ge}); destroy {p}; {keep} }}{g}; {back} () }};"
        ));
    }

    // ------------------------------------------------------------ receiver loans

    /// A loan of `h`'s state (`peek`, of a field no clause writes: R-HandOut clause 8 lends
    /// written state only inward) is live across a use that enters `h`: a perform, a helper or
    /// closure given it, a callback argument, drop glue, or the same
    /// through a Δ_inst handler `G[h]` (its clause or `finally`), or a helper taking both
    /// capabilities (R-loan-state-via-inst/-glue/-with/-cap-params, -closure-arg), or a helper
    /// that stores the loan through an `&mut` parameter before entering (decision 470). A
    /// `shared` `h`'s `&` loan (Mode), reading before the use and storing after it are the
    /// neighbours.
    fn loan_delta_inst(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Xe");
        let hh = self.rl_handler();
        let g = self.fresh("GRl");
        // Entering `h` from the clause or `finally`; neither is the legitimate neighbour.
        let (x_body, fin) = match self.rng.weighted(&[4, 2, 1]) {
            0 => ("e.bump()", ""),
            1 => ("()", " finally { e.bump() }"),
            _ => ("()", ""),
        };
        self.items.push(format!(
            "handler {g}[e: Rl] for Xe {{ tail x() {{ {x_body} }}{fin} }}"
        ));
        let (hn, gn, p) = (self.fresh("h"), self.fresh("g"), self.fresh("pl"));
        let v = self.simple_int().code;
        let o = self.open_with(format!("with {hn} = {hh}({v}, 0)"));
        let mut body = self.hole_filler(d);
        let via = self.chance(0.6);
        let (c, cop, eff) = if via {
            (gn.clone(), "x", "Xe")
        } else {
            (hn.clone(), "bump", "Rl")
        };
        let (rd, end) = match self.rng.below(5) {
            0 => {
                let y = self.fresh("y");
                (format!("let {y} = *{p}; "), y)
            }
            _ => (String::new(), format!("*{p}")),
        };
        let lp = format!("let {p} = {hn}.peek(); {rd}");
        let tail = match self.rng.below(8) {
            5 => {
                body.push(lp);
                body.push(format!("with {gn} = {g}[{hn}] {{ {gn}.x() }};"));
                end
            }
            6 => {
                let f = self.fresh("fcap");
                self.items.push(format!(
                    "fn {f}[c: {eff}, e: Rl]() -> Int {{ let {p} = e.peek(); {rd}c.{cop}(); {end} }}"
                ));
                if via {
                    format!("with {gn} = {g}[{hn}] {{ {f}[{gn}, {hn}]() }}")
                } else {
                    format!("{f}[{hn}, {hn}]()")
                }
            }
            7 => {
                let f = self.fresh("fout");
                let z = self.fresh("z");
                let (store, enter) = ("*q = e.peek();", format!("c.{cop}();"));
                let body_f = if self.chance(0.7) {
                    format!("{store} {enter}")
                } else {
                    format!("{enter} {store}")
                };
                self.items.push(format!(
                    "fn {f}[c: {eff}, e: Rl](q: &mut &Int) -> Unit {{ {body_f} }}"
                ));
                let caps = if via {
                    format!("{gn}, {hn}")
                } else {
                    format!("{hn}, {hn}")
                };
                let stmts = format!("let {z} = 0; let {p} = &{z}; {f}[{caps}](&mut {p}); {rd}");
                if via {
                    format!("with {gn} = {g}[{hn}] {{ {stmts} {end} }}")
                } else {
                    body.push(stmts);
                    end
                }
            }
            k => {
                let mut pre = String::new();
                let site = match k {
                    0 => format!("{c}.{cop}();"),
                    1 => {
                        let f = self.fresh("lgo");
                        self.items
                            .push(format!("fn {f}[c: {eff}]() -> Unit {{ c.{cop}() }}"));
                        format!("{f}[{c}]();")
                    }
                    2 => {
                        let f = self.fresh("lcl");
                        format!("let {f} = || -> Unit {{ {c}.{cop}() }}; {f}();")
                    }
                    3 => {
                        let f = self.fresh("lrun");
                        self.items
                            .push(format!("fn {f}(g: fn() -> Unit) -> Unit {{ g() }}"));
                        format!("{f}(|| -> Unit {{ {c}.{cop}() }});")
                    }
                    _ => {
                        let s = if via { "DXe" } else { "DRl" };
                        self.need(s);
                        let dn = self.fresh("dl");
                        pre = format!("let {dn} = {s} {{}}; ");
                        format!("destroy {dn};")
                    }
                };
                let stmts = format!("{pre}{lp}{site}");
                if via {
                    format!("with {gn} = {g}[{hn}] {{ {stmts} {end} }}")
                } else {
                    body.push(stmts);
                    end
                }
            }
        };
        self.close_with(o, body, Some(tail), out);
    }

    /// `finally[c]` holds a `&` or `&mut` borrow of the state across a use of its own
    /// capability: a perform, a helper, a closure or drop glue (R-finally-self-borrow-own-op,
    /// -helper, -shared); a `shared` receiver's `&` borrow (Mode), reading before the use and
    /// borrowing after it are the neighbours (A-finally-self-borrow-shared, -after-op).
    fn finally_self_borrow(&mut self, out: &mut Vec<String>) {
        self.need("Bm");
        let h = self.fresh("Hf");
        let sh = if self.chance(0.3) { " shared" } else { "" };
        let mutb = self.chance(0.6);
        let b = if mutb { "&mut " } else { "&" };
        let site = match self.rng.below(5) {
            0 => {
                self.need("kick_bm");
                "kick_bm[c]();"
            }
            1 => "let f = || -> Unit { c.bump() }; f();",
            2 => {
                self.need("DBm");
                "let d = DBm {}; destroy d;"
            }
            _ => "c.bump();",
        };
        let fin = match self.rng.below(6) {
            0 => format!("{site} let p = {b}self.n; let v = *p; ()"),
            1 => format!("let p = {b}self.n; let v = *p; {site} ()"),
            2 if mutb => format!("let p = {b}self.n; {site} *p = 7; ()"),
            _ => format!("let p = {b}self.n; {site} let v = *p; ()"),
        };
        self.items.push(format!(
            "handler {h}(mut n: Int) for Bm{sh} {{ tail bump() {{ self.n = self.n +% 1 }} finally[c] {{ {fin} }} }}"
        ));
        let hn = self.fresh("h");
        let v = self.simple_int().code;
        out.push(format!("with {hn} = {h}({v}) {{ {hn}.bump() }};"));
    }

    /// `finally[c]` of a `shared` handler serving `Alloc` in its capability's region holds a
    /// payload borrow of a `mut` enum field across a release whose block `c` frees (a box's
    /// `destroy[c]`, `unbox[c]`, an `Rc`, a `dyn` box, an arena `c` backs), whose `free` clause
    /// replaces the field (R-finally-own-free-destroy-shape, -unbox-shape,
    /// -backing-release-shape, decision 9740); reading before the release, releasing through
    /// the outer allocator and a handler with no `mut` field are the neighbours
    /// (A-finally-own-free-read-before, A-finally-other-free-borrow-held,
    /// A-finally-own-free-no-mut).
    fn finally_own_free(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [h, e, full, empty, hn] = ["Hff", "Off", "Fff", "Eff", "hff"].map(|p| self.fresh(p));
        let mutf = self.chance(0.85);
        let r = if self.chance(0.85) { "c" } else { "up" };
        let (pre, rel, post) = match self.rng.below(5) {
            0 => ("", format!("let b = new[up] (5); destroy[{r}] b;"), ""),
            1 => (
                "",
                format!("let b = new[up] (5); let q = unbox[{r}](b);"),
                "",
            ),
            2 => ("", format!("let b = rc[up](5); destroy[{r}] b;"), ""),
            3 => (
                "",
                format!("let b = dyn[up] |x: Int| -> Int {{ x }}; destroy[{r}] b;"),
                "",
            ),
            _ => (
                "let a = arena[c](); with a { let b = new[a.alloc] (5); destroy b; };",
                "destroy a;".to_string(),
                "destroy a;",
            ),
        };
        let arm = if self.chance(0.2) {
            format!("let v = *p; {rel} ()")
        } else {
            format!("{rel} let v = *p; ()")
        };
        let (field, write) = match mutf {
            true => ("mut e", format!("self.e = {empty};")),
            false => ("e", String::new()),
        };
        self.items
            .push(format!("enum {e}: forget copy {{ {full}(Int), {empty} }}"));
        self.items.push(format!(
            "handler {h}[up: Alloc]({field}: {e}) for Alloc region up shared {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(m: Mem[_]) {{ {write} up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} finally[c] {{ {pre} match &self.e {{ {full}(p) => {{ {arm} }}, {empty} => {{ {post} () }} }} }} }}"
        ));
        out.push(format!("with {hn} = {h}[{al}]({full}(1)) {{ () }};"));
    }

    /// What a handler instance's fields borrow, used where the clauses run later or elsewhere
    /// (decision 344): a pending `finally`'s Δ_inst token across a migration,
    /// a budget's token, a token or `*self.r` or a borrow argument shared with `par`, a borrow
    /// a suspending clause takes at the perform and reads after `resume`/`cancel`, an op result
    /// borrowing it, `*self.r` read by a resuming `par` while the body writes it (decision
    /// 553); the storage is affine, or ends early (re-targeted through a `copy`
    /// enum), or is written beside the reader, and the neighbours keep it portable, alive or
    /// only read. Also a helper's token over its parameter's referent sent to another thread by a
    /// `portable` bound (decision 851).
    fn fields_lent(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let bad = self.chance(0.6);
        let v = self.simple_int().code;
        let (x, g, h) = (self.fresh("Xl"), self.fresh("Gl"), self.fresh("Hl"));
        let aff = if bad { " affine" } else { "" };
        let a = self.fresh("Al");
        self.items
            .push(format!("struct {a}: forget{aff} {{ v: Int }}"));
        self.items
            .push(format!("effect {x} {{ tail op x() -> Int; }}"));
        self.items.push(format!(
            "handler {g}(r: &Int) for {x} shared {{ tail x() {{ *self.r }} }}"
        ));
        let (an, gn) = (self.fresh("a"), self.fresh("g"));
        match self.rng.below(11) {
            10 => {
                let (fz, gz) = (self.fresh("fz"), self.fresh("g"));
                let body = {
                    let go = self.fresh("go");
                    let wait = self.inline_wait("io", 0.85);
                    self.items
                        .push(format!("fn {go}[t: {x}]() -> Int {{ {wait}; t.x() }}"));
                    format!("{go}[{gz}]()")
                };
                self.items.push(format!(
                    "fn {fz}(p: &Int) -> Int {{ with {gz} = {g}(p) {{ {body} }} }}"
                ));
                out.push(format!("{{ let {an} = {a} {{ v: {v} }}; {fz}(&{an}.v) }};"));
            }
            7 => {
                // The clause hands what the fields borrow to a task of a `TExec` it installs;
                // the body re-initialises that storage afterwards (decision 345).
                let Some(th) = self.root_cap(CapK::Threads) else {
                    return;
                };
                self.need("TExec");
                let gs = self.fresh("Gs");
                self.items.push(format!(
                    "handler {gs}[th: Threads, al: Alloc](r: &Int) for {x} shared {{ tail x() {{ with m = TExec[th](slots[al]()) {{ m.spawn(|| -> Unit {{ let w = *self.r; () }}); 0 }} }} }}"
                ));
                let reinit = if self.chance(0.7) {
                    format!("{an} = {an};")
                } else {
                    String::new()
                };
                out.push(format!(
                    "{{ let {an} = {a} {{ v: {v} }}; with {gn} = {gs}[{th}, {al}](&{an}.v) {{ {gn}.x(); {reinit} 0 }} }};"
                ));
            }
            8 => {
                // A closure copies a capture into another after a callee made the first borrow
                // itself (decision 346; its deferred `Nursery` child form is retired with
                // deferral, decision 13271).
                let (l, hh, w, link) = (
                    self.fresh("Ll"),
                    self.fresh("Hh"),
                    self.fresh("Wl"),
                    self.fresh("link"),
                );
                let (cons, nil) = (self.fresh("Cons"), self.fresh("Nil"));
                self.items
                    .push(format!("enum {l}: forget copy {{ {nil}, {cons}(&{hh}) }}"));
                self.items
                    .push(format!("struct {hh}: forget copy {{ l: {l}, v: Int }}"));
                self.items
                    .push(format!("struct {w}: forget copy {{ h: {hh} }}"));
                let (z, e, f) = (self.fresh("z"), self.fresh("e"), self.fresh("f"));
                let mk = |n: &str| format!("{w} {{ h: {hh} {{ l: {nil}, v: {n} }} }}");
                let tie = if bad {
                    self.items.push(format!(
                        "fn {link}(q: &mut {w}) -> Unit {{ let r = &q.h; q.h.l = {cons}(r) }}"
                    ));
                    format!("{link}(&mut {e});")
                } else {
                    String::new()
                };
                let run = format!("let {f} = || -> Unit {{ {z} = {e}; }}; {tie} {f}();");
                out.push(format!(
                    "{{ let {z} = {}; {{ let {e} = {}; {run} () }}; match &{z}.h.l {{ {cons}(p) => (**p).v, {nil} => 0 }} }};",
                    mk("0"),
                    mk(&v)
                ));
            }
            0 => {
                let y = self.fresh("Yl");
                self.items
                    .push(format!("effect {y} {{ tail op y() -> Int; }}"));
                self.items.push(format!(
                    "handler {h}[t: {x}] for {y} shared {{ tail y() {{ 0 }} finally {{ t.x(); () }} }}"
                ));
                let (hn, io) = (self.fresh("h"), self.fresh("io"));
                let wait = self.executor_wait(&io, 0.85);
                out.push(format!(
                    "{{ let {an} = {a} {{ v: {v} }}; with {gn} = {g}(&{an}.v) {{ with {hn} = {h}[{gn}] {{ {wait}; {hn}.y() }} }} }};"
                ));
            }
            k @ 2..=4 => {
                let Some(th) = self.root_cap(CapK::Threads) else {
                    return;
                };
                let e = self.fresh("El");
                self.items
                    .push(format!("effect {e} {{ tail op get(p: &Int) -> Int; }}"));
                let (fields, ctor, fin, get, arg) = match k {
                    2 => (
                        String::new(),
                        String::new(),
                        format!(
                            "let {an} = {a} {{ v: 1 }}; with {gn} = {g}(&{an}.v) {{ par[th] i in 0..2 {{ {gn}.x(); () }} }}"
                        ),
                        "0".to_string(),
                        false,
                    ),
                    3 => (
                        "(r: &Int)".to_string(),
                        format!("(&{an}.v)"),
                        "par[th] i in 0..2 { let z = *self.r; () }".to_string(),
                        "0".to_string(),
                        false,
                    ),
                    _ => (
                        String::new(),
                        String::new(),
                        "()".to_string(),
                        "par[th] i in 0..2 { let z = *p; () }; 0".to_string(),
                        true,
                    ),
                };
                let c = self.fresh("Cl");
                self.items.push(format!(
                    "handler {c}[th: Threads]{fields} for {e} shared cross {{ tail get(p: &Int) {{ {get} }} finally {{ {fin} }} }}"
                ));
                let (cn, zl) = (self.fresh("c"), self.fresh("zl"));
                let arg = if arg {
                    format!("&{an}.v")
                } else {
                    format!("&{zl}")
                };
                out.push(format!(
                    "{{ let {an} = {a} {{ v: {v} }}; let {zl} = 0; with {cn} = {c}[{th}]{ctor} {{ {cn}.get({arg}) }} }};"
                ));
            }
            9 => {
                // `finally` resumes the body while another strand reads `*self.r`: a `par`
                // branch (decision 553), or a task of a `TExec` whose `with` is still open at the
                // `resume` (its body yielded) or ended before it (decision 617); the body writes
                // that storage after the perform, or only reads it.
                let Some(th) = self.root_cap(CapK::Threads) else {
                    return;
                };
                let (e, hp, zl) = (self.fresh("Ew"), self.fresh("Hw"), self.fresh("zl"));
                self.items
                    .push(format!("effect {e} {{ once op wait() -> Unit; }}"));
                self.need("TExec");
                let drain = "if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () }";
                let child = "ns.spawn(|| -> Unit { let z = *q; () })";
                let (caps, args, fin) = match self.rng.below(4) {
                    0 | 1 => (
                        "th: Threads",
                        th.to_string(),
                        format!(
                            "par[th] i in 0..2 {{ if i == 0 {{ {drain} }} else {{ let z = *self.r; () }} }}"
                        ),
                    ),
                    2 => (
                        "th: Threads, al: Alloc",
                        format!("{th}, {al}"),
                        format!(
                            "let q = self.r; with ns = TExec[th](slots[al]()) {{ ns.yield_now(); {child}; {drain} }}"
                        ),
                    ),
                    _ => (
                        "th: Threads, al: Alloc",
                        format!("{th}, {al}"),
                        format!(
                            "let q = self.r; with ns = TExec[th](slots[al]()) {{ {child} }}; {drain}"
                        ),
                    ),
                };
                self.items.push(format!(
                    "handler {hp}[{caps}](s: Slots[Unit, once], r: &Int) for {e} shared strict cross {{ once wait() cont k {{ slot_push_ready(self.s, k) }} finally {{ {fin}; slot_drop(self.s) }} }}"
                ));
                let after = if bad {
                    format!("{zl} = {v}")
                } else {
                    format!("let w = {zl}; ()")
                };
                out.push(format!(
                    "{{ let {zl} = 1; with {gn} = {hp}[{args}](slots[{al}](), &{zl}) {{ {gn}.wait(); {after} }}; {zl} }};"
                ));
            }
            k => {
                // Through a `copy` enum the body re-targets the field; the storage it borrowed
                // at the perform ends before the clause (after `resume`) or the op result reads
                // it, unless it outlives the `with`.
                let (en, y, gy) = (self.fresh("El"), self.fresh("Yl"), self.fresh("Gy"));
                let (e, z, bl, w, gn) = (
                    self.fresh("e"),
                    self.fresh("z"),
                    self.fresh("bl"),
                    self.fresh("w"),
                    self.fresh("g"),
                );
                let (bp, iv) = (self.fresh("Bp"), self.fresh("Iv"));
                self.items.push(format!(
                    "enum {en}: forget copy {{ {bp}(&Int), {iv}(Int) }}"
                ));
                let (op, clause, fields, args, read) = if k == 5 {
                    (
                        "once op y() -> Int;",
                        format!(
                            "once y() cont k {{ match *self.r {{ {bp}(p) => {{ let w = resume k(0); *p +% w }}, {iv}(n) => resume k(n) }} }}"
                        ),
                        String::new(),
                        String::new(),
                        "",
                    )
                } else {
                    (
                        "tail op y() -> &Int;",
                        format!(
                            "tail y() {{ match *self.r {{ {bp}(p) => p, {iv}(n) => self.z }} }}"
                        ),
                        ", z: &Int".to_string(),
                        format!(", &{an}.v"),
                        "*",
                    )
                };
                self.items.push(format!("effect {y} {{ {op} }}"));
                // The `once` clause adds to what `resume` returns: its frames need Δ_inst's `Alloc`.
                let (caps, open, close) = if k == 5 {
                    self.need("FrameA");
                    let fa = self.fresh("fa");
                    (
                        "[fa: Alloc]",
                        format!("with {fa} = FrameA(array_repeat(0u8, 65536), 0usize) {{ "),
                        format!("[{fa}]"),
                    )
                } else {
                    ("", String::new(), String::new())
                };
                self.items.push(format!(
                    "handler {gy}{caps}(r: &{en}{fields}) for {y} shared {{ {clause} }}"
                ));
                let use_it = format!("{e} = {bp}(&{bl}); let {z} = {gn}.y(); {e} = {iv}(0);");
                let body = if bad {
                    format!("let {w} = {{ let {bl} = {v}; {use_it} {z} }}; {read}{w}")
                } else {
                    format!("{use_it} {read}{z}")
                };
                let before = if bad {
                    String::new()
                } else {
                    format!("let {bl} = {v}; ")
                };
                let shut = if open.is_empty() { "" } else { " }" };
                out.push(format!(
                    "{{ let {an} = {a} {{ v: 0 }}; let {e} = {iv}(0); {before}{open}with {gn} = {gy}{close}(&{e}{args}) {{ {body} }}{shut} }};"
                ));
            }
        }
    }

    /// A suspending clause holds a borrow of its own state (`&self.n`, `&mut self.n`) or of a
    /// Δ_inst capability's (`e.peek()`) across `resume` or `cancel`, while the
    /// resumed body, or the cleanup `cancel` unwinds (a `finally` or `on_abort`), enters that
    /// instance (decision 146). Reading before `resume`/`cancel` and a `shared` instance's `&`
    /// borrow (Mode) are the neighbours.
    fn loan_resume(&mut self, out: &mut Vec<String>) {
        self.need("Xe");
        let shared = self.chance(0.3);
        let own = self.chance(0.4);
        // A `shared` receiver's clause borrows no `mut` field (R-SharedState clause 8), and
        // `Rl` lends only `&` of a field no clause writes (R-HandOut clause 8).
        let mutb = own && !shared && self.chance(0.5);
        let end = if self.chance(0.5) {
            "resume k(())"
        } else {
            "cancel k"
        };
        let (hn, gn, fnn) = (self.fresh("h"), self.fresh("g"), self.fresh("f"));
        // A `shared` `HPb` lends `z`, which it does not declare `mut` (R-SharedState clause 8).
        let (borrow, eff) = if own {
            let b = match (mutb, shared) {
                (true, _) => "&mut self.n",
                (false, true) => "&self.z",
                (false, false) => "&self.n",
            };
            (b, "Pb")
        } else {
            ("e.peek()", "Rl")
        };
        let cl = match self.rng.below(4) {
            0 => format!("let p = {borrow}; let v = *p; {end}; ()"),
            1 if mutb => format!("let p = {borrow}; {end}; *p = 7; ()"),
            _ => format!("let p = {borrow}; {end}; let v = *p; ()"),
        };
        let v = self.simple_int().code;
        // The clause runs code after `resume`: its frames need Δ_inst's `Alloc` (R-FrameAlloc).
        self.need("FrameA");
        let fa = self.fresh("fa");
        let (park, open, close) = if own {
            self.need("Pb");
            let h = self.fresh("HPb");
            let sh = if shared { " shared" } else { "" };
            self.items.push(format!(
                "handler {h}[fa: Alloc](mut n: Int, z: Int) for Pb{sh} {{ once park() cont k {{ {cl} }} tail bump() {{ self.n = self.n +% 1 }} }}"
            ));
            (
                hn.clone(),
                format!(
                    "with {fa} = FrameA(array_repeat(0u8, 65536), 0usize) {{ with {hn} = {h}[{fa}]({v}, 0) {{ "
                ),
                " } }",
            )
        } else {
            self.need("Park");
            let hh = if shared { "HRls" } else { "HRl" };
            self.need(hh);
            let gr = self.fresh("GRs");
            self.items.push(format!(
                "handler {gr}[e: Rl, fa: Alloc] for Park {{ once park() cont k {{ {cl} }} }}"
            ));
            (
                gn.clone(),
                format!(
                    "with {hn} = {hh}({v}, 0) {{ with {fa} = FrameA(array_repeat(0u8, 65536), 0usize) {{ with {gn} = {gr}[{hn}, {fa}] {{ "
                ),
                " } } }",
            )
        };
        let inner = match self.rng.below(3) {
            0 => {
                let fin = self.fresh("FinR");
                self.items.push(format!(
                    "handler {fin}[e: {eff}] for Xe {{ tail x() {{ () }} finally {{ e.bump() }} }}"
                ));
                format!("with {fnn} = {fin}[{hn}] {{ {park}.park(); {hn}.bump() }}")
            }
            1 => format!("{{ {park}.park(); () }} on_abort {{ {hn}.bump() }}; {hn}.bump()"),
            _ => format!("{park}.park(); {hn}.bump()"),
        };
        let g = self.guard();
        out.push(format!("{open}{inner}{close}{g};"));
    }

    /// Glue its destroyer cannot see, beside what it may meet (R-Unseen; decisions 2340, 2341,
    /// 2420, 2421, 2620, 2621). The glue suspends on a handler it installs (`DML` on
    /// `LocalExecutor`, `DNow` on a user `once` handler) or does not (`DQg`); glue that moved the
    /// task in place (`DM`, `DMW`) went with that move (decision 13640), and glue reaching an
    /// executor takes it as a capability its destroyer supplies, which no type parameter does.
    /// It runs at a type parameter (a generic function, one handing its `T` on to another, a
    /// generic handler's clause, a canonical handler's clause through a concrete or generic
    /// declaration), or at the answer type of a clause that destroys the `with`'s value and
    /// halts. Beside it: an `Rc` read after it, or nothing. The pending same-thread children it
    /// once met (receiver-loan beside a live borrow, control conformance alone) are retired with
    /// deferral (decision 13271).
    fn unseen_glue(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let s = self.rng.pick(&["DML", "DNow", "DQg"]);
        self.need(s);
        let lit = format!("{s} {{}}");
        // The answer route halts inside its clause: what it meets lives in the clause.
        if self.chance(0.15)
            && let Some(pr) = self.cap(CapK::Process)
        {
            self.need("PA");
            let (h, hv) = (self.fresh("DA"), self.fresh("ha"));
            let body = match self.rng.below(2) {
                0 => "let c = rc[al](1); destroy r; let v = *c; destroy c;",
                _ => "destroy r;",
            };
            self.items.push(format!(
                "handler {h}[pr: Process, al: Alloc] for PA {{ linear a() cont k {{ let r = resume k(()); {body} pr.abort() }} }}"
            ));
            let d = self.fresh("dv");
            let with_caps = format!("[{pr}, {al}]");
            let g = self.guard();
            let code = format!(
                "{{ let {d} = with {hv} = {h}{with_caps} {{ {hv}.a(); {lit} }}; destroy {d}; 0 }}{g}"
            );
            self.let_val(out, Ty::Int, Val::int(code), 0.0);
            return;
        }
        let run = match self.rng.below(4) {
            0 => {
                let f = self.fresh("gk");
                self.items
                    .push(format!("fn {f}<T>(x: T) -> Unit {{ destroy x }}"));
                format!("{f}<{s}>({lit});")
            }
            1 => {
                let (f, f2) = (self.fresh("gk"), self.fresh("gkn"));
                self.items
                    .push(format!("fn {f}<T>(x: T) -> Unit {{ destroy x }}"));
                self.items
                    .push(format!("fn {f2}<T>(x: T) -> Unit {{ {f}<T>(x) }}"));
                format!("{f2}<{s}>({lit});")
            }
            2 => {
                self.need("DropIt");
                let c = self.fresh("cdi");
                format!("with {c} = DropIt<{s}> {{ {c}.consume({lit}) }};")
            }
            _ => {
                // A canonical declaration hands the glue to a clause destroying a `T`, under
                // a written `drops {}` bound or none, at the glue's type or inside a holder
                // `P<U>` whose `U` the declaration cannot see (decisions 2620, 2621).
                let (e, h, c) = (self.fresh("Cns"), self.fresh("Dci"), self.fresh("cci"));
                let bound = if self.chance(0.5) { ": drops {}" } else { "" };
                self.items.push(format!(
                    "effect {e}<X> {{ tail op consume(x: X) -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}<T{bound}> for {e}<T> {{ tail consume(x: T) {{ destroy x }} }}"
                ));
                if self.chance(0.5) {
                    self.items.push(format!("canon {e}<{s}> = {h}<{s}>;"));
                    format!("with {c} = canon {e}<{s}> {{ {c}.consume({lit}) }};")
                } else {
                    let p = self.fresh("Pci");
                    let forget = if self.chance(0.3) { ": forget" } else { "" };
                    self.items
                        .push(format!("struct {p}<U>: destruct {{ u: U }}"));
                    self.items
                        .push(format!("canon<U{forget}> {e}<{p}<U>> = {h}<{p}<U>>;"));
                    format!(
                        "with {c} = canon {e}<{p}<{s}>> {{ {c}.consume({p}<{s}> {{ u: {lit} }}) }};"
                    )
                }
            }
        };
        let g = self.guard();
        match self.rng.below(2) {
            0 => {
                let Some(rc) = self.hole_rc(out) else {
                    return;
                };
                out.push(format!("{{ {run} }}{g};"));
                self.bind_int(out, "x", format!("*{rc}"));
            }
            _ => out.push(format!("{{ {run} }}{g};")),
        }
    }

    /// A field binder's value destroyed in a function generic over the reflected type (decision
    /// 5412): directly, by a generic callee, or by a canonical clause resolved at `P<f>`. The
    /// field's glue performs an effect the function's `drops` bound supplies (the neighbour) or
    /// not (the hole: R-TypeBound at the call, `violation[ambient]` unchecked), or nothing.
    fn field_binder_glue(&mut self, out: &mut Vec<String>) {
        let (e, h, d, s, m, md) = (
            self.fresh("Efb"),
            self.fresh("Hfb"),
            self.fresh("Dfb"),
            self.fresh("Sfb"),
            self.fresh("Mfb"),
            self.fresh("MDfb"),
        );
        let (eat, pq) = (self.fresh("eatfb"), self.fresh("pq"));
        self.items
            .push(format!("effect {e} {{ tail op ping(x: Int) -> Unit; }}"));
        self.items.push(format!(
            "handler {h} for {e} {{ tail ping(x: Int) {{ event(\"fb\") }} }}"
        ));
        self.items
            .push(format!("effect {m}<Self_> {{ tail op mk() -> Self_; }}"));
        let glue = if self.chance(0.3) {
            "drop { event(\"d\") }".to_string()
        } else {
            format!("drop[q: {e}] {{ q.ping(self.x) }}")
        };
        self.items
            .push(format!("struct {d}: destruct {{ x: Int }} {glue}"));
        self.items.push(format!(
            "handler {md} for {m}<{d}> {{ tail mk() {{ {d} {{ x: 1 }} }} }}"
        ));
        self.items.push(format!("canon {m}<{d}> = {md};"));
        self.items
            .push(format!("struct {s}: destruct {{ d: {d} }}"));
        let shape = self.rng.below(3);
        let body = match shape {
            0 => "destroy c;".to_string(),
            1 => {
                let kill = self.fresh("killfb");
                self.items
                    .push(format!("fn {kill}<X>(x: X) -> Unit {{ destroy x }}"));
                format!("{kill}<f>(c);")
            }
            _ => {
                let (c, k, p) = (self.fresh("Cfb"), self.fresh("Kfb"), self.fresh("Pfb"));
                self.items.push(format!(
                    "effect {c}<Self_> {{ tail op consume(x: Self_) -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {k}<T> for {c}<T> {{ tail consume(x: T) {{ destroy x }} }}"
                ));
                self.items
                    .push(format!("struct {p}<U>: destruct {{ u: U }}"));
                self.items
                    .push(format!("canon<U> {c}<{p}<U>> = {k}<{p}<U>>;"));
                format!("with k = canon {c}<{p}<f>> {{ k.consume({p}<f> {{ u: c }}) }};")
            }
        };
        // A canonical clause's row capability is not the bound's `q` (a precision gap): the
        // canonical shape's neighbour is the quiet glue.
        let (bound, caps, args) = if shape < 2 && self.chance(0.5) {
            (" drops {q}", format!("[q: {e}]"), format!("[{pq}]"))
        } else {
            ("", String::new(), String::new())
        };
        self.items.push(format!(
            "fn {eat}<T: reflect struct({m}){bound}>{caps}() -> Int {{ comptime for f in fields<T>() {{ let c = with h = canon {m}<f> {{ h.mk() }}; {body} }}; 0 }}"
        ));
        let code = format!("with {pq} = {h} {{ {eat}<{s}>{args}() }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A canonical clause destroys its argument with the trait row's `Free` (decision 2701):
    /// the argument's glue frees a box in `heap` (a `Box[heap]` field), or in its home at a
    /// declaration over `G[_]`, which no `Free` the declaration can name serves; or it frees
    /// nothing and writes an event (the neighbour). Installed concretely or through a generic
    /// function bounded `canon(E)`, with an arena's `free` (no `Free` serves the box: the
    /// ambient monitor) or the heap's `Alloc` (clean).
    fn canon_row_free(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, h, g, v) = (
            self.fresh("Crf"),
            self.fresh("Drf"),
            self.fresh("Grf"),
            self.fresh("Vrf"),
        );
        self.items.push(format!(
            "effect {e}<X> {{ tail op consume(x: X) -> Unit row {{ Free }}; }}"
        ));
        let bound = if self.chance(0.3) { ": drops {fr}" } else { "" };
        self.items.push(format!(
            "handler {h}<T{bound}>[fr: Free] for {e}<T> {{ tail consume(x: T) {{ destroy x }} }}"
        ));
        self.items.push(format!("struct {v}: forget {{ x: Int }}"));
        let n = self.simple_int().code;
        let lit = match self.rng.below(3) {
            0 => {
                self.items
                    .push(format!("struct {g}: destruct {{ b: Box[heap] {v} }}"));
                self.items.push(format!("canon {e}<{g}> = {h}<{g}>;"));
                format!("{g} {{ b: new[{al}] {v} {{ x: {n} }} }}")
            }
            1 => {
                self.items
                    .push(format!("struct {g}: destruct {{ b: Box[home] {v} }}"));
                self.items.push(format!("canon {e}<{g}[_]> = {h}<{g}[_]>;"));
                format!("{g} {{ b: new[{al}] {v} {{ x: {n} }} }}")
            }
            _ => {
                self.items.push(format!(
                    "struct {g}: destruct {{ x: Int }} drop {{ event(\"g\") }}"
                ));
                self.items.push(format!("canon {e}<{g}> = {h}<{g}>;"));
                format!("{g} {{ x: {n} }}")
            }
        };
        let (gv, a, c) = (self.fresh("gv"), self.fresh("ar"), self.fresh("crf"));
        let call = |fr: &str, items: &mut Vec<String>, f: Option<String>| match f {
            Some(f) => {
                items.push(format!(
                    "fn {f}<T: canon({e})>[fr: Free](t: T) -> Unit {{ with c = canon {e}<T>[fr] {{ c.consume(t) }} }}"
                ));
                format!("{f}<{g}>[{fr}]({gv})")
            }
            None => format!("with {c} = canon {e}<{g}>[{fr}] {{ {c}.consume({gv}) }}"),
        };
        let f = self.chance(0.4).then(|| self.fresh("grf"));
        let code = if self.chance(0.6) {
            let run = call(&format!("{a}.free"), &mut self.items, f);
            format!(
                "{{ let {gv} = {lit}; let {a} = arena[{al}](); with {a} {{ {run} }}; destroy {a}; 0 }}"
            )
        } else {
            let run = call(&al, &mut self.items, f);
            format!("{{ let {gv} = {lit}; {run}; 0 }}")
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A glue capability parameter served by a capability of an effect that is not its own
    /// (decisions 2822, 2823): `q: P` by an `A` with `effect A : P` (served, at a destroy
    /// site, under `destroy[h]`, through a `drops`-bounded helper or a generic glue instance:
    /// accepted everywhere now, the last two R-DropRow before); `m: Mk[heap]` or `m: Mk` by a
    /// `Mk` handler, whose ops name `_`, so its capability carries a region the run time does
    /// not record (the named one is R-DropRow, `violation[ambient]` unchecked); `f: Free[heap]`
    /// or `f: Free` by an `F2[heap]` with `effect F2 : Free` (likewise).
    fn glue_carried_region(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (g, n) = (self.fresh("Gcr"), self.simple_int().code);
        let lit = format!("{g} {{ n: {n} }}");
        let code = match self.rng.below(3) {
            0 => {
                let (p, a, ha) = (self.fresh("Pcr"), self.fresh("Acr"), self.fresh("HAcr"));
                self.items
                    .push(format!("effect {p} {{ tail op p() -> Unit; }}"));
                self.items
                    .push(format!("effect {a} : {p} {{ tail op a() -> Unit; }}"));
                self.items.push(format!(
                    "handler {ha} for {a} {{ tail p() {{ event(\"{p}\") }} tail a() {{ () }} }}"
                ));
                self.items.push(format!(
                    "struct {g}: destruct {{ n: Int }} drop[q: {p}] {{ q.p() }}"
                ));
                let h = self.fresh("hcr");
                let run = match self.rng.below(4) {
                    0 => format!("let gv = {lit}; destroy gv"),
                    1 => format!("let gv = {lit}; destroy[{h}] gv"),
                    2 => {
                        let k = self.fresh("kcr");
                        let bound = if self.chance(0.8) { ": drops {x}" } else { "" };
                        self.items.push(format!(
                            "fn {k}<T{bound}>[x: {a}](t: T) -> Unit {{ destroy t }}"
                        ));
                        format!("{k}<{g}>[{h}]({lit})")
                    }
                    _ => {
                        let w = self.fresh("Wcr");
                        self.items.push(format!(
                            "struct {w}<T>: destruct {{ t: T }} drop[x: {a}] {{ let t = self.t; destroy t }}"
                        ));
                        format!("let w = {w}<{g}> {{ t: {lit} }}; destroy w")
                    }
                };
                format!("{{ with {h} = {ha} {{ {run} }}; 0 }}")
            }
            1 => {
                let (i, mk, hm) = (self.fresh("Icr"), self.fresh("Mkcr"), self.fresh("HMcr"));
                self.items.push(format!("struct {i}: forget {{ n: Int }}"));
                self.items
                    .push(format!("effect {mk} {{ tail op mk() -> Box[_] {i}; }}"));
                self.items.push(format!(
                    "handler {hm}[a: Alloc] for {mk} region a {{ tail mk() {{ new[a] {i} {{ n: 1 }} }} }}"
                ));
                let region = if self.chance(0.5) { "[heap]" } else { "" };
                self.items.push(format!(
                    "struct {g}: destruct {{ n: Int }} drop[m: {mk}{region}] {{ event(\"{g}\") }}"
                ));
                let m = self.fresh("mcr");
                format!("{{ let gv = {lit}; with {m} = {hm}[{al}] {{ destroy gv }}; 0 }}")
            }
            _ => {
                let Some(fr) = self.cap(CapK::Free) else {
                    return;
                };
                let (f2, h2, k) = (self.fresh("F2cr"), self.fresh("H2cr"), self.fresh("kcr"));
                self.items
                    .push(format!("effect {f2} : Free {{ tail op note() -> Unit; }}"));
                self.items.push(format!(
                    "handler {h2}[up: Free] for {f2} region up {{ tail free(p: Mem[_]) {{ event(\"{h2}\"); up.free(p) }} tail note() {{ () }} }}"
                ));
                let (region, xr) = match self.rng.below(3) {
                    0 => ("[heap]", "[heap]"),
                    1 => ("", "[heap]"),
                    _ => ("", ""),
                };
                self.items.push(format!(
                    "struct {g}: destruct {{ n: Int }} drop[f: Free{region}] {{ event(\"{g}\") }}"
                ));
                self.items.push(format!(
                    "fn {k}[x: {f2}{xr}](g: {g}) -> Unit {{ destroy g }}"
                ));
                let x = self.fresh("xcr");
                format!("{{ let gv = {lit}; with {x} = {h2}[{fr}] {{ {k}[{x}](gv) }}; 0 }}")
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A canonical clause allocates its result with the trait row's `Alloc` (decision 2800):
    /// a box of the declaration's `Box[_]`, installed at a written `Box[heap]` or `Box[ar]`, or
    /// an `Int` (the neighbour), concretely or through a generic function bounded `canon(E)`,
    /// with an arena's `alloc` (read after `destroy ar` or before it) or the heap's `Alloc`.
    /// The boxed handler is region-bound: resolution binds its `_` to the region its row's
    /// `Alloc` serves (R-Canon clause 8, decision 4451), so an installation whose box is in
    /// another region is R-Canon, and one in the served region is accepted, its box freed in
    /// that region (native code freed an arena's box on the heap until decision 8886).
    fn canon_row_alloc(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, h, v) = (self.fresh("Cra"), self.fresh("Dra"), self.fresh("Vra"));
        // A `tail` clause's `new` would need a `tail` `alloc`, which the trait bound does not
        // give (R-Canon clause 3).
        let boxed = self.chance(0.7);
        let kind = if boxed {
            "fallible"
        } else {
            self.rng.pick(&["tail", "fallible"])
        };
        self.items.push(format!(
            "effect {e}<X> {{ {kind} op mk(n: Int) -> X row {{ Alloc }}; }}"
        ));
        self.items.push(format!("struct {v}: forget {{ x: Int }}"));
        if boxed {
            self.items.push(format!(
                "handler {h}[al: Alloc] for {e}<Box[_] {v}> {{ {kind} mk(n: Int) {{ new[al] {v} {{ x: n }} }} }}"
            ));
            self.items.push(format!("canon {e}<Box[_] {v}> = {h};"));
        } else {
            self.items.push(format!(
                "handler {h}[al: Alloc] for {e}<Int> {{ {kind} mk(n: Int) {{ n }} }}"
            ));
            self.items.push(format!("canon {e}<Int> = {h};"));
        }
        let (p, a, c) = (self.fresh("pra"), self.fresh("ar"), self.fresh("cra"));
        let n = self.simple_int().code;
        let in_arena = self.chance(0.7);
        let t = match (boxed, in_arena && self.chance(0.3)) {
            (false, _) => "Int".to_string(),
            (true, true) => format!("Box[{a}] {v}"),
            (true, false) => format!("Box[heap] {v}"),
        };
        let alloc = if in_arena {
            format!("{a}.alloc")
        } else {
            al.clone()
        };
        let run = if self.chance(0.4) {
            let f = self.fresh("gra");
            self.items.push(format!(
                "fn {f}<T: canon({e})>[al: Alloc](n: Int) -> T {{ with c = canon {e}<T>[al] {{ c.mk(n) }} }}"
            ));
            format!("{f}<{t}>[{alloc}]({n})")
        } else {
            format!("with {c} = canon {e}<{t}>[{alloc}] {{ {c}.mk({n}) }}")
        };
        let (read, done) = if boxed {
            (format!("let x = {p}.x;"), format!("destroy {p};"))
        } else {
            (format!("let x = {p};"), String::new())
        };
        let code = if in_arena {
            let body = if self.chance(0.5) {
                format!("destroy {a}; {read} {done}")
            } else {
                format!("{read} {done} destroy {a};")
            };
            format!("{{ let {a} = arena[{al}](); let {p} = with {a} {{ {run} }}; {body} x }}")
        } else {
            format!("{{ let {p} = {run}; {read} {done} x }}")
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A canonical handler takes its trait row's `Gq` at the default `Gq<Int>` (written or not)
    /// or at `Gq<Bool>`, beside another at the default or alone, installed concretely or through
    /// a generic function bounded `canon(E)` with a `Gq<Int>` handler: an installation supplies
    /// the row at its defaults, so the `Gq<Bool>` declarations are R-Canon at the `canon`;
    /// before decision 3948 they ran the `Gq<Int>` instance as a `Bool` (ill-formed).
    fn canon_row_cap_args(&mut self, out: &mut Vec<String>) {
        let (g, e, k) = (self.fresh("Gq"), self.fresh("Cq"), self.fresh("Kq"));
        let (h, gi) = (self.fresh("Dq"), self.fresh("Giq"));
        self.items
            .push(format!("effect {g}<T = Int> {{ tail op get() -> T; }}"));
        self.items.push(format!(
            "effect {e}<Self_> {{ tail op show(x: &Self_) -> Int row {{ {g} }}; }}"
        ));
        self.items
            .push(format!("struct {k}: forget copy {{ k: Int }}"));
        let (cap, use_b) = match self.rng.below(3) {
            0 => (g.clone(), "b.get()"),
            1 => (format!("{g}<Int>"), "b.get()"),
            _ => (format!("{g}<Bool>"), "if b.get() { 1 } else { 2 }"),
        };
        let (caps, body) = if self.chance(0.4) {
            (
                format!("a: {g}, b: {cap}"),
                format!("let y = a.get(); {use_b}"),
            )
        } else {
            (format!("b: {cap}"), use_b.to_string())
        };
        self.items.push(format!(
            "handler {h}[{caps}] for {e}<{k}> {{ tail show(x: &{k}) {{ {body} }} }}"
        ));
        self.items.push(format!("canon {e}<{k}> = {h};"));
        self.items.push(format!(
            "handler {gi}(v: Int) for {g} {{ tail get() {{ self.v }} }}"
        ));
        let (x, gv, c) = (self.fresh("xq"), self.fresh("gq"), self.fresh("cq"));
        let n = self.simple_int().code;
        let run = if self.chance(0.4) {
            let f = self.fresh("fq");
            self.items.push(format!(
                "fn {f}<T: canon({e})>[g: {g}](x: &T) -> Int {{ with c = canon {e}<T>[g] {{ c.show(x) }} }}"
            ));
            format!("{f}<{k}>[{gv}](&{x})")
        } else {
            format!("with {c} = canon {e}<{k}>[{gv}] {{ {c}.show(&{x}) }}")
        };
        let code = format!("{{ let {x} = {k} {{ k: 1 }}; with {gv} = {gi}({n}) {{ {run} }} }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A canonical handler of `Sw<P<Ref[ρ1] R, Ref[ρ2] R>>` whose clause swaps the two refs or
    /// only reads one, installed at a pair of refs into two arenas, the inner released before
    /// the outer ref is read: the handled type naming `_` twice (R-Canon clause 8, decision
    /// 4371; region-liveness when it swaps), a declaration parameter bound at both places
    /// (`canon<T> Sw<P<O<T>, O<T>>>`, clause 5, decision 4372), or the neighbours: two region
    /// parameters of the handler, which cannot swap, and a clause that only reads.
    fn canon_handled_regions(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, r) = (self.fresh("Swh"), self.fresh("Rh"));
        let (p, h) = (self.fresh("Ph"), self.fresh("Hh"));
        self.items.push(format!(
            "effect {e}<Self_> {{ tail op sw(__self: &mut Self_) -> Unit row {{}}; }}"
        ));
        self.items.push(format!("struct {r}: forget {{ n: Int }}"));
        self.items
            .push(format!("struct {p}<A, B>: forget {{ a: A, b: B }}"));
        let swap = self.chance(0.6);
        let (a1, a2) = (self.fresh("a1h"), self.fresh("a2h"));
        let (x, v) = (self.fresh("xh"), self.fresh("vh"));
        let new = |a: &str, n: i64| format!("alloc_ref({a}, {r} {{ n: {n} }})");
        let (ty, lit, take) = if self.rng.below(3) < 2 {
            let handled = match self.chance(0.5) {
                true => format!("{p}<Ref[_] {r}, Ref[_] {r}>"),
                false => format!("{p}<Ref[s] {r}, Ref[t] {r}>"),
            };
            let tps = if handled.contains("[s]") {
                "<s: region, t: region>"
            } else {
                ""
            };
            let body = match swap {
                true => "let t = __self.a; __self.a = __self.b; __self.b = t; ()",
                false => "let t = __self.a; ()",
            };
            self.items.push(format!(
                "handler {h}{tps} for {e}<{handled}> {{ tail sw(__self: &mut {handled}) {{ {body} }} }}"
            ));
            self.items
                .push(format!("canon {e}<{p}<Ref[_] {r}, Ref[_] {r}>> = {h};"));
            let ty = format!("{p}<Ref[{a1}] {r}, Ref[{a2}] {r}>");
            let lit = format!("{ty} {{ a: {}, b: {} }}", new(&a1, 1), new(&a2, 2));
            (ty, lit, format!("replace(&mut {x}.a, {})", new(&a1, 3)))
        } else {
            let o = self.fresh("Oh");
            self.items
                .push(format!("enum {o}<T: forget owned>: forget {{ S(T), N }}"));
            let handled = format!("{p}<{o}<T>, {o}<T>>");
            let body = match swap {
                true => {
                    "let y = replace(&mut __self.a, N<T>); let z = replace(&mut __self.b, y); let w = replace(&mut __self.a, z); destroy w; ()"
                }
                false => "()",
            };
            self.items.push(format!(
                "handler {h}<T: forget owned> for {e}<{handled}> {{ tail sw(__self: &mut {handled}) {{ {body} }} }}"
            ));
            self.items
                .push(format!("canon<T: forget owned> {e}<{handled}> = {h}<T>;"));
            let ty = format!("{p}<{o}<Ref[{a1}] {r}>, {o}<Ref[{a2}] {r}>>");
            let lit = format!(
                "{ty} {{ a: S<Ref[{a1}] {r}>({}), b: S<Ref[{a2}] {r}>({}) }}",
                new(&a1, 1),
                new(&a2, 2)
            );
            let take = format!(
                "match replace(&mut {x}.a, N<Ref[{a1}] {r}>) {{ S(q) => q, N => {} }}",
                new(&a1, 3)
            );
            (ty, lit, take)
        };
        let c = self.fresh("ch");
        let code = format!(
            "{{ let {a1} = arena[{al}](); let {v} = {{ let {a2} = arena[{al}](); let {x} = {lit}; with {c} = canon {e}<{ty}> {{ {c}.sw(&mut {x}) }}; let q = {take}; destroy {a2}; q }}; let n = {v}.n; destroy {a1}; n }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A handler taking two `Alloc` capabilities, whose clause allocates its `Box[_]` result
    /// with the second (or the first), installed with the context's `Alloc` and an arena's
    /// `alloc` (two regions: R-Home at the `with`, decision 2902; read after `destroy ar`,
    /// region-liveness) or with two capabilities of one region (the neighbours: the heap's
    /// twice, read after `destroy ar`, or the arena's twice, read before it).
    fn handler_two_caps(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (v, e, h) = (self.fresh("V2c"), self.fresh("Mk2c"), self.fresh("H2c"));
        let which = if self.chance(0.75) { "a2" } else { "a1" };
        self.items.push(format!("struct {v}: forget {{ x: Int }}"));
        self.items
            .push(format!("effect {e} {{ tail op mk() -> Box[_] {v}; }}"));
        self.items.push(format!(
            "handler {h}[a1: Alloc, a2: Alloc] for {e} {{ tail mk() {{ new[{which}] {v} {{ x: 5 }} }} }}"
        ));
        let (a, p, c) = (self.fresh("ar"), self.fresh("p2c"), self.fresh("h2c"));
        let ar = format!("{a}.alloc");
        let (a1, a2, after) = match self.rng.below(4) {
            0 | 1 => (al.clone(), ar, true),
            2 => (al.clone(), al.clone(), true),
            _ => (ar.clone(), ar, false),
        };
        let mk = format!("with {c} = {h}[{a1}, {a2}] {{ {c}.mk() }}");
        let code = if after {
            format!(
                "{{ let {a} = arena[{al}](); let {p} = with {a} {{ {mk} }}; destroy {a}; let n = {p}.x; destroy {p}; n }}"
            )
        } else {
            format!(
                "{{ let {a} = arena[{al}](); let n = with {a} {{ let {p} = {mk}; let n = {p}.x; destroy {p}; n }}; destroy {a}; n }}"
            )
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Drop glue with two capability parameters naming no region, `m: Mk` (whose `Box[_]`
    /// result the glue destroys) and `f: Free`, which both serve the glue's `_`: destroyed
    /// where `Mk` serves the context's region and `Free` an arena's (R-Home at the destroy,
    /// decision 2903; ambient), or `Mk` the arena's and `Free` the context's; the neighbours
    /// resolve both to one region (the `Free` in scope, or the arena's for both).
    fn glue_cap_regions(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(fr)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        let (i, e, hm, tg, g) = (
            self.fresh("Igr"),
            self.fresh("Mkgr"),
            self.fresh("HMgr"),
            self.fresh("Tggr"),
            self.fresh("Ggr"),
        );
        self.items.push(format!("struct {i}: forget {{ n: Int }}"));
        self.items
            .push(format!("effect {e} {{ tail op mk() -> Box[_] {i}; }}"));
        self.items.push(format!(
            "handler {hm}[a: Alloc] for {e} region a {{ tail mk() {{ new[a] {i} {{ n: 1 }} }} }}"
        ));
        self.items.push(format!(
            "handler {tg}[up: Free] for Free region up {{ tail free(p: Mem[_]) {{ event(\"{tg}\"); up.free(p) }} }}"
        ));
        self.items.push(format!(
            "struct {g}: destruct {{ n: Int }} drop[m: {e}, f: Free] {{ let b = m.mk(); destroy[f] b }}"
        ));
        let (a, m, t) = (self.fresh("ar"), self.fresh("mgr"), self.fresh("tgr"));
        let fr = self.chance(0.5).then_some(fr);
        let (mk, free) = match self.rng.below(6) {
            0..=2 => (al.clone(), Some(format!("{a}.free"))),
            3 => (format!("{a}.alloc"), fr),
            4 => (al.clone(), fr),
            _ => (format!("{a}.alloc"), Some(format!("{a}.free"))),
        };
        let n = self.simple_int().code;
        let kill = format!("let gv = {g} {{ n: {n} }}; destroy gv");
        let kill = match free {
            Some(f) => format!("with {t} = {tg}[{f}] {{ {kill} }}"),
            None => kill,
        };
        out.push(format!(
            "{{ let {a} = arena[{al}](); with {a} {{ with {m} = {hm}[{mk}] {{ {kill} }} }}; destroy {a} }};"
        ));
    }

    /// An owned struct holding an `Arena` or `Pool` owner field and a `Box[home]` allocated
    /// in its region, the owner declared before the box (the fields are destroyed in
    /// declaration order after the glue's body: the owner's release frees the box's region
    /// first; R-Owner at the field, decision 2904; region-liveness) or after it (the
    /// neighbour), with no glue, a glue that only logs, one that releases the owner field
    /// (R-Owner at the glue body whatever the order) or one that destroys the box first.
    fn owner_field_order(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, w) = (self.fresh("Pfo"), self.fresh("Wfo"));
        let (own, make) = if self.chance(0.5) {
            ("Arena", "arena")
        } else {
            ("Pool", "pool")
        };
        let fields = if self.chance(0.5) {
            format!("o: {own}, b: Box[home] {p}")
        } else {
            format!("b: Box[home] {p}, o: {own}")
        };
        let glue = match self.rng.below(5) {
            0 | 1 => String::new(),
            2 => format!(" drop {{ event(\"{w}\") }}"),
            3 => " drop { let o = self.o; destroy o }".to_string(),
            _ => format!(" drop {{ let b = self.b; destroy b; event(\"{w}\") }}"),
        };
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        self.items
            .push(format!("struct {w}: destruct {{ {fields} }}{glue}"));
        let (o, b, wv) = (self.fresh("ofo"), self.fresh("bfo"), self.fresh("wfo"));
        let v = self.simple_int().code;
        out.push(format!(
            "{{ let {o} = {make}[{al}](); let {b} = with {o} {{ new[{o}.alloc] {p} {{ x: {v} }} }}; let {wv} = {w} {{ b: {b}, o: {o} }}; destroy {wv} }};"
        ));
    }

    /// `with s { … }` of an owned struct holding an `Arena` or `Pool` owner field and a
    /// `Box[home]`: the struct binds its home (R-Home clause 15) but is no owner, so the
    /// activation is W-Name, bound under its own name or under the moved owner's (decision 6650,
    /// R-activate-owned-struct, -shadow; accepted before, the run ended ill-formed). The
    /// neighbours activate the owner before the move, or the owner field's binder of a `match`
    /// taking the struct apart (A-activate-owner-before-owned-struct, -owned-struct-taken-apart).
    fn activate_owned_struct(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, w) = (self.fresh("Pas"), self.fresh("Was"));
        let (own, make) = if self.chance(0.5) {
            ("Arena", "arena")
        } else {
            ("Pool", "pool")
        };
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        self.items.push(format!(
            "struct {w}: destruct {{ b: Box[home] {p}, o: {own} }}"
        ));
        let [o, b, wv, b2, o2] = ["oas", "bas", "was", "bas", "oas"].map(|s| self.fresh(s));
        let v = self.simple_int().code;
        let made = format!(
            "let {o} = {make}[{al}](); let {b} = with {o} {{ new[{o}.alloc] {p} {{ x: {v} }} }};"
        );
        let lit = format!("{w} {{ b: {b}, o: {o} }}");
        out.push(match self.rng.below(4) {
            0 => format!("{{ {made} let {wv} = {lit}; with {wv} {{ () }}; destroy {wv} }};"),
            1 => format!("{{ {made} let {o} = {lit}; with {o} {{ () }}; destroy {o} }};"),
            2 => format!("{{ {made} with {o} {{ () }}; let {wv} = {lit}; destroy {wv} }};"),
            _ => format!(
                "{{ {made} let {wv} = {lit}; match {wv} {{ {w}({b2}, {o2}) => {{ with {o2} {{ destroy[{o2}.free] {b2} }}; destroy {o2} }} }} }};"
            ),
        });
    }

    /// A struct owning its home (R-Home clause 15), taken by value: the function reads a node
    /// through a `Ref` it took out first, after the struct or the `Option` holding it is gone
    /// (`region-liveness`, hole 16801: the parameter bound no region), or the struct first goes
    /// through a generic call, a wrapper or an array (R-Escape clause 15, decision 16800). The
    /// neighbours read before the end. Or a borrow of the function's local is stored into the home
    /// of the struct in an `Option` parameter and read by the caller (`borrow-liveness`, hole
    /// 16806), or on one path of a branch whose other path binds the home too (hole 16811).
    fn owned_struct_crosses(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.root_cap(CapK::Alloc) else {
            return;
        };
        let (p, w, f) = (self.fresh("Pcr"), self.fresh("Wcr"), self.fresh("fcr"));
        self.items.push(format!(
            "struct {w}: forget {{ r: Ref[home] {p}, a: Arena }}"
        ));
        let form = self.rng.below(10);
        if form >= 8 {
            self.items
                .push(format!("struct {p}: forget copy {{ x: Int, q: &Int }}"));
            let store = match self.chance(0.6) {
                true => "(*w.r).q = &y",
                false => "(*w.r).x = y",
            };
            let late = format!("match &o {{ Some(w) => {{ {store} }}, None => () }}; o");
            let some = format!("Some<{w}[r]>");
            let (param, body) = match form {
                8 => (format!("Option<{w}[r]>"), late),
                _ => {
                    let stores = format!("let v = w; let o = {some}(v); {late}");
                    let other = format!("let u = w; {some}(u)");
                    let (n, a, b) = match self.chance(0.5) {
                        true => (1, stores, other),
                        false => (2, other, stores),
                    };
                    let join = format!("if (*w.r).x == {n} {{ {a} }} else {{ {b} }}");
                    (format!("{w}[r]"), format!("let b = {join}; b"))
                }
            };
            let par = if form == 8 { "o" } else { "w" };
            self.items.push(format!(
                "fn {f}<r: region>({par}: {param}) -> Option<{w}[r]> {{ let y = 3; {body} }}"
            ));
            let [a, h, z] = ["acr", "hcr", "zcr"].map(|s| self.fresh(s));
            let made = format!("{w} {{ r: {h}, a: {a} }}");
            let arg = match form {
                8 => format!("Some<{w}[{a}]>({made})"),
                _ => made,
            };
            out.push(format!(
                "{{ let {z} = 7; let {a} = arena[{al}](); let {h} = alloc_ref({a}, {p} {{ x: 1, q: &{z} }}); let n = match {f}({arg}) {{ Some(v) => *(*v.r).q, None => 0 }}; () }};"
            ));
            return;
        }
        self.items
            .push(format!("struct {p}: forget copy {{ x: Int }}"));
        let i = self.fresh("idcr");
        if form > 2 {
            self.items.push(format!("fn {i}<T>(x: T) -> T {{ x }}"));
        }
        let end = match form {
            0 => "destroy w".to_string(),
            1 => "destroy o".to_string(),
            2 => format!("let o = Some<{w}[r]>(w); destroy o"),
            3 => format!("let v = {i}<{w}[r]>(w); destroy v"),
            4 => format!("let v = {i}<{w}[r]>({i}<{w}[r]>(w)); destroy v"),
            5 => format!("let v = {i}<Option<{w}[r]>>(Some<{w}[r]>(w)); destroy v"),
            7 => format!("let g = replace(&mut o, None<{w}[r]>); destroy g"),
            _ => format!("let v = [{i}<{w}[r]>(w)]; destroy v"),
        };
        let (param, take) = match form {
            1 | 7 => (
                format!("o: Option<{w}[r]>"),
                "let z = match &o { Some(w) => w.r, None => loop {} };",
            ),
            _ => (format!("w: {w}[r]"), "let z = w.r;"),
        };
        let read = match self.chance(0.6) {
            true => format!("{end}; (*z).x"),
            false => format!("let n = (*z).x; {end}; n"),
        };
        self.items.push(format!(
            "fn {f}<r: region>({param}) -> Int {{ {take} {read} }}"
        ));
        let [a, h] = ["acr", "hcr"].map(|s| self.fresh(s));
        let v = self.simple_int().code;
        let made = format!("{w} {{ r: {h}, a: {a} }}");
        let arg = match form {
            1 | 7 => format!("Some<{w}[{a}]>({made})"),
            _ => made,
        };
        out.push(format!(
            "{{ let {a} = arena[{al}](); let {h} = alloc_ref({a}, {p} {{ x: {v} }}); let n = {f}({arg}); () }};"
        ));
    }

    /// A generic function hands its `T` parameter to code it does not see: a `Consume<T>`
    /// clause through a `canon(Consume)` bound or a capability parameter, which destroys it.
    /// At `T = Arena` over `Tr` (whose clauses read `p`'s state), the call enters the arena's
    /// backing while `r` borrows `p`'s state (R-Loan at the call, decision 2905;
    /// receiver-loan); the neighbours end the borrow before the call or call at `T = Int`.
    fn generic_owner_loan(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (pk, ph, tr) = (self.fresh("Pkg"), self.fresh("Pg"), self.fresh("Trg"));
        let (cn, dr, f) = (self.fresh("Cng"), self.fresh("Drg"), self.fresh("eatg"));
        self.items
            .push(format!("effect {pk} {{ tail op peek() -> &Int; }}"));
        self.items.push(format!(
            "handler {ph}(n: Int) for {pk} {{ tail peek() {{ &self.n }} }}"
        ));
        self.items.push(format!(
            "handler {tr}[up: Alloc, p: {pk}] for Alloc region up {{ tail alloc(l: Layout) {{ let r = p.peek(); up.alloc(l) }} tail free(m: Mem[_]) {{ let r = p.peek(); up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items.push(format!(
            "effect {cn}<Self_> {{ tail op consume(x: Self_) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {dr}<T> for {cn}<T> {{ tail consume(x: T) {{ destroy x }} }}"
        ));
        let ty = if self.chance(0.75) { "Arena" } else { "Int" };
        let (p, t, a, h) = (
            self.fresh("pg"),
            self.fresh("tg"),
            self.fresh("ag"),
            self.fresh("hg"),
        );
        let (pre, val) = if ty == "Arena" {
            (
                format!(
                    "let {a} = arena[{t}](); with {a} {{ let b = rc[{a}.alloc](5); destroy b }}; "
                ),
                a.clone(),
            )
        } else {
            (String::new(), self.simple_int().code)
        };
        let canon = self.chance(0.5);
        let call = if canon {
            self.items.push(format!("canon {cn}<{ty}> = {dr}<{ty}>;"));
            self.items.push(format!(
                "fn {f}<T: canon({cn})>(x: T) -> Unit {{ with h = canon {cn}<T> {{ h.consume(x) }} }}"
            ));
            format!("{f}<{ty}>({val})")
        } else {
            self.items.push(format!(
                "fn {f}<T>[c: {cn}<T>](x: T) -> Unit {{ c.consume(x) }}"
            ));
            format!("{f}<{ty}>[{h}]({val})")
        };
        let body = if self.chance(0.65) {
            format!("let r = {p}.peek(); {call}; *r")
        } else {
            format!("let r = {p}.peek(); let n = *r; {call}; n")
        };
        let body = if canon {
            body
        } else {
            format!("with {h} = {dr}<{ty}> {{ {body} }}")
        };
        let code = format!("with {p} = {ph}(1) {{ with {t} = {tr}[{al}, {p}] {{ {pre}{body} }} }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A `shared` handler whose field holds a `Pool`, `Arena` or `Tracked` owner inside it (a
    /// plain struct, a generic struct at the owner, or a type parameter `T` at it), whose
    /// clause hands `&` of the owner to a callback that allocates through it (`gen_new`,
    /// `alloc_ref`), which writes the owner's allocator state: performed from two tasks of a
    /// `TExec` (R-Spawn, decision 2941; data-race). The neighbours perform from one task, or
    /// instantiate the type parameter at `Int` (the same-thread `Nursery` one is retired with
    /// same-thread children, decision 13271).
    fn shared_owner_inside_field(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (v, e, h, hd) = (
            self.fresh("Vsi"),
            self.fresh("Msi"),
            self.fresh("Hsi"),
            self.fresh("Hdsi"),
        );
        let (own, make, alloc) = match self.rng.below(5) {
            0 | 1 => ("Pool", "pool", "gen_new"),
            2 | 3 => ("Arena", "arena", "alloc_ref"),
            _ => ("Tracked", "tracked_arena", "alloc_ref"),
        };
        self.items
            .push(format!("struct {v}: forget copy {{ x: Int }}"));
        let shape = self.rng.below(3);
        let int = shape == 2 && self.chance(0.25);
        let (ty, cb) = if int {
            ("Int", "|x: &Int| -> Int { *x }".to_string())
        } else {
            (
                own,
                format!("|x: &{own}| -> Int {{ let g = {alloc}(*x, {v} {{ x: 5 }}); 3 }}"),
            )
        };
        let ctor = match shape {
            0 | 1 => {
                let (decl, wt, lit) = if shape == 0 {
                    (
                        format!("struct {hd}: destruct {{ o: {own} }}"),
                        hd.clone(),
                        hd.clone(),
                    )
                } else {
                    (
                        format!("struct {hd}<T>: destruct {{ o: T }}"),
                        format!("{hd}<{own}>"),
                        format!("{hd}<{own}>"),
                    )
                };
                self.items.push(decl);
                self.items.push(format!(
                    "effect {e} {{ tail op mk(g: fn(&{own}) -> Int) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {h}(w: {wt}) for {e} shared {{ tail mk(g: fn(&{own}) -> Int) {{ g(&self.w.o) }} finally {{ let w = self.w; destroy w }} }}"
                ));
                format!("{h}({lit} {{ o: {make}[{al}]() }})")
            }
            _ => {
                self.items.push(format!(
                    "effect {e}<Self_> {{ tail op mk(g: fn(&Self_) -> Int) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {h}<T: destruct>(t: T) for {e}<T> shared {{ tail mk(g: fn(&T) -> Int) {{ g(&self.t) }} finally {{ let t = self.t; destroy t }} }}"
                ));
                let arg = if int {
                    "2".to_string()
                } else {
                    format!("{make}[{al}]()")
                };
                format!("{h}<{ty}>({arg})")
            }
        };
        let Some(ex) = self.texec(&al) else {
            return;
        };
        let (c, n) = (self.fresh("csi"), self.fresh("nsi"));
        let k = if self.chance(0.8) { 2 } else { 1 };
        let spawns = format!("{n}.spawn(|| -> Unit {{ let v = {c}.mk({cb}); () }}); ").repeat(k);
        let code =
            format!("with {c} = {ctor} {{ with {n} = {ex} {{ {spawns}() }}; {c}.mk({cb}) }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A pool (`gen_new`) or tracked arena (`alloc_ref`) storing a payload that holds an
    /// arena owner without glue (`Option<Arena>`, a struct with an `Arena` field), the arena
    /// over a tracing `Alloc`: the store's release releases the arena after the tracer's
    /// `with` ended (R-Escape, decision 2942; ambient), while a borrow of the tracer's
    /// state is live (R-Loan; receiver-loan) or after a migration (R-Bound; migration). The
    /// neighbours release the store inside the tracer's `with`, end the borrow first, or
    /// wait under `LocalExecutor`.
    fn pool_payload_owner(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (tr, w) = (self.fresh("Trpp"), self.fresh("Wpp"));
        self.items.push(format!(
            "handler {tr}[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(m: Mem[_]) {{ up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        let opt = self.chance(0.5);
        if !opt {
            self.items
                .push(format!("struct {w}: destruct {{ a: Arena, n: Int }}"));
        }
        let payload = |a: &str| {
            if opt {
                format!("Some<Arena>({a})")
            } else {
                format!("{w} {{ a: {a}, n: 1 }}")
            }
        };
        let (mkq, store) = if self.chance(0.6) {
            ("pool", "gen_new")
        } else {
            ("tracked_arena", "alloc_ref")
        };
        let (t, a, q) = (self.fresh("tpp"), self.fresh("app"), self.fresh("qpp"));
        let mk_arena = |t: &str| {
            format!("let {a} = arena[{t}](); with {a} {{ let x = rc[{a}.alloc](5); destroy x }}; ")
        };
        let code = match self.rng.below(6) {
            0 | 1 => format!(
                "{{ let {q} = {mkq}[{al}](); with {t} = {tr}[{al}] {{ {}let n = {store}({q}, {}); () }}; destroy {q}; 0 }}",
                mk_arena(&t),
                payload(&a)
            ),
            2 => format!(
                "{{ with {t} = {tr}[{al}] {{ let {q} = {mkq}[{al}](); {}let n = {store}({q}, {}); destroy {q}; () }}; 0 }}",
                mk_arena(&t),
                payload(&a)
            ),
            3 | 4 => {
                let (pk, ph, tp) = (self.fresh("Pkpp"), self.fresh("Ppp"), self.fresh("Tlpp"));
                self.items
                    .push(format!("effect {pk} {{ tail op peek() -> &Int; }}"));
                self.items.push(format!(
                    "handler {ph}(mut n: Int) for {pk} {{ tail peek() {{ &self.n }} }}"
                ));
                self.items.push(format!(
                    "handler {tp}[up: Alloc, p: {pk}] for Alloc region up {{ tail alloc(l: Layout) {{ let r = p.peek(); up.alloc(l) }} tail free(m: Mem[_]) {{ let r = p.peek(); up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
                ));
                let p = self.fresh("ppp");
                let tail = if self.chance(0.7) {
                    format!("let r = {p}.peek(); destroy {q}; *r")
                } else {
                    format!("let r = {p}.peek(); let v = *r; destroy {q}; v")
                };
                format!(
                    "with {p} = {ph}(1) {{ with {t} = {tp}[{al}, {p}] {{ let {q} = {mkq}[{al}](); {}let n = {store}({q}, {}); {tail} }} }}",
                    mk_arena(&t),
                    payload(&a)
                )
            }
            _ => {
                let (ge, gh, u, g) = (
                    self.fresh("Gvpp"),
                    self.fresh("Gpp"),
                    self.fresh("upp"),
                    self.fresh("gpp"),
                );
                self.items
                    .push(format!("effect {ge} {{ tail op give() -> Arena; }}"));
                self.items.push(format!(
                    "handler {gh}[c: Alloc] for {ge} {{ tail give() {{ let a = arena[c](); with a {{ let x = rc[a.alloc](5); destroy x; }}; a }} }}"
                ));
                let (wait, mv) = self.item_wait(0.7);
                let (cap, arg) = match &mv {
                    Some(mv) => (", io: Io".to_string(), format!(", {mv}")),
                    None => Default::default(),
                };
                self.items.push(format!(
                    "fn {u}[g: {ge}, al: Alloc{cap}]() -> Int {{ let q = {mkq}[al](); let n = {store}(q, {}); {wait}; destroy q; 0 }}",
                    payload("g.give()")
                ));
                format!(
                    "with {t} = {tr}[{al}] {{ with {g} = {gh}[{t}] {{ {u}[{g}, {al}{arg}]() }} }}"
                )
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Drop glue whose capability parameters' effect arguments name `_`
    /// (`drop[m: Mk, p: Put<Box[_] I>]`, `Put<T>` generic): `m` serves an arena's region and
    /// `p` the context's, so the glue's `_` names two regions and the box `m` makes outlives
    /// the arena in `p`'s state (R-Home at the destroy, decision 2943; region-liveness),
    /// destroyed directly or by a pool's release. The neighbour's `m` serves the context's.
    fn glue_effect_arg_region(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(fr)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        let (i, e, hm, pe, hp, g) = (
            self.fresh("Iea"),
            self.fresh("Mkea"),
            self.fresh("HMea"),
            self.fresh("Putea"),
            self.fresh("Hea"),
            self.fresh("Gea"),
        );
        self.items.push(format!("struct {i}: forget {{ n: Int }}"));
        self.items
            .push(format!("effect {e} {{ tail op mk() -> Box[_] {i}; }}"));
        self.items.push(format!(
            "handler {hm}[a: Alloc] for {e} region a {{ tail mk() {{ new[a] {i} {{ n: 7 }} }} }}"
        ));
        self.items.push(format!(
            "effect {pe}<T> {{ tail op put(x: T) -> Unit; tail op get() -> Int; }}"
        ));
        self.items.push(format!(
            "handler {hp}[fr: Free](mut k: Option<Box[_] {i}>) for {pe}<Box[_] {i}> {{ tail put(x: Box[_] {i}) {{ let o = replace(&mut self.k, Some<Box[_] {i}>(x)); match o {{ Some(b) => destroy[fr] b, None => () }} }} tail get() {{ match &self.k {{ Some(r) => r.n, None => 0 }} }} finally {{ let o = self.k; match o {{ Some(b) => destroy[fr] b, None => () }} }} }}"
        ));
        self.items.push(format!(
            "struct {g}: destruct {{ n: Int }} drop[m: {e}, p: {pe}<Box[_] {i}>] {{ p.put(m.mk()) }}"
        ));
        let (d, a, m) = (self.fresh("dea"), self.fresh("aea"), self.fresh("mea"));
        let mk = if self.chance(0.7) {
            format!("{a}.alloc")
        } else {
            "al".to_string()
        };
        let kill = if self.chance(0.6) {
            format!("let g = {g} {{ n: 1 }}; destroy g")
        } else {
            format!("let q = pool[al](); let h = gen_new(q, {g} {{ n: 1 }}); destroy q")
        };
        // In a function of its own: there the glue's `_` serves the heap the neighbour's `al`
        // allocates in.
        self.items.push(format!(
            "fn {d}[al: Alloc, fr: Free]() -> Int {{ with p = {hp}[fr](None<Box[_] {i}>) {{ let {a} = arena[al](); with {a} {{ with {m} = {hm}[{mk}] {{ {kill} }} }}; destroy {a}; p.get() }} }}"
        ));
        let code = format!("{d}[{al}, {fr}]()");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A function whose `fn` (or `&Box dyn fn`) parameter's type has a capability parameter
    /// naming no region, called with an arena's `alloc` and a closure written here that
    /// allocates its `Box[_]` result through that capability: the callee's `_` is the arena's
    /// while the closure's is the caller's, and the box is read after `destroy` of the arena
    /// (R-Home at the call, decision 2944; region-liveness). The neighbour passes the
    /// context's `Alloc`.
    fn fn_cap_unwritten_region(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, u, a, d) = (
            self.fresh("Pfc"),
            self.fresh("userfc"),
            self.fresh("afc"),
            self.fresh("dfc"),
        );
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        // A fresh binder: a function may not name a value and a capability alike (W-Name).
        let xc = self.fresh("xc");
        let lit = format!("fn[{xc}: Alloc] || -> Box[_] {p} {{ new[{xc}] {p} {{ x: 5 }} }}");
        let dynf = self.chance(0.35);
        let (pre, arg, post) = if dynf {
            self.items.push(format!(
                "fn {u}[c: Alloc](d: &Box[heap] dyn fn[x: Alloc]() -> Box[heap] {p}) -> Box[heap] {p} {{ d[c]() }}"
            ));
            (
                format!("let {d} = dyn[{al}] {lit}; "),
                format!("&{d}"),
                format!("destroy {d}; "),
            )
        } else {
            self.items.push(format!(
                "fn {u}[c: Alloc](f: fn[x: Alloc]() -> Box[heap] {p}) -> Box[heap] {p} {{ f[c]() }}"
            ));
            (String::new(), lit, String::new())
        };
        let call = if self.chance(0.7) {
            format!("with {a} {{ {u}[{a}.alloc]({arg}) }}")
        } else {
            format!("{u}[{al}]({arg})")
        };
        let code = format!(
            "{{ {pre}let {a} = arena[{al}](); let b = {call}; destroy {a}; let n = b.x; destroy b; {post}n }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// An unwritten capability region in a `fn`/`dyn` type at another instantiation site than
    /// a call's parameter: an op parameter (`&`/`&mut` `dyn`, or `fn` run through a forwarding
    /// `Alloc` handler by a literal, a let-bound closure, a helper passing its callback on, or
    /// a clause passing it to a call), a `with` constructor's `dyn` field (plain or in an
    /// `Option`), a call result's `dyn` (plain or in an `Option`) or a struct or enum field's
    /// `dyn`. The instance or callee gets an arena's `alloc` while the closure was written
    /// against the caller's `_`, so its box lands in the arena and is read after `destroy`
    /// (R-Home clause 5, decision 3041; region-liveness). The neighbours supply the context's
    /// `Alloc` and, at a result or field, write `Alloc[heap]`.
    fn fn_cap_region_sites(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, a, m) = (self.fresh("Prs"), self.fresh("ars"), self.fresh("mrs"));
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        let bad = self.chance(0.5);
        let inst = if bad {
            format!("{a}.alloc")
        } else {
            al.clone()
        };
        // A fresh binder: a function may not name a value and a capability alike (W-Name).
        let xc = self.fresh("xc");
        let lit = format!("fn[{xc}: Alloc] || -> Box[_] {p} {{ new[{xc}] {p} {{ x: 5 }} }}");
        let dynt = format!("Box[heap] dyn fn[x: Alloc]() -> Box[heap] {p}");
        let tail = format!("destroy {a}; let n = b.x; destroy b;");
        let code = match self.rng.below(5) {
            0 => {
                let (e, h, d) = (self.fresh("Ers"), self.fresh("Hrs"), self.fresh("drs"));
                let (mt, rf) = if self.chance(0.3) {
                    ("mut ", "&mut ")
                } else {
                    ("", "&")
                };
                let ty = format!("{rf}Box[heap] dyn {mt}fn[x: Alloc]() -> Box[heap] {p}");
                self.items.push(format!(
                    "effect {e} {{ tail op run(d: {ty}) -> Box[heap] {p}; }}"
                ));
                self.items.push(format!(
                    "handler {h}[a: Alloc] for {e} {{ tail run(d: {ty}) {{ d[a]() }} }}"
                ));
                format!(
                    "{{ let {d} = dyn[{al}] {mt}{lit}; let {a} = arena[{al}](); let b = with {a} {{ with {m} = {h}[{inst}] {{ {m}.run({rf}{d}) }} }}; {tail} destroy {d}; n }}"
                )
            }
            1 => {
                let (e, h, fw) = (self.fresh("Ers"), self.fresh("Hrs"), self.fresh("Fwrs"));
                let (keep, g) = (self.fresh("keeprs"), self.fresh("grs"));
                self.items.push(format!(
                    "handler {fw}[up: Alloc] for Alloc region up {{ fallible alloc(l: Layout) {{ up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
                ));
                let ft = "fn[x: Alloc]() -> Int";
                self.items
                    .push(format!("effect {e} {{ tail op run(f: {ft}) -> Int; }}"));
                let run = if self.chance(0.3) {
                    let c = self.fresh("callrs");
                    self.items
                        .push(format!("fn {c}[c: Alloc](f: {ft}) -> Int {{ f[c]() }}"));
                    format!("{c}[y](f)")
                } else {
                    "f[y]()".to_string()
                };
                self.items.push(format!(
                    "handler {h}[a: Alloc] for {e} {{ tail run(f: {ft}) {{ with y = {fw}[a] {{ {run} }} }} }}"
                ));
                let clo = format!(
                    "fn[{xc}: Alloc] || -> Int {{ let o = replace(&mut {keep}, Some<Box[_] {p}>(new[{xc}] {p} {{ x: 5 }})); match o {{ Some(b) => destroy[{xc}] b, None => () }}; 1 }}"
                );
                let (pre, perform) = match self.rng.below(3) {
                    0 => (String::new(), format!("{m}.run({clo})")),
                    1 => (format!("let {g} = {clo}; "), format!("{m}.run({g})")),
                    _ => {
                        let u = self.fresh("userrs");
                        self.items
                            .push(format!("fn {u}[m: {e}](f: {ft}) -> Int {{ m.run(f) }}"));
                        (String::new(), format!("{u}[{m}]({clo})"))
                    }
                };
                format!(
                    "{{ let {keep} = None<Box[_] {p}>; let {a} = arena[{al}](); {pre}let n = with {a} {{ with {m} = {h}[{inst}] {{ {perform} }} }}; destroy {a}; let v = match {keep} {{ Some(b) => {{ let v = b.x; destroy[{al}] b; v }}, None => 0 }}; v +% n }}"
                )
            }
            2 => {
                let (e, h) = (self.fresh("Ers"), self.fresh("Hrs"));
                self.items
                    .push(format!("effect {e} {{ tail op run() -> Box[heap] {p}; }}"));
                let arg = if self.chance(0.4) {
                    self.items.push(format!(
                        "handler {h}[a: Alloc, hh: Alloc[heap]](d: Option<{dynt}>) for {e} {{ tail run() {{ match &self.d {{ Some(d) => d[a](), None => new[hh] {p} {{ x: 0 }} }} }} finally {{ let d = self.d; match d {{ Some(d) => destroy[hh] d, None => () }} }} }}"
                    ));
                    format!("[{inst}, {al}](Some<{dynt}>(dyn[{al}] {lit}))")
                } else {
                    self.items.push(format!(
                        "handler {h}[a: Alloc](d: {dynt}) for {e} {{ tail run() {{ let d = &self.d; d[a]() }} finally {{ let d = self.d; forget d }} }}"
                    ));
                    format!("[{inst}](dyn[{al}] {lit})")
                };
                format!(
                    "{{ let {a} = arena[{al}](); let b = with {a} {{ with {m} = {h}{arg} {{ {m}.run() }} }}; {tail} n }}"
                )
            }
            3 => {
                let (mk, u) = (self.fresh("mkrs"), self.fresh("userrs"));
                let cw = if bad { "" } else { "[heap]" };
                let rt = format!("Box[_] dyn fn[x: Alloc]() -> Box[_] {p}");
                if self.chance(0.4) {
                    self.items.push(format!(
                        "fn {mk}[h: Alloc]() -> Option<{rt}> {{ Some<{rt}>(dyn[h] {lit}) }}"
                    ));
                    self.items.push(format!(
                        "fn {u}[c: Alloc{cw}, h: Alloc[heap]]() -> Box[heap] {p} {{ match {mk}[h]() {{ Some(d) => {{ let b = d[c](); destroy[h] d; b }}, None => new[h] {p} {{ x: 0 }} }} }}"
                    ));
                } else {
                    self.items
                        .push(format!("fn {mk}[h: Alloc]() -> {rt} {{ dyn[h] {lit} }}"));
                    self.items.push(format!(
                        "fn {u}[c: Alloc{cw}, h: Alloc[heap]]() -> Box[heap] {p} {{ let d = {mk}[h](); let b = d[c](); destroy[h] d; b }}"
                    ));
                }
                format!(
                    "{{ let {a} = arena[{al}](); let b = with {a} {{ {u}[{inst}, {al}]() }}; {tail} n }}"
                )
            }
            _ => {
                let (s, u, sv) = (self.fresh("Srs"), self.fresh("userrs"), self.fresh("srs"));
                let fw = if bad { "" } else { "[heap]" };
                let ft = format!("Box[heap] dyn fn[x: Alloc{fw}]() -> Box[heap] {p}");
                let (mkv, arg) = if self.chance(0.6) {
                    self.items.push(format!(
                        "struct {s}: destruct {{ d: {ft} }} drop[f: Free[heap]] {{ let d = self.d; destroy[f] d }}"
                    ));
                    self.items.push(format!(
                        "fn {u}[c: Alloc{fw}](s: &{s}) -> Box[heap] {p} {{ let d = &s.d; d[c]() }}"
                    ));
                    (
                        format!("{s} {{ d: dyn[{al}] {lit} }}"),
                        format!("[{inst}](&{sv})"),
                    )
                } else {
                    let (vd, vn) = (self.fresh("Drs"), self.fresh("Nrs"));
                    self.items
                        .push(format!("enum {s}: destruct {{ {vd}({ft}), {vn} }}"));
                    self.items.push(format!(
                        "fn {u}[c: Alloc{fw}, h: Alloc[heap]](e: &{s}) -> Box[heap] {p} {{ match &*e {{ {vd}(d) => d[c](), {vn} => new[h] {p} {{ x: 0 }} }} }}"
                    ));
                    (
                        format!("{vd}(dyn[{al}] {lit})"),
                        format!("[{inst}, {al}](&{sv})"),
                    )
                };
                format!(
                    "{{ let {sv} = {mkv}; let {a} = arena[{al}](); let b = with {a} {{ {u}{arg} }}; {tail} destroy[{al}] {sv}; n }}"
                )
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// A helper installing a handler whose `once` clause holds an `Rc` (or an exclusive `HEp`
    /// token) across a non-tail `resume` (or whose `finally` does across resuming the parked
    /// body), and whose body calls the helper's callback after the op, directly, through a
    /// let-bound closure or through a callee; the caller's closure suspends on `WorkStealing`,
    /// moving the task with the clause frame (R-Migrate clause 7, decision 3042; migration).
    /// The neighbours' closures suspend on `LocalExecutor` or not at all.
    fn resume_pin_callback(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(fr)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        let (pe, hold, h, io) = (
            self.fresh("Ppin"),
            self.fresh("Holdpin"),
            self.fresh("hpin"),
            self.fresh("io"),
        );
        self.items
            .push(format!("effect {pe} {{ once op p() -> Unit; }}"));
        let held = "let r = rc[al](1); resume k(()) on_abort { destroy r }; let x = *r; destroy r;";
        let mut park = false;
        let ctor = match self.rng.below(4) {
            0 | 1 => {
                let sh = if self.chance(0.6) { " shared" } else { "" };
                self.items.push(format!(
                    "handler {hold}[al: Alloc, fr: Free] for {pe}{sh} {{ once p() cont k {{ {held} () }} }}"
                ));
                format!("{hold}[al, fr]")
            }
            2 => {
                self.need("HEp");
                self.items.push(format!(
                    "handler {hold}[al: Alloc, fr: Free] for {pe} shared {{ once p() cont k {{ with t = HEp(0) {{ resume k(()); t.ping() }} }} }}"
                ));
                format!("{hold}[al, fr]")
            }
            _ => {
                park = true;
                self.items.push(format!(
                    "handler {hold}[al: Alloc, fr: Free](mut q: Queue[Unit, once]) for {pe} shared {{ once p() cont k {{ push(self.q, k) }} finally {{ let r = rc[al](1); let k = pop(self.q); resume k(()) on_abort {{ destroy r }}; let x = *r; destroy r; drop_empty(self.q) }} }}"
                ));
                format!("{hold}[al, fr](queue())")
            }
        };
        let (pre, call) = match self.rng.below(3) {
            0 => (String::new(), "g()".to_string()),
            1 => (
                "let c2 = || -> Unit { g() }; ".to_string(),
                "c2()".to_string(),
            ),
            _ => {
                let cg = self.fresh("callpin");
                self.items
                    .push(format!("fn {cg}(g: fn() -> Unit) -> Unit {{ g() }}"));
                (String::new(), format!("{cg}(g)"))
            }
        };
        self.items.push(format!(
            "fn {h}[al: Alloc, fr: Free](g: fn() -> Unit) -> Unit {{ {pre}with c = {ctor} {{ c.p(); {call} }} }}"
        ));
        let wait = if park {
            format!("shield {{ {io}.readable() }}")
        } else {
            format!("{io}.readable()")
        };
        let stmt = match self.rng.below(5) {
            0..=2 => {
                format!("with {io} = WorkStealing {{ {h}[{al}, {fr}](|| -> Unit {{ {wait} }}) }};")
            }
            3 => {
                format!("with {io} = LocalExecutor {{ {h}[{al}, {fr}](|| -> Unit {{ {wait} }}) }};")
            }
            _ => format!("{h}[{al}, {fr}](|| -> Unit {{ event(\"g\") }});"),
        };
        out.push(stmt);
    }

    /// A `with` whose constructor field borrows an `HRl` instance's state (its `peek` result),
    /// with a body that enters that instance (`bump`) and then a clause (or `finally`) reading
    /// the field: in `main`'s scope, in a helper through its capability parameter, or through
    /// the helper's callback the caller supplies (R-Loan clause 16, decision 3047;
    /// receiver-loan). The neighbours bump before the `with`, not at all, or supply a closure
    /// entering nothing.
    fn with_field_loan(&mut self, out: &mut Vec<String>) {
        self.need("HRl");
        let (pq, hq, hh, h) = (
            self.fresh("Pwf"),
            self.fresh("Hwf"),
            self.fresh("hh"),
            self.fresh("hwf"),
        );
        self.items
            .push(format!("effect {pq} {{ tail op p() -> Int; }}"));
        let fin = if self.chance(0.4) {
            " finally { let z = *self.q; () }"
        } else {
            ""
        };
        self.items.push(format!(
            "handler {hq}(q: &Int) for {pq} {{ tail p() {{ *self.q }}{fin} }}"
        ));
        // The body around `c.p()`, with `{e}` the instance and `{bump}` its entry.
        let shape = match self.rng.below(5) {
            0..=2 => "with {c} = {hq}({e}.peek()) { {bump}; {c}.p() }",
            3 => "with {c} = {hq}({e}.peek()) { {c}.p() }",
            _ => "{bump}; with {c} = {hq}({e}.peek()) { {c}.p() }",
        };
        let c = self.fresh("c");
        let shape = shape.replace("{hq}", &hq).replace("{c}", &c);
        let code = match self.rng.below(3) {
            0 => {
                let body = shape
                    .replace("{e}", &hh)
                    .replace("{bump}", &format!("{hh}.bump()"));
                format!("with {hh} = HRl(1, 0) {{ {body} }}")
            }
            1 => {
                let body = shape.replace("{e}", "e").replace("{bump}", "e.bump()");
                self.items
                    .push(format!("fn {h}[e: Rl](u: Int) -> Int {{ {body} }}"));
                format!("with {hh} = HRl(1, 0) {{ {h}[{hh}](0) }}")
            }
            _ => {
                let body = shape.replace("{e}", "e").replace("{bump}", "g()");
                self.items.push(format!(
                    "fn {h}[e: Rl](g: fn() -> Unit) -> Int {{ {body} }}"
                ));
                let clo = if self.chance(0.8) {
                    format!("|| -> Unit {{ {hh}.bump() }}")
                } else {
                    "|| -> Unit { event(\"g\") }".to_string()
                };
                format!("with {hh} = HRl(1, 0) {{ {h}[{hh}]({clo}) }}")
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Either a helper handing an op of `r` a closure (a literal, a let-bound one, or one passed
    /// through a callee) that calls a let-alias of its callback, whose caller's closure
    /// re-enters `r` (R-NoReentry through the closure's `opaque`, decision 3044); or a clause
    /// borrowing its Δ_inst `HRl` state across a call of its `fn` parameter, performed in
    /// `main` or by a helper passing its callback on, with a closure bumping that instance
    /// (R-Loan for clause parameters, decision 3045(a)); receiver-loan. The neighbours'
    /// closures enter nothing, or the clause reads the borrow before the call.
    fn alias_clause_reentry(&mut self, out: &mut Vec<String>) {
        let (re, hr, f, r) = (
            self.fresh("Rar"),
            self.fresh("Har"),
            self.fresh("far"),
            self.fresh("r"),
        );
        if self.chance(0.5) {
            self.items.push(format!(
                "effect {re} {{ tail op run(f: fn() -> Unit) -> Unit; }}"
            ));
            self.items.push(format!(
                "handler {hr} for {re} {{ tail run(f: fn() -> Unit) {{ f() }} }}"
            ));
            let body = match self.rng.below(3) {
                0 => "r.run(|| -> Unit { k() })".to_string(),
                1 => "let c = || -> Unit { k() }; r.run(c)".to_string(),
                _ => {
                    let p = self.fresh("passar");
                    self.items.push(format!(
                        "fn {p}[q: {re}](f: fn() -> Unit) -> Unit {{ q.run(f) }}"
                    ));
                    format!("{p}[r](|| -> Unit {{ k() }})")
                }
            };
            self.items.push(format!(
                "fn {f}[r: {re}](g: fn() -> Unit) -> Unit {{ let k = g; {body} }}"
            ));
            let clo = if self.chance(0.6) {
                format!("|| -> Unit {{ {r}.run(|| -> Unit {{ event(\"in\") }}) }}")
            } else {
                "|| -> Unit { event(\"in\") }".to_string()
            };
            out.push(format!("with {r} = {hr} {{ {f}[{r}]({clo}) }};"));
            return;
        }
        self.need("HRl");
        let sh = if self.chance(0.3) { " shared" } else { "" };
        let clause = if self.chance(0.6) {
            "let q = e.peek(); f(); *q"
        } else {
            "let q = e.peek(); let w = *q; f(); w"
        };
        self.items.push(format!(
            "effect {re} {{ tail op run(f: fn() -> Unit) -> Int; }}"
        ));
        self.items.push(format!(
            "handler {hr}[e: Rl] for {re}{sh} {{ tail run(f: fn() -> Unit) {{ {clause} }} }}"
        ));
        let hh = self.fresh("hh");
        let clo = if self.chance(0.7) {
            format!("|| -> Unit {{ {hh}.bump() }}")
        } else {
            "|| -> Unit { event(\"g\") }".to_string()
        };
        let run = if self.chance(0.5) {
            format!("{r}.run({clo})")
        } else {
            self.items.push(format!(
                "fn {f}[x: {re}](g: fn() -> Unit) -> Int {{ x.run(g) }}"
            ));
            format!("{f}[{r}]({clo})")
        };
        let code = format!("with {hh} = HRl(1, 0) {{ with {r} = {hr}[{hh}] {{ {run} }} }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// An owned struct `S<T>` (or a handler `K<T>` with an owner field) holding an `Arena` or
    /// `Pool` owner and a field `t: T` instantiated at a box in the owner's region: the field
    /// destroyed after the owner's release frees its region first (R-Owner at the field or
    /// `finally` body, decision 2945; region-liveness). The neighbours destroy `t` before
    /// the owner or instantiate at `Int`; `T` at a heap box is the precision cost.
    fn generic_field_after_owner(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, s) = (self.fresh("Pgf"), self.fresh("Sgf"));
        let (own, make) = if self.chance(0.5) {
            ("Arena", "arena")
        } else {
            ("Pool", "pool")
        };
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        let o = self.fresh("ogf");
        let handler = self.chance(0.3);
        let pick = match self.rng.below(5) {
            3 if handler => 0,
            k => k,
        };
        let (ty, tdef, tv) = match pick {
            0..=2 => (
                format!("Box[{o}] {p}"),
                format!("let c = with {o} {{ new[{o}.alloc] {p} {{ x: 2 }} }}; "),
                "c".to_string(),
            ),
            3 => (
                format!("Box[heap] {p}"),
                format!("let c = new[{al}] {p} {{ x: 2 }}; "),
                "c".to_string(),
            ),
            _ => ("Int".to_string(), String::new(), "2".to_string()),
        };
        let code = if handler {
            let (ge, k, kv) = (self.fresh("Ggf"), self.fresh("Kgf"), self.fresh("kgf"));
            self.items
                .push(format!("effect {ge} {{ tail op get() -> Int; }}"));
            let fin = if self.chance(0.6) {
                "let p = self.o; destroy p; let t = self.t; destroy t"
            } else {
                "let t = self.t; destroy t; let p = self.o; destroy p"
            };
            self.items.push(format!(
                "handler {k}<T: destruct>(t: T, o: {own}) for {ge} {{ tail get() {{ 1 }} finally {{ {fin} }} }}"
            ));
            format!(
                "{{ let {o} = {make}[{al}](); {tdef}with {kv} = {k}<{ty}>({tv}, {o}) {{ {kv}.get() }} }}"
            )
        } else {
            // `b: Box[home]` first: after the owner it is decision 2904's hole.
            let mut fields = vec![format!("a: {own}"), "t: T".to_string()];
            if self.chance(0.5) {
                fields.swap(0, 1);
            }
            fields.insert(0, format!("b: Box[home] {p}"));
            let glue = if self.chance(0.25) {
                " drop { event(\"gf\") }"
            } else {
                ""
            };
            self.items.push(format!(
                "struct {s}<T>: destruct {{ {} }}{glue}",
                fields.join(", ")
            ));
            format!(
                "{{ let {o} = {make}[{al}](); let b = with {o} {{ new[{o}.alloc] {p} {{ x: 1 }} }}; {tdef}let s = {s}<{ty}> {{ b: b, t: {tv}, a: {o} }}; destroy s; 0 }}"
            )
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Drop glue (or a handler's `finally`) reading or writing a copy `self` field typed in
    /// `home` or `_` (`Ref[home]`, `Gen[home]`) in place after it released the owner field
    /// (an `Arena`, `Tracked` or `Pool`): the access reaches a freed region (R-Escape at the
    /// read, decision 2946; region-liveness, object-liveness). The neighbour accesses first.
    fn self_field_after_release(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let pn = self.cap(CapK::Panic);
        let (nd, w) = (self.fresh("Nsf"), self.fresh("Wsf"));
        let (own, make, store, fty, rd, gl) = match (self.rng.below(3), &pn) {
            (0, Some(pn)) => (
                "Pool",
                "pool",
                "gen_new",
                "Gen",
                "let v = gen_get[pn](self.r).key;".to_string(),
                format!("[{pn}]"),
            ),
            (1, _) => (
                "Tracked",
                "tracked_arena",
                "alloc_ref",
                "Ref",
                String::new(),
                String::new(),
            ),
            _ => (
                "Arena",
                "arena",
                "alloc_ref",
                "Ref",
                String::new(),
                String::new(),
            ),
        };
        let is_gen = fty == "Gen";
        let glue = self.chance(0.7);
        // A handler's `finally` writes only `mut` fields: the write is glue's.
        let write = glue && !is_gen && self.chance(0.25);
        let copy = if write { "" } else { " copy" };
        self.items
            .push(format!("struct {nd}: forget{copy} {{ key: Int }}"));
        let rd = if is_gen {
            rd
        } else if write {
            "(*self.r).key = 5;".to_string()
        } else {
            "let k = (*self.r).key;".to_string()
        };
        let rel = "let o = self.o; destroy o;";
        let body = if self.chance(0.7) {
            format!("{rel} {rd} event(\"{w}\")")
        } else {
            format!("{rd} {rel} event(\"{w}\")")
        };
        let (o, r) = (self.fresh("osf"), self.fresh("rsf"));
        let pre = format!("let {o} = {make}[{al}](); let {r} = {store}({o}, {nd} {{ key: 1 }}); ");
        let code = if glue {
            let caps = if is_gen { "[pn: Panic]" } else { "" };
            self.items.push(format!(
                "struct {w}: destruct {{ r: {fty}[home] {nd}, o: {own} }} drop{caps} {{ {body} }}"
            ));
            let wv = self.fresh("wsf");
            format!("{{ {pre}let {wv} = {w} {{ r: {r}, o: {o} }}; destroy{gl} {wv}; 0 }}")
        } else {
            let (ge, k) = (self.fresh("Gsf"), self.fresh("ksf"));
            self.items
                .push(format!("effect {ge} {{ tail op get() -> Int; }}"));
            let caps = if is_gen { "[pn: Panic]" } else { "" };
            self.items.push(format!(
                "handler {w}{caps}(r: {fty}[_] {nd}, o: {own}) for {ge} {{ tail get() {{ 1 }} finally {{ {body} }} }}"
            ));
            format!("{{ {pre}with {k} = {w}{gl}({r}, {o}) {{ {k}.get() }} }}")
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Code holding a borrow of a `Pk` instance's state where the backing of an owner it was
    /// handed runs, the arena over `Tr` (whose clauses enter `p`) or over the plain `Alloc`:
    /// a function given the arena (decision 2961), a clause given it as an op argument, a
    /// `finally` as a field or drop glue as its own (2962), a clause of `k` given an arena over
    /// `Tr2[al, k]` (2963), a `once` clause releasing the `with`'s value, by `destroy` or not
    /// (2964, 3141), and throwing past code borrowing `p`, a clause calling its callback op
    /// argument, which peeks `p` (2965), drop glue (concrete or generic) or `finally` handing
    /// `k` the arena it holds (2966); the function's or glue's arena destroyed in a value with
    /// one made over its own `Alloc` (3080); a `shared` clause of `k` holding `&mut self.n`
    /// where its arena argument's backing runs (3250); a borrow of `p` handed with the arena to
    /// a call or a `with` that destroys it (3251).
    /// R-Loan or R-Bound (receiver-loan); the neighbours end the borrow first, use the plain
    /// `Alloc`, another instance, a `shared` `Pk` or a shared borrow.
    fn owner_inner_loan(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (pk, ph, phs, tr) = (
            self.fresh("Pki"),
            self.fresh("Pi"),
            self.fresh("Psi"),
            self.fresh("Tri"),
        );
        self.items
            .push(format!("effect {pk} {{ tail op peek() -> &Int; }}"));
        self.items.push(format!(
            "handler {ph}(n: Int) for {pk} {{ tail peek() {{ &self.n }} }}"
        ));
        self.items.push(format!(
            "handler {phs}(n: Int) for {pk} shared {{ tail peek() {{ &self.n }} }}"
        ));
        self.items.push(format!(
            "handler {tr}[up: Alloc, p: {pk}] for Alloc region up {{ tail alloc(l: Layout) {{ let r = p.peek(); up.alloc(l) }} tail free(m: Mem[_]) {{ let r = p.peek(); up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        let held = self.chance(0.65);
        // Every binder of the enclosing function's code is fresh (W-Name: a name is a value or
        // a capability per function).
        let s = self.fresh("i");
        let [p, t, a, k, k2, c, h, d, q, n, w, b] =
            ["p", "t", "a", "k", "kk", "c", "h", "d", "q", "n", "w", "b"]
                .map(|x| format!("{x}{s}"));
        // Code holding `q`, a borrow of `pc`'s state, across `op`, or reading it first.
        let hold = |pc: &str, op: &str| {
            if held {
                format!("let {q} = {pc}.peek(); {op}; *{q}")
            } else {
                format!("let {q} = {pc}.peek(); let {n} = *{q}; {op}; {n}")
            }
        };
        let use_x = self
            .rng
            .pick(&["destroy x", "with x { let y = rc[x.alloc](5); destroy y }"]);
        let over = if self.chance(0.75) {
            t.as_str()
        } else {
            al.as_str()
        };
        // An arena that has allocated, so that its release runs its backing's `free`; one that
        // has not, so that its next allocation runs its backing's `alloc`.
        let used = format!(
            "let {a} = arena[{over}](); with {a} {{ let {b} = rc[{a}.alloc](5); destroy {b} }}; "
        );
        let cold = format!("let {a} = arena[{over}](); ");
        let given = |op: &str| if op == "destroy x" { &used } else { &cold };
        let inst = if self.chance(0.8) {
            ph.clone()
        } else {
            phs.clone()
        };
        let open = |body: String| {
            format!("with {p} = {inst}(1) {{ with {t} = {tr}[{al}, {p}] {{ {body} }} }}")
        };
        let code = match self.rng.below(11) {
            0 => {
                let f = self.fresh("hfi");
                let generic = self.chance(0.3);
                // A value holding the arena handed and one made over the function's own
                // `Alloc` (decision 3080).
                if !generic && self.chance(0.4) {
                    let two = self.two_arenas();
                    let body = hold("p", "destroy s");
                    self.items.push(format!(
                        "fn {f}[p: {pk}, al: Alloc](x: Arena) -> Int {{ let y = arena[al](); let s = {two} {{ a: x, b: y }}; {body} }}"
                    ));
                    open(format!("{used}{f}[{p}, {al}]({a})"))
                } else {
                    let (tp, xt) = if generic { ("<T>", "T") } else { ("", "Arena") };
                    let body_op = if generic { "destroy x" } else { use_x };
                    let body = hold("p", body_op);
                    self.items
                        .push(format!("fn {f}{tp}[p: {pk}](x: {xt}) -> Int {{ {body} }}"));
                    let targ = if generic { "<Arena>" } else { "" };
                    open(format!("{}{f}{targ}[{p}]({a})", given(body_op)))
                }
            }
            1 => {
                let (u, kh) = (self.fresh("Ui"), self.fresh("Ki"));
                self.items
                    .push(format!("effect {u} {{ tail op u(x: Arena) -> Int; }}"));
                let body = hold("p", use_x);
                self.items.push(format!(
                    "handler {kh}[p: {pk}] for {u} {{ tail u(x: Arena) {{ {body} }} }}"
                ));
                open(format!(
                    "{}with {k} = {kh}[{p}] {{ {k}.u({a}) }}",
                    given(use_x)
                ))
            }
            2 => {
                let (u, hh) = (self.fresh("Ui"), self.fresh("Hi"));
                self.items
                    .push(format!("effect {u} {{ tail op u() -> Int; }}"));
                let body = if held {
                    "let r = p.peek(); let a = self.a; destroy a; let m = *r"
                } else {
                    "let r = p.peek(); let m = *r; let a = self.a; destroy a"
                };
                self.items.push(format!(
                    "handler {hh}[p: {pk}](a: Arena) for {u} {{ tail u() {{ 1 }} finally {{ {body}; () }} }}"
                ));
                open(format!("{used}with {h} = {hh}[{p}]({a}) {{ {h}.u() }}"))
            }
            3 => {
                let (_, kh, tr2) = self.reenter_items(held);
                let into = if self.chance(0.75) { &k } else { &k2 };
                format!(
                    "with {k} = {kh}(1) {{ with {k2} = {kh}(2) {{ with {t} = {tr2}[{al}, {into}] {{ {used}{k}.u({a}) }} }} }}"
                )
            }
            5 => {
                // Glue (concrete or generic) or `finally` handing the arena it holds in `self`
                // to `k.u` (decision 2966).
                let (u, kh, tr2) = self.reenter_items(held);
                let into = if self.chance(0.75) { &k } else { &k2 };
                let open = |inner: String| {
                    format!(
                        "with {k} = {kh}(1) {{ with {k2} = {kh}(2) {{ with {t} = {tr2}[{al}, {into}] {{ {used}{inner} }} }} }}"
                    )
                };
                match self.rng.below(3) {
                    0 => {
                        let wg = self.fresh("Wi");
                        self.items.push(format!(
                            "struct {wg}: destruct {{ a: Arena }} drop[k: {u}<Arena>] {{ let a = self.a; let z = k.u(a); () }}"
                        ));
                        open(format!("let {w} = {wg} {{ a: {a} }}; destroy[{k}] {w}; 0"))
                    }
                    1 => {
                        let g = self.fresh("Gi");
                        self.items.push(format!(
                            "struct {g}<T: forget>: destruct {{ v: T }} drop[k: {u}<T>] {{ let z = k.u(self.v); () }}"
                        ));
                        open(format!(
                            "let {w} = {g}<Arena> {{ v: {a} }}; destroy[{k}] {w}; 0"
                        ))
                    }
                    _ => {
                        let (ge, hh) = (self.fresh("Goi"), self.fresh("Hi"));
                        self.items
                            .push(format!("effect {ge} {{ tail op go() -> Int; }}"));
                        self.items.push(format!(
                            "handler {hh}[k: {u}<Arena>](a: Arena) for {ge} {{ tail go() {{ 1 }} finally {{ let a = self.a; let z = k.u(a); () }} }}"
                        ));
                        open(format!("with {h} = {hh}[{k}]({a}) {{ {h}.go() }}"))
                    }
                }
            }
            6 => {
                // Glue holding a borrow of `p`'s state across its arena field's release
                // (decision 2962), alone or in a value with one made over the glue's own `Alloc`
                // (decision 3080).
                let wg = self.fresh("Wi");
                let (caps, release, gl) = if self.chance(0.4) {
                    let two = self.two_arenas();
                    let release = format!(
                        "let y = arena[al](); let a = self.a; let s = {two} {{ a: a, b: y }}; destroy s"
                    );
                    (
                        format!("[p: {pk}, al: Alloc]"),
                        release,
                        format!("[{p}, {al}]"),
                    )
                } else {
                    let release = "let a = self.a; destroy a".to_string();
                    (format!("[p: {pk}]"), release, format!("[{p}]"))
                };
                let body = if held {
                    format!("let r = p.peek(); {release}; let m = *r")
                } else {
                    format!("let r = p.peek(); let m = *r; {release}")
                };
                self.items.push(format!(
                    "struct {wg}: destruct {{ a: Arena }} drop{caps} {{ {body}; () }}"
                ));
                open(format!(
                    "{used}let {w} = {wg} {{ a: {a} }}; destroy{gl} {w}; 0"
                ))
            }
            4 => {
                let (qe, dh) = (self.fresh("Qi"), self.fresh("Di"));
                let ch = self.catch_item();
                self.items
                    .push(format!("effect {qe} {{ once op a() -> Unit; }}"));
                // The clause releases the `with`'s value by `destroy` (2964), or without one
                // under a `forget` bound: a discarded `resume` value, or one owned on only some
                // paths where the throw ends it; or at the type `Arena` it fixes (3141).
                let clause = self.rng.pick(&[
                    "let r = resume k(()); destroy r; e.throw(\"x\")",
                    "resume k(()); e.throw(\"x\")",
                    "let r = resume k(()); if coin() { forget r; } else { () }; e.throw(\"x\")",
                    "let r = resume k(()); if false { destroy r; } else { () }; e.throw(\"x\")",
                    "let r = resume k(()); arena[al]()",
                ]);
                self.items.push(format!(
                    "handler {dh}[e: Throw, al: Alloc] for {qe} {{ once a() cont k {{ {clause} }} }}"
                ));
                let inner = format!(
                    "with {c} = {ch} {{ let {d} = with {h} = {dh}[{c}, {al}] {{ {h}.a(); {a} }}; forget {d}; () }}"
                );
                open(format!("{used}{}", hold(&p, &inner)))
            }
            8 => {
                // A `shared` clause holding a borrow of its own state (`&mut`, or `&` for the
                // neighbour) where the backing of its arena argument runs, which may perform on
                // the same instance: directly, handed with the borrow to a function, or from a
                // closure (decision 3250).
                let (u, ks, tr2) = (self.fresh("Ui"), self.fresh("KSi"), self.fresh("Tri"));
                self.items.push(format!(
                    "effect {u}<T> {{ tail op u(x: T) -> Int; tail op pk() -> Int; }}"
                ));
                self.items.push(Self::tr2_item(&tr2, &u));
                let (amp, qt) = if self.chance(0.7) {
                    ("&mut ", "&mut Int")
                } else {
                    ("&", "&Int")
                };
                let (body, op) = match self.rng.below(3) {
                    0 if held => (format!("let r = {amp}self.n; {use_x}; *r"), use_x),
                    0 => (
                        format!("let r = {amp}self.n; let m = *r; {use_x}; m"),
                        use_x,
                    ),
                    1 => {
                        let f = self.fresh("hsi");
                        self.items.push(format!(
                            "fn {f}(q: {qt}, x: Arena) -> Int {{ destroy x; *q }}"
                        ));
                        (format!("{f}({amp}self.n, x)"), "destroy x")
                    }
                    _ => (
                        format!(
                            "let g = |y: Arena| -> Int {{ let r = {amp}self.n; destroy y; *r }}; g(x)"
                        ),
                        "destroy x",
                    ),
                };
                self.items.push(format!(
                    "handler {ks}(mut n: Int) for {u}<Arena> shared {{ tail u(x: Arena) {{ {body} }} tail pk() {{ self.n }} }}"
                ));
                let into = if self.chance(0.75) { &k } else { &k2 };
                format!(
                    "with {k} = {ks}(1) {{ with {k2} = {ks}(2) {{ with {t} = {tr2}[{al}, {into}] {{ {}{k}.u({a}) }} }} }}",
                    given(op)
                )
            }
            9 => {
                // Code handing a borrow of `p`'s state, together with the arena it was handed,
                // to code that destroys the arena while it holds the borrow: a function's call,
                // a clause's, a `with` whose `finally` destroys its arena field (decision 3251).
                // The neighbour hands a borrow of a copy.
                let (g, f) = (self.fresh("hgi"), self.fresh("hfi"));
                self.items.push(format!(
                    "fn {g}(q: &Int, x: Arena) -> Int {{ destroy x; *q }}"
                ));
                let (pre, arg) = if held {
                    ("", "p.peek()")
                } else {
                    ("let r = p.peek(); let m = *r; ", "&m")
                };
                match self.rng.below(3) {
                    0 => {
                        self.items.push(format!(
                            "fn {f}[p: {pk}](x: Arena) -> Int {{ {pre}{g}({arg}, x) }}"
                        ));
                        open(format!("{used}{f}[{p}]({a})"))
                    }
                    1 => {
                        let (u, kh) = (self.fresh("Ui"), self.fresh("Ki"));
                        self.items
                            .push(format!("effect {u} {{ tail op u(x: Arena) -> Int; }}"));
                        self.items.push(format!(
                            "handler {kh}[p: {pk}] for {u} {{ tail u(x: Arena) {{ {pre}{g}({arg}, x) }} }}"
                        ));
                        open(format!("{used}with {k} = {kh}[{p}] {{ {k}.u({a}) }}"))
                    }
                    _ => {
                        let (ge, hh) = (self.fresh("Goi"), self.fresh("Hi"));
                        self.items
                            .push(format!("effect {ge} {{ tail op go() -> Int; }}"));
                        self.items.push(format!(
                            "handler {hh}(q: &Int, a: Arena) for {ge} {{ tail go() {{ *self.q }} finally {{ let a = self.a; destroy a; let v = *self.q; () }} }}"
                        ));
                        self.items.push(format!(
                            "fn {f}[p: {pk}](x: Arena) -> Int {{ {pre}with h = {hh}({arg}, x) {{ h.go() }} }}"
                        ));
                        open(format!("{used}{f}[{p}]({a})"))
                    }
                }
            }
            10 => {
                // The arena's backing runs inside code something carries to where a borrow of
                // `p` is held: a closure handed to a callee holding it across the callback, or
                // to a call the borrowing code makes; the arena's region capability given to a
                // callee holding it, or to an
                // instance entered under it; an instance holding the arena as a field (decision
                // 3351); and, in view, an instance holding it given to a callee holding the
                // borrow across its use (3352).
                let (f, g, u, v) = (
                    self.fresh("hci"),
                    self.fresh("gci"),
                    self.fresh("Uci"),
                    self.fresh("Vci"),
                );
                self.items
                    .push(format!("effect {u} {{ tail op u() -> Int; }}"));
                self.items
                    .push(format!("struct {v}: forget copy {{ x: Int }}"));
                let alloc_x = "let y = rc[x.alloc](5); let v = *y; destroy y; v";
                let in_x = |body: String| format!("let n = with x {{ {body} }}; destroy x; n");
                let (def, call) = match self.rng.below(7) {
                    0 => {
                        let body = hold("p", "let z = g()");
                        self.items.push(format!(
                            "fn {g}[p: {pk}](g: fn() -> Int) -> Int {{ {body} }}"
                        ));
                        let def = in_x(format!("{g}[p](|| -> Int {{ {alloc_x} }})"));
                        (
                            format!("fn {f}[p: {pk}](x: Arena) -> Int {{ {def} }}"),
                            format!("{f}[{p}]({a})"),
                        )
                    }
                    1 => {
                        self.items
                            .push(format!("fn {g}(g: fn() -> Int) -> Int {{ g() }}"));
                        let def = in_x(hold(
                            "p",
                            &format!("let z = {g}(|| -> Int {{ {alloc_x} }})"),
                        ));
                        (
                            format!("fn {f}[p: {pk}](x: Arena) -> Int {{ {def} }}"),
                            format!("{f}[{p}]({a})"),
                        )
                    }
                    // A deferred `Nursery` child allocating through `x` at the hold's
                    // suspension is retired with deferral (decision 13271).
                    2 | 3 => {
                        let body = hold("p", "let y = rc[a](5); destroy y");
                        self.items
                            .push(format!("fn {g}[p: {pk}, a: Alloc]() -> Int {{ {body} }}"));
                        let def = in_x(format!("{g}[p, x.alloc]()"));
                        (
                            format!("fn {f}[p: {pk}](x: Arena) -> Int {{ {def} }}"),
                            format!("{f}[{p}]({a})"),
                        )
                    }
                    4 => {
                        let ka = self.fresh("KAci");
                        self.items.push(format!(
                            "handler {ka}[a: Alloc] for {u} {{ tail u() {{ let y = rc[a](5); let v = *y; destroy y; v }} }}"
                        ));
                        let body = hold("p", "let z = k.u()");
                        let def = in_x(format!("with k = {ka}[x.alloc] {{ {body} }}"));
                        (
                            format!("fn {f}[p: {pk}](x: Arena) -> Int {{ {def} }}"),
                            format!("{f}[{p}]({a})"),
                        )
                    }
                    which => {
                        let ha = self.fresh("HAci");
                        self.items.push(format!(
                            "handler {ha}(a: Arena) for {u} {{ tail u() {{ let r = alloc_ref(self.a, {v} {{ x: 5 }}); r.x }} finally {{ let a = self.a; destroy a }} }}"
                        ));
                        let body = hold("p", "let z = k.u()");
                        if which == 5 {
                            let def = format!("with k = {ha}(x) {{ {body} }}");
                            (
                                format!("fn {f}[p: {pk}](x: Arena) -> Int {{ {def} }}"),
                                format!("{f}[{p}]({a})"),
                            )
                        } else {
                            let def = format!("fn {f}[p: {pk}, k: {u}]() -> Int {{ {body} }}");
                            (def, format!("with {h} = {ha}({a}) {{ {f}[{p}, {h}]() }}"))
                        }
                    }
                };
                self.items.push(def);
                open(format!("{cold}{call}"))
            }
            _ => {
                let (u, kh) = (self.fresh("Runi"), self.fresh("Ki"));
                self.items.push(format!(
                    "effect {u} {{ tail op run(f: fn() -> Int) -> Int; }}"
                ));
                let body = hold("p", "let z = f()");
                self.items.push(format!(
                    "handler {kh}[p: {pk}] for {u} {{ tail run(f: fn() -> Int) {{ {body} }} }}"
                ));
                format!(
                    "with {p} = {inst}(1) {{ with {k} = {kh}[{p}] {{ {k}.run(|| -> Int {{ let {w} = {p}.peek(); *{w} }}) }} }}"
                )
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Declares `struct Two: forget { a: Arena, b: Arena }`: its name.
    fn two_arenas(&mut self) -> String {
        let two = self.fresh("Twoi");
        self.items
            .push(format!("struct {two}: forget {{ a: Arena, b: Arena }}"));
        two
    }

    /// Declares `U<T>` (`u(x: T)`, `pk()`), `K` for `U<Arena>`, whose `u` holds `&self.n`
    /// across destroying its arena if `held`, and `Tr2[up, k: U<Arena>]`, an allocator whose
    /// clauses perform `k.pk()`: their names.
    fn reenter_items(&mut self, held: bool) -> (String, String, String) {
        let (u, kh, tr2) = (self.fresh("Ui"), self.fresh("Ki"), self.fresh("Tri"));
        self.items.push(format!(
            "effect {u}<T> {{ tail op u(x: T) -> Int; tail op pk() -> Int; }}"
        ));
        let body = if held {
            "let r = &self.n; destroy x; *r"
        } else {
            "let r = &self.n; let m = *r; destroy x; m"
        };
        self.items.push(format!(
            "handler {kh}(mut n: Int) for {u}<Arena> {{ tail u(x: Arena) {{ {body} }} tail pk() {{ self.n }} }}"
        ));
        self.items.push(Self::tr2_item(&tr2, &u));
        (u, kh, tr2)
    }

    /// `Tr2[up, k: U<Arena>]` named `tr2`, an allocator whose clauses perform `k.pk()`.
    fn tr2_item(tr2: &str, u: &str) -> String {
        format!(
            "handler {tr2}[up: Alloc, k: {u}<Arena>] for Alloc region up {{ tail alloc(l: Layout) {{ let r = k.pk(); up.alloc(l) }} tail free(m: Mem[_]) {{ let r = k.pk(); up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        )
    }
    /// Drop glue (or a handler's `finally`) moving a field typed by a non-`copy` type parameter
    /// (`t: T` or `t: Option<T>`) out of `self` into a local, releasing the owner field (an
    /// `Arena` or `Pool`), then destroying the local; or matching `self.t: Option<T>` in place
    /// after the release; instantiated at a box in the owner's region (R-Escape at the use,
    /// decision 3021; region-liveness). The neighbour destroys the value first.
    fn generic_local_after_release(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, w, o) = (self.fresh("Pgl"), self.fresh("Wgl"), self.fresh("ogl"));
        let (own, make) = if self.chance(0.5) {
            ("Arena", "arena")
        } else {
            ("Pool", "pool")
        };
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        let option = self.chance(0.5);
        let (fty, ty, val) = if option {
            (
                "Option<T>",
                format!("Box[{o}] {p}"),
                format!("Some<Box[{o}] {p}>(c)"),
            )
        } else {
            ("T", format!("Box[{o}] {p}"), "c".to_string())
        };
        let kill = if option {
            "match t { Some(x) => { destroy x }, None => () }"
        } else {
            "destroy t"
        };
        let rel = "let o = self.o; destroy o";
        let body = match self.rng.below(3) {
            0 => format!("let t = self.t; {rel}; {kill}"),
            1 if option => {
                format!("{rel}; match self.t {{ Some(x) => {{ destroy x }}, None => () }}")
            }
            _ => format!("let t = self.t; {kill}; {rel}"),
        };
        let mk = format!(
            "let {o} = {make}[{al}](); let c = with {o} {{ new[{o}.alloc] {p} {{ x: 2 }} }}; "
        );
        let code = if self.chance(0.6) {
            self.items.push(format!(
                "struct {w}<T>: destruct {{ h: Option<Gen[home] {p}>, t: {fty}, o: {own} }} drop {{ {body} }}"
            ));
            format!(
                "{{ {mk}let s = {w}<{ty}> {{ h: None<Gen[{o}] {p}>, t: {val}, o: {o} }}; destroy s; 0 }}"
            )
        } else {
            let (ge, k) = (self.fresh("Ggl"), self.fresh("kgl"));
            self.items
                .push(format!("effect {ge} {{ tail op get() -> Int; }}"));
            self.items.push(format!(
                "handler {w}<T: destruct>(t: {fty}, o: {own}) for {ge} {{ tail get() {{ 1 }} finally {{ {body} }} }}"
            ));
            format!("{{ {mk}with {k} = {w}<{ty}>({val}, {o}) {{ {k}.get() }} }}")
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    // ------------------------------------------------------------ continuation owners

    /// A continuation or queue crossing a boundary (decision 145, R-ContCapture): an op
    /// parameter or result (foreign: `resume`, `cancel` or `push` of it is rejected), `resume`
    /// or `push` in a function, closure or drop glue, a handler field initialised with a
    /// non-fresh queue, a clause handing out its own continuation in a queue, a foreign queue
    /// stored into `self` in `finally`. Fresh and own values are the neighbours
    /// (A-op-returns-queue, A-handler-struct-fresh, A-finally-refill-field,
    /// A-with-tail-returns-queue).
    fn cont_boundary(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Park");
        let q = QUEUE;
        let (hn, pn) = (self.fresh("h"), self.fresh("p"));
        let g = self.guard();
        match self.rng.below(7) {
            0 => {
                let (eff, keep, p) = (self.fresh("Give"), self.fresh("Keep"), self.fresh("Pg"));
                self.items
                    .push(format!("effect {eff} {{ tail op give(q: {q}) -> Unit; }}"));
                let body = self.rng.pick(&[
                    "let k = pop(x); push(self.q, k); drop_empty(x)",
                    "let k = pop(x); resume k(()); drop_empty(x)",
                    "let k = pop(x); cancel k; drop_empty(x)",
                    "drop_empty(x)",
                ]);
                self.items.push(format!(
                    "handler {keep}(mut q: {q}) for {eff} {{ tail give(x: {q}) {{ {body} }} finally {{ drop_empty(self.q) }} }}"
                ));
                let clause = if self.chance(0.6) {
                    "let q: Queue[Unit, once] = queue(); push(q, k); g.give(q)"
                } else {
                    "g.give(queue()); resume k(())"
                };
                self.items.push(format!(
                    "handler {p}[g: {eff}] for Park {{ once park() cont k {{ {clause} }} }}"
                ));
                out.push(format!(
                    "with {hn} = {keep}(queue()) {{ with {pn} = {p}[{hn}] {{ {pn}.park() }} }}{g};"
                ));
            }
            1 => {
                let (eff, z, p) = (self.fresh("Stash"), self.fresh("Z"), self.fresh("Pz"));
                self.items.push(format!(
                    "effect {eff} {{ tail op put(k: Cont[Unit, once]) -> Unit; }}"
                ));
                let body = self
                    .rng
                    .pick(&["resume k(())", "cancel k", "push(self.q, k)"]);
                self.items.push(format!(
                    "handler {z}(mut q: {q}) for {eff} {{ tail put(k: Cont[Unit, once]) {{ {body} }} finally {{ drop_empty(self.q) }} }}"
                ));
                self.items.push(format!(
                    "handler {p}[z: {eff}] for Park {{ once park() cont k {{ z.put(k) }} }}"
                ));
                out.push(format!(
                    "with {hn} = {z}(queue()) {{ with {pn} = {p}[{hn}] {{ {pn}.park() }} }}{g};"
                ));
            }
            2 => {
                let (eff, m, p) = (self.fresh("Mk"), self.fresh("M"), self.fresh("Pm"));
                self.queue_maker(&eff, &m);
                let src = if self.chance(0.6) {
                    "m.mk()"
                } else {
                    "queue()"
                };
                self.items.push(format!(
                    "handler {p}[m: {eff}] for Park {{ once park() cont k {{ let q: {q} = {src}; push(q, k); let j = pop(q); resume j(()); drop_empty(q) }} }}"
                ));
                let x = self.fresh("qm");
                let o = self.open_with(format!("with {hn} = {m}"));
                let mut body = vec![format!("let {x} = {hn}.mk();"), format!("drop_empty({x});")];
                body.extend(self.hole_filler(d));
                body.push(format!("with {pn} = {p}[{hn}] {{ {pn}.park() }};"));
                self.close_with(o, body, None, out);
            }
            3 => {
                let s = self.fresh("SchR");
                let push = "push(self.q, k)".to_string();
                let (park, fin) = match self.rng.below(5) {
                    0 => {
                        let f = self.fresh("go_k");
                        self.items.push(format!(
                            "fn {f}(k: Cont[Unit, once]) -> Unit {{ resume k(()) }}"
                        ));
                        (
                            push,
                            format!("let q = self.q; let k = pop(q); {f}(k); drop_empty(q)"),
                        )
                    }
                    1 => (
                        push,
                        "let q = self.q; let k = pop(q); let go = |c: Cont[Unit, once]| -> Unit { resume c(()) }; go(k); drop_empty(q)".into(),
                    ),
                    2 => {
                        let dq = self.fresh("DQ");
                        self.items.push(format!(
                            "struct {dq}: destruct {{ q: {q} }} drop {{ let k = pop(self.q); resume k(()); drop_empty(self.q) }}"
                        ));
                        (push, format!("let d = {dq} {{ q: self.q }}; destroy d"))
                    }
                    3 => {
                        let f = self.fresh("stash_k");
                        self.items.push(format!(
                            "fn {f}(q: &mut {q}, k: Cont[Unit, once]) -> Unit {{ push(*q, k) }}"
                        ));
                        (
                            format!("{f}(&mut self.q, k)"),
                            RESUME_PARKED.into(),
                        )
                    }
                    _ => {
                        self.need("DQe");
                        (
                            push,
                            "let k = pop(self.q); resume k(()); let d = DQe { q: self.q }; destroy d"
                                .into(),
                        )
                    }
                };
                self.items.push(format!(
                    "handler {s}(mut q: {q}) for Park {{ once park() cont k {{ {park} }} finally {{ {fin} }} }}"
                ));
                out.push(format!(
                    "with {hn} = {s}(queue()) {{ {hn}.park(); event(\"{hn}\") }}{g};"
                ));
            }
            4 if self.chance(0.3) => {
                // A clause hands a queue holding its own continuation to a new handler
                // (R-cont-handler-arg, -struct-arg).
                self.need("Nop");
                let (keep, p) = (self.fresh("KeepQ"), self.fresh("Pk"));
                let arg = if self.chance(0.4) {
                    self.need("SQ");
                    self.items.push(format!(
                        "handler {keep}(mut s: SQ) for Nop {{ tail nop() {{ () }} finally {{ {RESUME_PARKED_SQ} }} }}"
                    ));
                    "SQ { q: q, n: 1 }"
                } else {
                    self.items.push(format!(
                        "handler {keep}(mut q: {q}) for Nop {{ tail nop() {{ () }} finally {{ {RESUME_PARKED} }} }}"
                    ));
                    "q"
                };
                self.items.push(format!(
                    "handler {p} for Park {{ once park() cont k {{ let q: {q} = queue(); push(q, k); with h = {keep}({arg}) {{ h.nop() }} }} }}"
                ));
                out.push(format!(
                    "with {pn} = {p} {{ {pn}.park(); event(\"{pn}\") }}{g};"
                ));
            }
            4 => {
                // A handler field starts with a fresh queue (`queue()`, a `queue()` local) or
                // a foreign one (a call or op result: R-handler-queue-call-arg).
                let s = self.fresh("SchF");
                let st = self.chance(0.3);
                if st {
                    self.need("SQ");
                    self.items.push(format!(
                        "handler {s}(mut s: SQ) for Park {{ once park() cont k {{ push(self.s.q, k) }} finally {{ {RESUME_PARKED_SQ} }} }}"
                    ));
                } else {
                    self.items.push(format!(
                        "handler {s}(mut q: {q}) for Park {{ once park() cont k {{ push(self.q, k) }} finally {{ {RESUME_PARKED} }} }}"
                    ));
                }
                let (mut open, mut close) = (String::new(), "");
                let qa = match self.rng.below(4) {
                    0 => "queue()".to_string(),
                    1 => {
                        let l = self.fresh("qf");
                        out.push(format!("let {l}: {q} = queue();"));
                        l
                    }
                    2 => {
                        self.need("mk_q");
                        "mk_q()".to_string()
                    }
                    _ => {
                        let (eff, m, mn) = (self.fresh("Mk"), self.fresh("M"), self.fresh("m"));
                        self.queue_maker(&eff, &m);
                        open = format!("with {mn} = {m} {{ ");
                        close = " }";
                        format!("{mn}.mk()")
                    }
                };
                let arg = if st {
                    format!("SQ {{ q: {qa}, n: 1 }}")
                } else {
                    qa
                };
                out.push(format!(
                    "{open}with {hn} = {s}({arg}) {{ {hn}.park(); event(\"{hn}\") }}{close}{g};"
                ));
            }
            5 => {
                // What a clause hands to the `with`: its own continuation in a queue
                // (R-cont-with-result), or a fresh queue.
                let (h, eff) = (self.fresh("Out"), self.fresh("Ho"));
                let body = match self.rng.weighted(&[3, 1, 1, 1, 1, 1]) {
                    0 => {
                        self.items.push(format!(
                            "handler {h} for Park {{ once park() cont k {{ let q: {q} = queue(); push(q, k); q }} }}"
                        ));
                        format!("{pn}.park(); queue()")
                    }
                    1 => {
                        self.items.push(format!(
                            "handler {h} for Park {{ once park() cont k {{ resume k(()) }} }}"
                        ));
                        format!("{pn}.park(); queue()")
                    }
                    2 => {
                        self.items.push(format!(
                            "handler {h} for Park {{ once park() cont k {{ cancel k; queue() }} }}"
                        ));
                        format!("{pn}.park(); queue()")
                    }
                    3 => {
                        self.items
                            .push(format!("effect {eff} {{ raise op stop() -> !; }}"));
                        self.items.push(format!(
                            "handler {h} for {eff} {{ raise stop() {{ let q: {q} = queue(); q }} }}"
                        ));
                        format!("{pn}.stop()")
                    }
                    4 => {
                        self.items
                            .push(format!("effect {eff} {{ fallible op f() -> Unit; }}"));
                        self.items.push(format!(
                            "handler {h} for {eff} {{ fallible f() {{ abort(queue()) }} }}"
                        ));
                        format!("{pn}.f(); queue()")
                    }
                    _ => {
                        self.items
                            .push(format!("effect {eff} {{ tail op a() -> Unit; }}"));
                        self.items.push(format!(
                            "handler {h} for {eff} {{ tail a() {{ event(\"{h}\") }} }}"
                        ));
                        format!("let q: {q} = queue(); {pn}.a(); q")
                    }
                };
                let x = self.fresh("qo");
                out.push(format!(
                    "let {x}: {q} = with {pn} = {h} {{ {body} }}{g}; drop_empty({x});"
                ));
            }
            _ => {
                // `finally` refills `self.q` with a foreign queue (R-finally-store-foreign-queue)
                // or a fresh one (A-finally-refill-field).
                let (eff, m, s, mn) = (
                    self.fresh("Mk"),
                    self.fresh("M"),
                    self.fresh("SchS"),
                    self.fresh("m"),
                );
                self.queue_maker(&eff, &m);
                let st = match self.rng.below(3) {
                    0 => "queue()",
                    1 => {
                        self.need("mk_q");
                        "mk_q()"
                    }
                    _ => "m.mk()",
                };
                self.items.push(format!(
                    "handler {s}[m: {eff}](mut q: {q}) for Park {{ once park() cont k {{ push(self.q, k) }} finally {{ let k = pop(self.q); resume k(()); let q = self.q; drop_empty(q); self.q = {st}; drop_empty(self.q) }} }}"
                ));
                out.push(format!(
                    "with {mn} = {m} {{ with {hn} = {s}[{mn}](queue()) {{ {hn}.park() }} }}{g};"
                ));
            }
        }
    }

    // ------------------------------------------------------------ migration

    /// A borrow into an `Rc` or an `affine` struct live across a `WorkStealing` suspension,
    /// passed to a helper that suspends, or captured by a task of a `TExec`
    /// (R-migrate-borrow-into-rc, -param-referent, R-spawn-borrow-into-affine).
    /// `LocalExecutor` is the neighbour.
    fn migrate_borrow(&mut self, out: &mut Vec<String>) {
        let v = self.simple_int().code;
        let (c, r) = (self.fresh("c"), self.fresh("r"));
        let cap = if self.chance(0.5) {
            self.cap(CapK::Alloc)
        } else {
            None
        };
        let (mk, borrow) = if let Some(cap) = cap {
            self.need("P");
            (
                format!("let {c} = rc[{cap}](P {{ x: {v} }});"),
                format!("let {r} = &(*{c}).x;"),
            )
        } else {
            self.need("AF");
            (
                format!("let {c} = AF {{ v: {v} }};"),
                format!("let {r} = &{c}.v;"),
            )
        };
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        if self.chance(0.25)
            && let Some(ex) = self.texec(&al)
        {
            let n = self.fresh("n");
            out.push(mk);
            out.push(borrow);
            let g = self.guard();
            out.push(format!(
                "with {n} = {ex} {{ {n}.spawn(|| -> Unit {{ let x = *{r}; () }}) }}{g};"
            ));
            return;
        }
        let io = self.fresh("io");
        let (io, exec) = self.exec_io(&io, 0.85);
        let tail = match self.rng.below(3) {
            0 => format!("{io}.readable(); *{r}"),
            1 => {
                let f = self.fresh("f");
                format!("let {f} = || -> Int {{ *{r} }}; {io}.readable(); {f}()")
            }
            _ => {
                self.need("wait_ref");
                format!("wait_ref[{io}]({r})")
            }
        };
        let g = self.guard();
        let code = Self::exec_under(&io, exec, &format!("{mk} {borrow} {tail}")) + &g;
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// The program's first function reads its borrow parameter first in a `loop` that then
    /// suspends (`spin_ref`): the back edge holds the referent across the suspension, which
    /// migrates with probability 0.95, refused where the referent is `affine` (0.9)
    /// (R-migrate-loop-first-param-referent, A-migrate-loop-first-param-portable; decision
    /// 12170: liveness lost the first function's first loop position). The odds are high since
    /// the co-drawn statements refuse most programs: at 0.85 and 0.5 a 6000-program sweep of the
    /// unfixed checker drew no unsound one.
    fn migrate_loop_first(&mut self, out: &mut Vec<String>) {
        self.need_first("spin_ref");
        let v = self.simple_int().code;
        let c = self.fresh("c");
        let (lit, field) = if self.chance(0.9) {
            self.need("AF");
            (format!("AF {{ v: {v} }}"), "v")
        } else {
            self.need("N");
            (format!("N {{ x: {v} }}"), "x")
        };
        let io = self.fresh("io");
        let (io, exec) = self.exec_io(&io, 0.95);
        let g = self.guard();
        let body = format!("let {c} = {lit}; spin_ref[{io}](&{c}.{field}, 0)");
        let code = Self::exec_under(&io, exec, &body) + &g;
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Drop glue that suspends on the executor its destroyer supplies (`destroy[mv] d`, through
    /// a callee `kill_dm[mv]` or the glue's own callee `wait`): `main`'s, so every frame up to
    /// `main`'s `with` moves, destroyed while an `Rc` is live (R-migrate-glue-token-later's
    /// executor form); or glue that installs a `LocalExecutor` (the neighbour).
    fn migrate_glue(&mut self, out: &mut Vec<String>) {
        let Some(mv) = self.cap(CapK::Mv) else {
            return;
        };
        let Some(rc) = self.hole_rc(out) else {
            return;
        };
        let s = self.rng.pick(&["DM", "DM", "DMW", "DML"]);
        self.need(s);
        let caps = if s == "DML" {
            String::new()
        } else {
            format!("[{mv}]")
        };
        if s == "DM" && self.chance(0.3) {
            self.need("kill_dm");
            let g = self.guard();
            out.push(format!("kill_dm{caps}(DM {{}}){g};"));
        } else {
            let dn = self.fresh("dm");
            out.push(format!("let {dn} = {s} {{}};"));
            out.push(format!("destroy{caps} {dn};"));
        }
        self.bind_int(out, "x", format!("*{rc}"));
    }

    /// An extern whose body may move the task, called while an `Rc` is live; one whose body
    /// holds an `Rc` across a helper that may; one whose body installs a handler whose clause
    /// may, returning an `Rc` or an `Int` through it (R-extern-migrates-caller-holds,
    /// R-extern-body-callee-migrates, R-extern-body-answer-migrates; decision 311). The extern
    /// that suspends inside while a deferred child is pending (A-spawn-pending-extern-suspends,
    /// decision 472) is retired with deferral (decision 13271).
    fn migrate_extern(&mut self, out: &mut Vec<String>) {
        let x = self.fresh("ext");
        let wait = self.inline_wait("io", 0.85);
        let v = self.simple_int().code;
        let call = match self.rng.below(3) {
            0 => {
                let rc = self.hole_rc(out);
                self.items.push(format!(
                    "extern \"C\" fn {x}(n: Int) -> Int {{ {wait}; n }}"
                ));
                match rc {
                    Some(rc) => format!("{x}({v}) +% *{rc}"),
                    None => format!("{x}({v})"),
                }
            }
            1 => {
                self.need("Fixed");
                let h = self.fresh("hop");
                self.items.push(format!("fn {h}() -> Unit {{ {wait} }}"));
                self.items.push(format!(
                    "extern \"C\" fn {x}(n: Int) -> Int {{ with al = Fixed(array_repeat(0u8, 65536), 0usize) {{ let r = rc[al](n); {h}(); *r }} }}"
                ));
                format!("{x}({v})")
            }
            _ => {
                let (e, h) = (self.fresh("Ex"), self.fresh("Hx"));
                let val = if self.chance(0.5) {
                    "rc[fa](n)"
                } else {
                    "n +% 1"
                };
                self.items
                    .push(format!("effect {e} {{ once op a() -> Unit; }}"));
                self.need("FrameA");
                self.items.push(format!(
                    "handler {h}[fa: Alloc] for {e} {{ once a() cont k {{ let r = resume k(()); {wait}; r }} }}"
                ));
                self.items.push(format!(
                    "extern \"C\" fn {x}(n: Int) -> Int {{ let c = with fa = FrameA(array_repeat(0u8, 65536), 0usize) {{ with h = {h}[fa] {{ h.a(); {val} }} }}; n }}"
                ));
                format!("{x}({v})")
            }
        };
        self.let_val(out, Ty::Int, Val::int(call), 0.0);
    }

    /// An `on_abort` block that `replace`s, writes or lends `&mut` a box its guarded expression
    /// borrowed a field of into an outer local, then reads through the local, in the block or
    /// after the `with`: the guard ends that loan on the abort path, and a replaced box's old
    /// value is destroyed (R-guard-replace-then-use, R-guard-replace-use-after,
    /// R-guard-write-then-use-kernel; decision 703); or `replace`s through an `&mut` the guarded
    /// expression re-pointed at that box (R-guard-rebound-replace-then-use, decision 705); or
    /// the borrow is stored by an inner guard, and the outer guard or the code after the `with`
    /// `replace`s the box (R-guard-inner-store-replace-use-after, R-guard-store-replace-after;
    /// decision 709). The neighbours borrow the other field or another box, leave the box alone,
    /// or only read through the re-pointed `&mut`.
    fn guard_loan_end(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(_)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        self.need("GE");
        let v = self.simple_int().code;
        let (b, b2, s, r) = (
            self.fresh("lb"),
            self.fresh("lb"),
            self.fresh("ls"),
            self.fresh("lr"),
        );
        let (m, y, c) = (self.fresh("lm"), self.fresh("ly"), self.fresh("c"));
        let h = self.catch_item();
        let mk = format!("new[{al}] GE {{ hp: {v}, atk: 0 }}");
        let replace = format!("let {m} = replace(&mut {b}, {mk}); destroy {m};");
        let write = match self.rng.below(2) {
            0 => format!("{b}.hp = 2;"),
            _ => format!("let {m} = &mut {b}.hp; *{m} = 2;"),
        };
        let read = format!("let {y} = *{r};");
        // Re-pointing `mm` in the guarded expression: the guard then writes `b` through it.
        let mm = self.fresh("lmm");
        let rebind = format!("{mm} = &mut {b}; ");
        let none = String::new;
        // `stored`: an inner guard on the throw takes the borrow, not the guarded expression.
        let (pre, lent, guard, after, stored) = match if self.chance(self.sloppy) {
            self.rng.below(7)
        } else {
            7 + self.rng.below(7)
        } {
            0 => (
                none(),
                format!("{b}.hp"),
                format!("{replace} {read}"),
                none(),
                false,
            ),
            1 => (none(), format!("{b}.hp"), replace, read, false),
            2 => (
                none(),
                format!("{b}.hp"),
                format!("{write} {read}"),
                none(),
                false,
            ),
            3 => (
                rebind,
                format!("{b}.hp"),
                format!("let {m} = replace({mm}, {mk}); destroy {m}; {read}"),
                none(),
                false,
            ),
            4 => (
                none(),
                format!("{b}.hp"),
                format!("{replace} {read}"),
                none(),
                true,
            ),
            5 => (none(), format!("{b}.hp"), replace, read, true),
            6 => (
                none(),
                format!("{b}.hp"),
                none(),
                format!("{replace} {read}"),
                true,
            ),
            7 => (
                none(),
                format!("{b}.atk"),
                format!("{write} {read}"),
                none(),
                false,
            ),
            8 => (
                none(),
                format!("{b2}.hp"),
                format!("{replace} {read}"),
                none(),
                false,
            ),
            9 => (none(), format!("{b2}.hp"), replace, read, false),
            10 => (
                rebind,
                format!("{b}.hp"),
                format!("let {m} = {mm}.hp; {read}"),
                none(),
                false,
            ),
            11 => (none(), format!("{b2}.hp"), replace, read, true),
            12 => (
                none(),
                format!("{b2}.hp"),
                none(),
                format!("{replace} {read}"),
                true,
            ),
            _ => (none(), format!("{b}.hp"), read, none(), false),
        };
        let guarded = if stored {
            format!("{c}.throw(\"g\") on_abort {{ {r} = &{lent}; }}")
        } else {
            format!("{{ {pre}{r} = &{lent}; {c}.throw(\"g\") }}")
        };
        out.push(format!(
            "{{ let {b} = {mk}; let {b2} = {mk}; let {s} = 0; let {r} = &{s}; let {mm} = &mut {b2}; with {c} = {h} {{ {guarded} on_abort {{ {guard} () }}; }}; {after} destroy {b}; destroy {b2}; () }};"
        ));
    }

    /// An `on_abort` block that writes through an `&mut` its guarded expression re-points at
    /// storage (a field of an `N` local) a task the expression hands a `TExec` reads, the
    /// executor's body having yielded so that it runs beside the task
    /// (R-spawn-guard-rebound-write; decision 706). The neighbours re-point it at storage the
    /// task does not read, or only read through it (A-spawn-guard-rebound-write-other,
    /// A-spawn-guard-rebound-read-only).
    fn guard_rebound_race(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let Some(ex) = self.texec(&al) else {
            return;
        };
        self.need("N");
        let (i, j, k) = (self.fresh("ri"), self.fresh("rj"), self.fresh("rk"));
        let (m, n, both) = (self.fresh("rm"), self.fresh("rn"), self.fresh("both"));
        self.items
            .push(format!("fn {both}(a: Unit, b: Unit) -> Unit {{ () }}"));
        let (target, guard) = match if self.chance(self.sloppy) {
            0
        } else {
            1 + self.rng.below(2)
        } {
            0 => (&i, format!("*{m} = 5;")),
            1 => (&k, format!("*{m} = 5;")),
            _ => (&i, format!("let z = *{m}; ()")),
        };
        let (tc, wrap) = self.abort_target();
        let o = self.open_target(&tc, wrap);
        let inner = vec![format!(
            "{both}({{ {m} = &mut {target}.x; () }}, {both}({n}.spawn(|| -> Unit {{ let y = {i}.x; () }}), {tc}.throw(\"g\"))) on_abort {{ {guard} }};"
        )];
        let mut body = Vec::new();
        self.close_opt(o, inner, &mut body);
        out.push(format!(
            "{{ let {i} = N {{ x: 0 }}; let {j} = N {{ x: 0 }}; let {k} = N {{ x: 0 }}; let {m} = &mut {j}.x; with {n} = {ex} {{ {n}.yield_now(); {} () }}; () }};",
            body.join(" "),
        ));
    }

    /// A clause that suspends on the executor its handler is installed with (`main`'s, through
    /// `wait` or directly), performed while an `Rc` is live: every frame up to `main`'s `with`
    /// moves (the executor form of R-migrate-tail-clause, whose `tail` clause moved the task in
    /// place, decision 13640; a `tail` clause cannot suspend on a capability, R-Conform, so the
    /// clause is `once`, shielded); or one that suspends on a `LocalExecutor` or does neither
    /// (the neighbours). Or a `tail` clause of a canonical handler installing `WorkStealing` or
    /// a `LocalExecutor`, or doing neither, its op performed on a `canon` installation
    /// (R-canon-bound-migrate-callee: a scheduling point under a canonical installation).
    fn migrate_clause(&mut self, out: &mut Vec<String>) {
        let Some(rc) = self.hole_rc(out) else {
            return;
        };
        let hn = self.fresh("h");
        let g = self.guard();
        if self.chance(0.3) {
            let clause = match self.rng.below(5) {
                1 => "with io = LocalExecutor { io.readable() }",
                4 => "()",
                _ => "with io = WorkStealing { io.readable() }",
            };
            let (tc, h, i) = (self.fresh("Tc"), self.fresh("Hc"), self.fresh("i"));
            self.items.push(format!(
                "effect {tc}<Self_> {{ tail op t(x: &Self_) -> Unit; }}"
            ));
            self.items.push(format!(
                "handler {h} for {tc}<Int> {{ tail t(x: &Int) {{ {clause} }} }}"
            ));
            self.items.push(format!("canon {tc}<Int> = {h};"));
            out.push(format!("let {i} = 0;"));
            out.push(format!(
                "with {hn} = canon {tc}<Int> {{ {hn}.t(&{i}) }}{g};"
            ));
        } else {
            let (tm, h) = (self.fresh("Tmo"), self.fresh("Hm"));
            let mv = match self.rng.below(4) {
                0 | 1 => self.cap(CapK::Mv),
                _ => None,
            };
            let (caps, args, wait) = match &mv {
                Some(mv) if self.chance(0.3) => {
                    self.need("wait");
                    ("[io: Io]", format!("[{mv}]"), "shield { wait[io]() }; ")
                }
                Some(mv) => ("[io: Io]", format!("[{mv}]"), "shield { io.readable() }; "),
                None if self.chance(0.5) => (
                    "",
                    String::new(),
                    "with io = LocalExecutor { io.readable() }; ",
                ),
                None => ("", String::new(), ""),
            };
            self.items
                .push(format!("effect {tm} {{ once op t() -> Unit; }}"));
            self.items.push(format!(
                "handler {h}{caps} for {tm} shared {{ once t() cont k {{ {wait}resume k(()) }} }}"
            ));
            let perform = if self.chance(0.3) {
                let u = self.fresh("use_tmo");
                self.items
                    .push(format!("fn {u}[c: {tm}]() -> Unit {{ c.t() }}"));
                format!("{u}[{hn}]()")
            } else {
                format!("{hn}.t()")
            };
            out.push(format!("with {hn} = {h}{args} {{ {perform} }}{g};"));
        }
        self.bind_int(out, "x", format!("*{rc}"));
    }

    /// The body of a `with` migrates while its handler's `finally` needs an `Rc` field or an
    /// exclusive Δ_inst token (R-migrate-finally-captures).
    fn migrate_finally(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Xe");
        let io = self.fresh("io");
        let wait = self.executor_wait(&io, 0.85);
        let gn = self.fresh("g");
        let g = self.fresh("Gm");
        let v = self.simple_int().code;
        if self.chance(0.5)
            && let (Some(fr), Some(al)) = (self.cap(CapK::Free), self.cap(CapK::Alloc))
        {
            self.items.push(format!(
                "handler {g}[f: Free](c: Rc[_] Int) for Xe shared {{ tail x() {{ () }} finally {{ let v = *self.c; let c = self.c; destroy c; () }} }}"
            ));
            let o = self.open_with(format!("with {gn} = {g}[{fr}](rc[{al}]({v}))"));
            let mut body = self.hole_filler(d);
            body.push(format!("{wait};"));
            if self.chance(0.3) {
                body.push(format!("{gn}.x();"));
            }
            self.close_with(o, body, None, out);
        } else {
            self.need("Ep");
            let he = if self.chance(0.8) { "HEp" } else { "HEpS" };
            self.need(he);
            self.items.push(format!(
                "handler {g}[e: Ep] for Xe shared {{ tail x() {{ () }} finally {{ e.ping() }} }}"
            ));
            let hn = self.fresh("h");
            let o = self.open_with(format!("with {hn} = {he}({v})"));
            let mut body = self.hole_filler(d);
            body.push(format!("with {gn} = {g}[{hn}] {{ {wait} }};"));
            self.close_with(o, body, None, out);
        }
    }

    /// A token later code resolves lexically, exclusive or `shared`, around a migration point:
    /// a `Free` handler reclaiming a box, an `Fs` handler running a `File`'s drop glue or a
    /// canonical consumer. The value is live across the point, made after it, made in a
    /// closure, a guard or a `finally`, or destroyed before it (the neighbour); or the token is
    /// named after the point under a local that shadows it there (R-migrate-box-free-token and
    /// its variants).
    fn migrate_implicit(&mut self, out: &mut Vec<String>) {
        let shared = if self.chance(0.2) { " shared" } else { "" };
        let (io, c, h) = (self.fresh("io"), self.fresh("c"), self.fresh("Hx"));
        let wait = format!("{};", self.executor_wait(&io, 0.85));
        let v = self.simple_int().code;
        let free_side = (self.chance(0.5))
            .then(|| self.cap(CapK::Free).zip(self.cap(CapK::Alloc)))
            .flatten();
        let file = free_side.is_none();
        let (header, mk, ty, perform, eff) = match free_side {
            Some((fr, al)) => {
                self.need("N");
                self.items.push(format!(
                    "handler {h}[b: Free] for Free region b{shared} {{ tail free(p: Mem[_]) {{ event(\"{h}\"); b.free(p) }} }}"
                ));
                let mk = format!("new[{al}] N {{ x: {v} }}");
                (
                    format!("with {c} = {h}[{fr}]"),
                    mk,
                    "Box[_] N",
                    // The token frees a block of its region; `al` serves the same region. Only
                    // `unsafe` code makes a request (decision 653).
                    Some(format!("free({al}.alloc(unsafe {{ layout_of<Int>() }}))")),
                    "Free",
                )
            }
            None => {
                self.need("File");
                self.items.push(fs_log(&h, shared));
                (
                    format!("with {c} = {h}"),
                    format!("File {{ fd: {v} }}"),
                    "File",
                    None,
                    "Fs",
                )
            }
        };
        let (x, k) = (self.fresh("x"), self.fresh("k"));
        let throw = match self.cap(CapK::Throw) {
            Some(t) => format!("if coin() {{ {t}.throw(\"m\") }} else {{ () }}"),
            None => "()".into(),
        };
        let body = match self.rng.below(8) {
            0 => format!("let {x} = {mk}; {wait} destroy {x};"),
            1 => format!("{wait} let {x} = {mk}; destroy {x};"),
            2 => format!("let {x} = {mk}; destroy {x}; {wait}"),
            3 => format!("{wait} let {k} = || -> Unit {{ let {x} = {mk}; destroy {x} }}; {k}();"),
            4 => format!("{{ {wait} {throw} }} on_abort {{ let {x} = {mk}; destroy {x} }};"),
            5 => {
                self.need("Xe");
                let (g, gn) = (self.fresh("Gx"), self.fresh("g"));
                self.items.push(format!(
                    "handler {g}[e: {eff}](v: {ty}) for Xe shared {{ tail x() {{ () }} finally {{ let w = self.v; destroy w }} }}"
                ));
                format!("with {gn} = {g}[{c}]({mk}) {{ {wait} }};")
            }
            6 if file => {
                self.need("TE");
                format!(
                    "let {x} = TE {{ n: {v} }}; {{ {wait} {throw} }} on_abort {x}; done_te({x});"
                )
            }
            _ => {
                let call = perform.unwrap_or_else(|| format!("close({x})"));
                format!("let {x} = {{ let {c} = 1; {wait} {c} }}; {c}.{call};")
            }
        };
        let o = self.open_with(header);
        self.close_with(o, vec![body], None, out);
    }

    // ------------------------------------------------------------ drop glue capabilities

    /// `destroy[s.free]` of a tracked owner or of a struct nesting `Tracked[Self]`, where no
    /// `Free` is in scope lexically (a helper) or where `main`'s is (the neighbour)
    /// (A-tracked-destroy-explicit-pool, R-drop-glue-nested-same-struct); or `destroy[alloc]`
    /// of a struct with no destructor holding an arena `Buf`, whose glue's `Free[home]` the
    /// pool does not serve and the arena's owner does (A-glue-pool-arena-owner-free).
    fn destroy_pool(&mut self, out: &mut Vec<String>) {
        // The body names `alloc`: inline only where `main`'s is visible.
        let Some(al) = self.arena_alloc() else {
            return;
        };
        let body = match self.rng.below(4) {
            0 | 1 => {
                self.need("GF");
                "let s = arena[alloc](); let t = tracked_arena[alloc](); let g = alloc_ref(t, GF { x: 1 }); destroy[s.free] t"
            }
            2 => {
                self.need("BW");
                "let s = arena[alloc](); with s { let w = BW { v: 1, b: buf_with_capacity<u8>[s.alloc](1usize) }; destroy[alloc] w }"
            }
            _ => {
                self.need("AT");
                "let s = arena[alloc](); let t: Tracked[AT] = tracked_arena[alloc](); let i: Tracked[AT] = tracked_arena[alloc](); let x = alloc_ref(t, AT { t: i }); let a = AT { t: t }; destroy[s.free] a"
            }
        };
        if al != "alloc" || self.chance(0.75) {
            let f = self.fresh("relp");
            self.items
                .push(format!("fn {f}[alloc: Alloc]() -> Unit {{ {body} }}"));
            let g = self.guard();
            out.push(format!("{f}[{al}](){g};"));
        } else {
            out.push(format!("{{ {body} }};"));
        }
    }

    /// Two user `Free` handlers serving the box's region, `FrA[up, r]`, whose clause bumps,
    /// reads or ignores the `Rl` state `r`, and `FrB[up]`, installed in either order, while `p`
    /// borrows `h`'s state; then a destruction reclaiming a box: `destroy[caps]` (`caps` any
    /// order of the two, one of them, the root's `Free` or empty) of a struct with no
    /// destructor (a pool), one whose `drop` leaves the box or destroys it itself, one nesting
    /// it, or a generic struct over it; a generic `drops`-bounded or a plain helper handed one
    /// of the two. Every side reclaims through the first of `caps` serving the region, else
    /// the innermost in scope (decisions 2160, 2161, 2220). Reading `*p` after it is the hole
    /// shape when that `Free` is `FrA` bumping `h` (R-Loan, R-destroy-caps-free-first-loan);
    /// the neighbours read first, take `FrB`, give `FrA` another instance, or put the box in
    /// an arena region one of the handlers does not serve. A `drop` that destroys the box
    /// without declaring `f: Free[home]` frees in `home` through nothing in its own scope
    /// (R-DropRow, R-glue-body-home-box-free, decision 2821; `violation[ambient]` unchecked,
    /// except in an arena's region, whose owner frees it).
    fn destroy_caps_free(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(fr)) = (self.cap(CapK::Alloc), self.cap(CapK::Free)) else {
            return;
        };
        self.need("P");
        let hh = self.rl_handler();
        let (fa, fb, s) = (self.fresh("FrA"), self.fresh("FrB"), self.fresh("Fc"));
        let (h, ha, hb) = (self.fresh("h"), self.fresh("fa"), self.fresh("fb"));
        let clause = self
            .rng
            .pick(&["r.bump(); ", "r.bump(); ", "let q = r.peek(); ", ""]);
        self.items.push(format!(
            "handler {fa}[up: Free, r: Rl] for Free region up {{ tail free(p: Mem[_]) {{ {clause}event(\"{fa}\"); up.free(p) }} }}"
        ));
        self.items.push(format!(
            "handler {fb}[up: Free] for Free region up {{ tail free(p: Mem[_]) {{ event(\"{fb}\"); up.free(p) }} }}"
        ));
        let glue = match self.rng.below(4) {
            0 => String::new(),
            1 => format!(" drop[f: Free[home]] {{ event(\"{s}\") }}"),
            2 => " drop[f: Free[home]] { let b = self.b; destroy b }".to_string(),
            _ => " drop { let b = self.b; destroy b }".to_string(),
        };
        self.items
            .push(format!("struct {s}: destruct {{ b: Box[home] P }}{glue}"));
        // The box's region: the one `al` serves, or an arena's that `fr`'s handlers may not.
        let arena = self.chance(0.2).then(|| self.fresh("fca"));
        let (alloc, up_a, up_b) = match &arena {
            Some(a) => {
                let mut up = || {
                    if self.chance(0.5) {
                        format!("{a}.free")
                    } else {
                        fr.clone()
                    }
                };
                (format!("{a}.alloc"), up(), up())
            }
            None => (al.clone(), fr.clone(), fr.clone()),
        };
        let v = self.simple_int().code;
        let make = format!("{s} {{ b: new[{alloc}] P {{ x: {v} }} }}");
        let at = |n: &str| match &arena {
            Some(a) => format!("{n}[{a}]"),
            None => n.to_string(),
        };
        let (ty, init) = match self.rng.below(5) {
            0..=2 => (at(&s), make),
            3 => {
                let w = self.fresh("Fw");
                self.items
                    .push(format!("struct {w}: destruct {{ w: {s}[home], n: Int }}"));
                (at(&w), format!("{w} {{ w: {make}, n: 1 }}"))
            }
            _ => {
                let g = self.fresh("Fg");
                self.items.push(format!(
                    "struct {g}<T>: destruct {{ v: T }} drop[f: Free] {{ event(\"{g}\") }}"
                ));
                let sty = at(&s);
                (format!("{g}<{sty}>"), format!("{g}<{sty}> {{ v: {make} }}"))
            }
        };
        let one = self.rng.pick(&[ha.as_str(), hb.as_str()]).to_string();
        let (t, p) = (self.fresh("fct"), self.fresh("fcp"));
        let kill = match self.rng.below(6) {
            0 => {
                let k = self.fresh("fck");
                let body = self.rng.pick(&["destroy[f] x", "destroy x"]);
                self.items.push(format!(
                    "fn {k}<T: drops {{f}}>[f: Free](x: T) -> Unit {{ {body} }}"
                ));
                format!("{k}<{ty}>[{one}]({t})")
            }
            1 if arena.is_none() => {
                let k = self.fresh("fck");
                let body = self.rng.pick(&["destroy[f] y", "destroy y"]);
                self.items
                    .push(format!("fn {k}[f: Free](y: {ty}) -> Unit {{ {body} }}"));
                format!("{k}[{one}]({t})")
            }
            _ => {
                let caps = match self.rng.below(6) {
                    0 => format!("[{ha}, {hb}]"),
                    1 => format!("[{hb}, {ha}]"),
                    2 => format!("[{fr}]"),
                    3 => String::new(),
                    _ => format!("[{one}]"),
                };
                format!("destroy{caps} {t}")
            }
        };
        // `FrA`'s `r`: the instance `p` borrows, or another one.
        let other = self.chance(0.15).then(|| self.fresh("h"));
        let r = other.as_deref().unwrap_or(&h);
        let with_a = format!("with {ha} = {fa}[{up_a}, {r}] {{");
        let with_b = format!("with {hb} = {fb}[{up_b}] {{");
        let (w1, w2) = if self.chance(0.5) {
            (with_a, with_b)
        } else {
            (with_b, with_a)
        };
        let tail = if self.chance(0.8) {
            format!("{kill}; *{p}")
        } else {
            let v = self.fresh("fcv");
            format!("let {v} = *{p}; {kill}; {v}")
        };
        let mut e = format!(
            "with {h} = {hh}(1, 0) {{ {w1} {w2} let {t}: {ty} = {init}; let {p} = {h}.peek(); {tail} }} }} }}"
        );
        if let Some(o) = &other {
            e = format!("with {o} = {hh}(2, 0) {{ {e} }}");
        }
        if let Some(a) = &arena {
            e = format!("{{ let {a} = arena[{al}](); with {a} {{ {e} }} }}");
        }
        let g = self.guard();
        self.bind_int(out, "x", format!("{e}{g}"));
    }

    /// A `terminal` clause that calls a looping extern, or runs glue at a type it cannot see
    /// (`terminal_unseen_glue`) or a `dyn` box (`terminal_unseen_dyn`).
    fn terminal_spin(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Die");
        if self.chance(0.4)
            && let Some(pr) = self.cap(CapK::Process)
            && let Some(al) = self.cap(CapK::Alloc)
        {
            if self.chance(0.5)
                && let Some(fr) = self.cap(CapK::Free)
            {
                return self.terminal_unseen_dyn(out, &pr, &al, &fr);
            }
            return self.terminal_unseen_glue(out, &pr, &al);
        }
        if !self.chance(0.5) {
            return self.with_sched(out, d);
        }
        self.need("spin_c");
        let h = self.fresh("Spin");
        self.items.push(format!(
            "handler {h} for Die {{ terminal die() {{ spin_c() }} }}"
        ));
        let f = self.fresh("f");
        out.push(format!(
            "with {f} = {h} {{ if coin() {{ {f}.die() }} else {{ () }} }};"
        ));
    }

    /// A `terminal` clause that runs glue at a type it cannot see (decision 2581): the answer
    /// type `R` of a `with` whose clause destroys it, inline or in a helper the clause calls,
    /// its body entering the handler or not, or the `T` a generic handler's `finally` destroys;
    /// over glue that recurses forever (`DSpin`) or returns (`DQg`). Accepted runs end in an
    /// outcome; a diverging glue the check missed ends inconclusive, which only the model
    /// differential (`model-gen-diff`, inside Kernel W) tells from an outcome.
    fn terminal_unseen_glue(&mut self, out: &mut Vec<String>, pr: &str, al: &str) {
        let ty = self.rng.pick(&["DSpin", "DQg"]);
        self.need(ty);
        let site = match self.rng.below(4) {
            k @ 0..=2 => {
                self.need("PA");
                let da = self.fresh("DA");
                self.items.push(format!(
                    "handler {da}[pr: Process, al: Alloc] for PA {{ linear a() cont k {{ let r = resume k(()); destroy r; pr.abort() }} }}"
                ));
                let enter = if k == 2 { "" } else { "ha.a(); " };
                let with = format!("with ha = {da}[pr, al] {{ {enter}{ty} {{}} }}");
                if k == 1 {
                    let g = self.fresh("dag");
                    self.items.push(format!(
                        "fn {g}[pr: Process, al: Alloc]() -> {ty} {{ {with} }}"
                    ));
                    format!("let dv = {g}[pr, al]();")
                } else {
                    format!("let dv = {with};")
                }
            }
            _ => {
                self.need("KeepG");
                format!("with kp = KeepG<{ty}>({ty} {{}}) {{ () }};")
            }
        };
        let h = self.fresh("Spin");
        self.items.push(format!(
            "handler {h}[pr: Process, al: Alloc] for Die {{ terminal die() {{ {site} pr.abort() }} }}"
        ));
        let f = self.fresh("f");
        out.push(format!(
            "with {f} = {h}[{pr}, {al}] {{ if coin() {{ {f}.die() }} else {{ () }} }};"
        ));
    }

    /// A `terminal` clause that boxes a closure which loops, recurses forever or returns, and
    /// runs it through a helper (one or two calls deep), calls it itself, hands it to a helper
    /// that never calls it, or only destroys it (decision 2590). No type says whether a box's
    /// body terminates, so every `dyn` call may diverge, and a helper's only through the call
    /// graph's `dyn`-call atom. As with `terminal_unseen_glue`, a missed divergence ends
    /// inconclusive, which the sweep counts as no violation.
    fn terminal_unseen_dyn(&mut self, out: &mut Vec<String>, pr: &str, al: &str, fr: &str) {
        let body = match self.rng.below(3) {
            0 => "loop { }",
            1 => {
                self.need("dspin");
                "dspin()"
            }
            _ => "()",
        };
        let run = match self.rng.below(5) {
            0 => {
                self.need("dcall");
                "dcall(&g);"
            }
            1 => {
                self.need("dcall2");
                "dcall2(&g);"
            }
            2 => "g();",
            3 => {
                self.need("dkeep");
                "dkeep(&g);"
            }
            _ => "",
        };
        let h = self.fresh("Spin");
        self.items.push(format!(
            "handler {h}[pr: Process, al: Alloc, fr: Free] for Die {{ terminal die() {{ let g = dyn[al] || -> Unit {{ {body} }}; {run} destroy[fr] g; pr.abort() }} }}"
        ));
        let f = self.fresh("f");
        out.push(format!(
            "with {f} = {h}[{pr}, {al}, {fr}] {{ if coin() {{ {f}.die() }} else {{ () }} }};"
        ));
    }

    // ------------------------------------------------------------ executor subset

    /// One executor-subset shape.
    pub(super) fn exec_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        match self.rng.below(21) {
            19 => self.fence_mp(out, d),
            20 => self.atomic_cell_suspend(out, d),
            0..=2 => self.atomic_stmt(out, d),
            3..=6 => self.shared_cross(out, d),
            7 | 8 => self.par_handler(out, d),
            9 => self.late_write(out),
            10 => self.cross_unit_write(out),
            11 | 12 => self.mutex_stmt(out),
            13 | 14 => self.portable_cb_stmt(out),
            15 => self.region_write(out),
            _ => self.exec_tasks(out, d, None),
        }
    }

    /// One of `main`'s root `Threads`/`Reactor` capabilities (not visible in helpers).
    fn root_cap(&mut self, k: CapK) -> Option<String> {
        let c = self.cap(k)?;
        self.exec_root = true;
        Some(c)
    }

    /// The task form of a cross-thread nursery (decision 13270): `TExec`, the corpus ports'
    /// minimal executor (two `par` workers over a `Slots` table of `al`). Its `with` body runs
    /// before any task unless it first performs `yield_now()`, which puts the rest of the body
    /// on a worker beside the tasks it hands over: a race port starts its body with it. `None`
    /// where `main`'s root `Threads` is not visible (in a helper).
    pub(super) fn texec(&mut self, al: &str) -> Option<String> {
        let th = self.root_cap(CapK::Threads)?;
        self.need("TExec");
        Some(format!("TExec[{th}](slots[{al}]())"))
    }

    /// A synchronised update or read of the `Atomic[Int]` behind `a` (an `&` expression): a
    /// `fetch_*` (arithmetic, bitwise, decision 3883, or `fetch_max`/`fetch_min`, decision 3897),
    /// a store (now and then a `Relaxed` one after a release `fence`), a strong or weak
    /// `compare_exchange`, a swap or a load (now and then a `Relaxed` one before an acquire
    /// `fence`, decision 3898).
    pub(super) fn atomic_update(&mut self, a: &str) -> String {
        let v = self.simple_int().code;
        let o = self.fresh("o");
        let ill = self.chance(self.sloppy);
        match self.rng.below(7) {
            0 | 1 => {
                let ord = self.rng.pick(&ORDERINGS);
                let fn_name = match self.rng.weighted(&[9, 3, 1, 1, 1, 1, 1]) {
                    0 => "fetch_add",
                    1 => "fetch_sub",
                    2 => "fetch_and",
                    3 => "fetch_or",
                    4 => "fetch_xor",
                    5 => "fetch_max",
                    _ => "fetch_min",
                };
                format!("let {o} = {fn_name}({a}, {v}, {ord});")
            }
            2 if self.chance(0.2) => {
                // A release fence before a `Relaxed` store (decision 3898).
                let f = self.fence_ord(ill, &["Release", "AcqRel", "SeqCst"]);
                format!("{f} atomic_store({a}, {v}, Relaxed);")
            }
            2 => {
                let ord = if ill && self.chance(0.4) {
                    self.rng.pick(&["Acquire", "AcqRel"])
                } else {
                    self.rng.pick(&["Relaxed", "Release", "SeqCst"])
                };
                format!("atomic_store({a}, {v}, {ord});")
            }
            3 => {
                let succ = self.rng.pick(&ORDERINGS);
                let fail = if ill && self.chance(0.4) {
                    self.rng.pick(&["Release", "AcqRel", "SeqCst"])
                } else {
                    match succ {
                        "Relaxed" | "Release" => "Relaxed",
                        "Acquire" | "AcqRel" => self.rng.pick(&["Relaxed", "Acquire"]),
                        _ => self.rng.pick(&["Relaxed", "Acquire", "SeqCst"]),
                    }
                };
                // The interpreter never fails the weak one spuriously (decision 3883).
                let cas = if self.chance(0.3) {
                    "compare_exchange_weak"
                } else {
                    "compare_exchange"
                };
                format!(
                    "match {cas}({a}, {v}, 0, {succ}, {fail}) {{ Ok(_) => (), Err(_) => {{ let {o} = fetch_add({a}, 1, SeqCst); () }} }};"
                )
            }
            4 => {
                let ord = self.rng.pick(&ORDERINGS);
                format!("let {o} = atomic_swap({a}, {v}, {ord});")
            }
            _ if self.chance(0.2) => {
                // A `Relaxed` load before an acquire fence (decision 3898).
                let f = self.fence_ord(ill, &["Acquire", "AcqRel", "SeqCst"]);
                format!("let {o} = atomic_load({a}, Relaxed) +% {v}; {f}")
            }
            _ => {
                let ord = if ill && self.chance(0.4) {
                    self.rng.pick(&["Release", "AcqRel"])
                } else {
                    self.rng.pick(&["Relaxed", "Acquire", "SeqCst"])
                };
                format!("let {o} = atomic_load({a}, {ord}) +% {v};")
            }
        }
    }

    /// `fence(o);` (or, a fifth of the time, `compiler_fence(o);`) with `o` one of `ords`, or
    /// when `ill` now and then `Relaxed` (R-AtomicOrd clause 4, decision 3898).
    pub(super) fn fence_ord(&mut self, ill: bool, ords: &[&'static str]) -> String {
        let f = if self.chance(0.2) {
            "compiler_fence"
        } else {
            "fence"
        };
        let o = if ill && self.chance(0.4) {
            "Relaxed"
        } else {
            self.rng.pick(ords)
        };
        format!("{f}({o});")
    }

    /// An `AtomicInt` local of the model, or a fresh one.
    fn atomic_local(&mut self, out: &mut Vec<String>) -> usize {
        if self.chance(0.4)
            && let Some(a) = self.pick_ty(Ty::Atomic)
        {
            return a;
        }
        let v = self.simple_int().code;
        self.let_val(out, Ty::Atomic, Val::int(format!("atomic({v})")), 0.2)
    }

    /// Atomic updates of a local: directly, from tasks of a `TExec` while its body updates it
    /// too after `yield_now()`, beside them, or across a `WorkStealing` migration (portable, so
    /// accepted); or a `Bool` flag the tasks and the body update with one bitwise `fetch_*`
    /// (decision 3883). The racing neighbour shares a plain field of an `N` local instead (an
    /// `Int` local is a task's copy), which the tasks or the body write (R-Spawn; data-race
    /// unchecked); writing it after the executor's `with` is accepted. Tasks may `spin_loop()`
    /// first. The flag is read back by `atomic_into_inner` now and then, and `atomic_minmax`
    /// draws typed cells under `fetch_max`/`fetch_min` (decision 3897).
    fn atomic_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let a = self.atomic_local(out);
        let an = format!("&{}", self.use_var(a));
        match self.rng.below(8) {
            6 | 7 => self.atomic_minmax(out, &al),
            0 => {
                let s = self.atomic_update(&an);
                out.push(s);
            }
            1..=3 => {
                let Some(ex) = self.texec(&al) else {
                    return;
                };
                let n = self.fresh("n");
                let plain = if self.chance(0.3) {
                    self.need("N");
                    let p = self.fresh("pn");
                    out.push(format!("let {p} = N {{ x: 0 }};"));
                    Some(format!("{p}.x"))
                } else {
                    None
                };
                let mut body = vec![format!("{n}.yield_now();")];
                for _ in 0..1 + self.rng.below(2) {
                    let child = match &plain {
                        Some(x) if self.chance(0.5) => format!("{x} = {x} +% 1;"),
                        Some(x) => format!("let {} = {x};", self.fresh("y")),
                        None => self.atomic_update(&an),
                    };
                    let spin = self.spin();
                    body.push(format!("{n}.spawn(|| -> Unit {{ {spin}{child} () }});"));
                }
                let after = match &plain {
                    Some(x) => format!("{x} = {x} +% 2;"),
                    None => self.atomic_update(&an),
                };
                let late = plain.is_some() && self.chance(0.4);
                if !late && self.chance(0.7) {
                    body.push(after.clone());
                }
                let g = self.guard();
                out.push(format!("with {n} = {ex} {}{g};", render_block(&body, None)));
                if late {
                    out.push(after);
                }
            }
            4 => {
                let Some(ex) = self.texec(&al) else {
                    return;
                };
                let (f, n) = (self.fresh("fl"), self.fresh("n"));
                out.push(format!("let {f} = atomic({});", self.chance(0.5)));
                let op = self.rng.pick(&["fetch_or", "fetch_and", "fetch_xor"]);
                let mut body = vec![format!("{n}.yield_now();")];
                for _ in 0..1 + self.rng.below(2) {
                    let (o, ord, spin) = (self.fresh("o"), self.rng.pick(&ORDERINGS), self.spin());
                    let b = self.chance(0.6);
                    body.push(format!(
                        "{n}.spawn(|| -> Unit {{ {spin}let {o} = {op}(&{f}, {b}, {ord}); () }});"
                    ));
                }
                if self.chance(0.6) {
                    let (o, ord) = (self.fresh("o"), self.rng.pick(&ORDERINGS));
                    body.push(format!(
                        "let {o} = {op}(&{f}, {}, {ord});",
                        self.chance(0.5)
                    ));
                }
                let g = self.guard();
                out.push(format!("with {n} = {ex} {}{g};", render_block(&body, None)));
                let read = if self.chance(0.5) {
                    format!("atomic_into_inner<Bool>({f})")
                } else {
                    format!("atomic_load(&{f}, SeqCst)")
                };
                self.bind_int(out, "fv", format!("if {read} {{ 1 }} else {{ 0 }}"));
            }
            _ => {
                let io = self.fresh("io");
                let (io, exec) = self.exec_io(&io, 0.8);
                let o = exec.map(|e| self.open_with(format!("with {io} = {e}")));
                if o.is_some() {
                    self.declare(io.clone(), Ty::Cap(CapK::Io), Deps::new());
                }
                let mut body = vec![self.atomic_update(&an)];
                let gg = self.guard();
                body.push(format!("{io}.readable(){gg};"));
                body.extend(self.hole_filler(d));
                body.push(self.atomic_update(&an));
                self.close_opt(o, body, out);
            }
        }
    }

    /// An integer cell of a fixed-width type or `Int`, `fetch_max`/`fetch_min` on it (decision
    /// 3897) with operands whose top bit is set or clear, so signed and unsigned comparison
    /// differ, in sequence (each old value weighted into the result) or from tasks of a `TExec`
    /// beside its body, then consumed by `atomic_into_inner`. The sloppy neighbours:
    /// `fetch_max`/`fetch_min` on a `Bool` cell and `atomic_into_inner` of a borrow (W-Type),
    /// the cell used after it is consumed (W-Move), or consumed while the children borrow it.
    fn atomic_minmax(&mut self, out: &mut Vec<String>, al: &str) {
        let ill = self.chance(self.sloppy);
        let (t, max) = self.rng.pick(&[
            ("i8", 0),
            ("u8", u8::MAX as u64),
            ("i16", 0),
            ("u16", u16::MAX as u64),
            ("i32", 0),
            ("u32", u32::MAX as u64),
            ("i64", 0),
            ("u64", u64::MAX),
            ("Int", 0),
        ]);
        let sfx = if t == "Int" { "" } else { t };
        // A small value, or one with the top bit set: `0 -% k` signed, `MAX - k` unsigned.
        let val = |g: &mut Self| {
            let k = 1 + g.rng.below(9) as u64;
            match (g.chance(0.5), max) {
                (false, _) => format!("{k}{sfx}"),
                (true, 0) => format!("(0{sfx} -% {k}{sfx})"),
                (true, m) => format!("{}{sfx}", m - k),
            }
        };
        let to_int = |x: &str| match t {
            "Int" => x.to_string(),
            _ => format!("wrap<{t}, Int>({x})"),
        };
        let c = self.fresh("mm");
        let init = val(self);
        out.push(format!("let {c} = atomic({init});"));
        let op = |g: &mut Self| g.rng.pick(&["fetch_max", "fetch_min"]);
        let mut sum = Vec::new();
        if self.chance(0.4)
            && let Some(ex) = self.texec(al)
        {
            let n = self.fresh("n");
            let mut body = vec![format!("{n}.yield_now();")];
            for _ in 0..1 + self.rng.below(2) {
                let (f, v, ord, spin) =
                    (op(self), val(self), self.rng.pick(&ORDERINGS), self.spin());
                let o = self.fresh("o");
                body.push(format!(
                    "{n}.spawn(|| -> Unit {{ {spin}let {o} = {f}(&{c}, {v}, {ord}); () }});"
                ));
            }
            if self.chance(0.6) {
                let (f, v, ord, o) = (
                    op(self),
                    val(self),
                    self.rng.pick(&ORDERINGS),
                    self.fresh("o"),
                );
                body.push(format!("let {o} = {f}(&{c}, {v}, {ord});"));
            }
            if ill && self.chance(0.4) {
                body.push(format!(
                    "let {} = atomic_into_inner({c});",
                    self.fresh("bad")
                ));
            }
            let g = self.guard();
            out.push(format!("with {n} = {ex} {}{g};", render_block(&body, None)));
        } else {
            for k in 0..2 + self.rng.below(3) {
                let (f, v, ord, o) = (
                    op(self),
                    val(self),
                    self.rng.pick(&ORDERINGS),
                    self.fresh("o"),
                );
                out.push(format!("let {o} = {f}(&{c}, {v}, {ord});"));
                sum.push(format!("{} *% {}", to_int(&o), [1, 3, 7, 13][k]));
            }
        }
        if ill {
            match self.rng.below(3) {
                0 => {
                    let b = self.fresh("mb");
                    let f = op(self);
                    out.push(format!("let {b} = atomic(true);"));
                    out.push(format!(
                        "let {} = {f}(&{b}, false, SeqCst);",
                        self.fresh("bad")
                    ));
                }
                1 => {
                    out.push(format!(
                        "let {} = atomic_into_inner(&{c});",
                        self.fresh("bad")
                    ));
                }
                _ => {
                    out.push(format!(
                        "let {} = atomic_into_inner({c});",
                        self.fresh("bad")
                    ));
                }
            }
        }
        sum.push(format!(
            "{} *% 1000",
            to_int(&format!("atomic_into_inner({c})"))
        ));
        self.bind_int(out, "mmv", sum.join(" +% "));
    }

    /// Message passing over two raw slots between `par` branches of a `shared cross` handler's
    /// clause, ordered by fences (decision 3898, A-atomic-fence-message-passing): branch 0
    /// writes the slots in `unsafe`, then a release fence (or a `Release` publication) and a
    /// `Relaxed` store, swap, `fetch_or` or CAS of a `Bool` flag; the other branches read the
    /// flag with a `Relaxed` load, `fetch_or`, `fetch_and` or CAS, then an acquire fence (or
    /// read it `Acquire`), and read the slots in `unsafe` only when they saw it. At least one
    /// side orders by a fence; `compiler_fence`s sit in between now and then. The sloppy
    /// neighbours read a slot outside `unsafe` with one side's fence dropped or made a
    /// `compiler_fence` (R-UnsafeScope; data-race unchecked, R-atomic-fence-no-acquire and
    /// -no-release), or write `fence(Relaxed)` (R-AtomicOrd).
    fn fence_mp(&mut self, out: &mut Vec<String>, d: u32) {
        let (Some(th), Some(al)) = (self.root_cap(CapK::Threads), self.root_cap(CapK::Alloc))
        else {
            return self.atomic_stmt(out, d);
        };
        let ill = self.chance(self.sloppy);
        let (e, h, c) = (self.fresh("Fmp"), self.fresh("FmpH"), self.fresh("fm"));
        let k = self.rng.pick(&[2, 2, 2, 3]);
        // Which side keeps its fence: 0 both, 1 the writer only, 2 the reader only.
        let fenced = self.rng.weighted(&[3, 1, 1]);
        let (wf, rf) = (fenced != 2, fenced != 1);
        // The sloppy shape weakens a fence the program has, and reads the slots outside
        // `unsafe`; or writes `fence(Relaxed)`.
        let weak = match (ill, self.rng.below(3)) {
            (false, _) => 3,
            (true, 0) if wf => 0,
            (true, 0) => 1,
            (true, 1) if rf => 1,
            (true, 1) => 0,
            (true, _) => 2,
        };
        let (wf_s, rf_s) = (
            self.mp_fence(wf, weak == 0, &["Release", "AcqRel", "SeqCst"]),
            self.mp_fence(rf, weak == 1, &["Acquire", "AcqRel", "SeqCst"]),
        );
        let wf_s = if weak == 2 {
            "fence(Relaxed);".to_string()
        } else {
            wf_s
        };
        let w_ord = if wf { "Relaxed" } else { "Release" };
        let r_ord = if rf { "Relaxed" } else { "Acquire" };
        let publish = match self.rng.below(4) {
            0 => format!("atomic_store(&ready, true, {w_ord});"),
            1 => format!("let w = atomic_swap(&ready, true, {w_ord});"),
            2 => format!("let w = fetch_or(&ready, true, {w_ord});"),
            _ => format!(
                "match compare_exchange(&ready, false, true, {w_ord}, Relaxed) {{ Ok(_) => (), Err(_) => () }};"
            ),
        };
        let see = match self.rng.below(4) {
            0 => format!("let a = atomic_load(&ready, {r_ord});"),
            1 => format!("let a = fetch_or(&ready, false, {r_ord});"),
            2 => format!("let a = fetch_and(&ready, true, {r_ord});"),
            _ => format!(
                "let a = match compare_exchange(&ready, true, true, {r_ord}, {r_ord}) {{ Ok(_) => true, Err(_) => false }};"
            ),
        };
        let cf = |g: &mut Self| {
            if g.chance(0.2) {
                format!(
                    "compiler_fence({}); ",
                    g.rng.pick(&["Acquire", "Release", "AcqRel", "SeqCst"])
                )
            } else {
                String::new()
            }
        };
        let (cw, cr) = (cf(self), cf(self));
        let (lo, hi) = if weak < 2 {
            ("", "")
        } else {
            ("unsafe { ", " }")
        };
        let rd = |s: &str| format!("{lo}ptr_read({s}){hi}");
        let (rp, rq) = (rd("p"), rd("q"));
        self.items
            .push(format!("effect {e} {{ tail op run() -> Int; }}"));
        self.items.push(format!(
            "handler {h}[th: Threads, al: Alloc](m: Int) for {e} shared cross {{\n    \
             tail run() {{\n        \
             let n = alloc_raw<Int>[al](2usize);\n        \
             let src = atomic(n);\n        \
             let ready = atomic(false);\n        \
             let out = atomic(0);\n        \
             par[th] i in 0..{k} {{\n            \
             let p = atomic_load(&src, Relaxed);\n            \
             let q = ptr_offset(p, 1usize);\n            \
             if i == 0 {{\n                \
             unsafe {{ ptr_write(p, self.m *% 3 +% 1); ptr_write(q, self.m *% 5 +% 2) }};\n                \
             {cw}{wf_s}\n                \
             {publish}\n                \
             ()\n            \
             }} else {{\n                \
             {see}\n                \
             {cr}{rf_s}\n                \
             let x = if a {{ {rp} }} else {{ 7 }};\n                \
             let y = if a {{ {rq} }} else {{ 11 }};\n                \
             let o = fetch_add(&out, x *% 100 +% y +% i, Relaxed);\n                \
             ()\n            \
             }}\n        \
             }};\n        \
             unsafe {{ free_raw[al](n, 2usize) }};\n        \
             atomic_load(&out, SeqCst)\n    \
             }}\n}}"
        ));
        let v = self.simple_int().code;
        let g = self.guard();
        self.bind_int(
            out,
            "fmv",
            format!("with {c} = {h}[{th}, {al}]({v}) {{ {c}.run() }}{g}"),
        );
    }

    /// One side's fence of `fence_mp`: `fence(o)` with `o` one of `ords` when the side keeps
    /// its fence (else nothing); when `weaken`, a `compiler_fence` or nothing instead.
    fn mp_fence(&mut self, keep: bool, weaken: bool, ords: &[&'static str]) -> String {
        let o = self.rng.pick(ords);
        match (keep, weaken) {
            (false, _) => String::new(),
            (true, false) => format!("fence({o});"),
            (true, true) if self.chance(0.5) => format!("compiler_fence({o});"),
            (true, true) => String::new(),
        }
    }

    /// Hole 3902's shape (R-atomic-cell-operand-suspends-in-lock): an executor task whose
    /// atomic built-in's cell operand is a call that suspends before handing the cell back
    /// (`ex.readable` or a waker park in a helper returning `&{c} Atomic[Int]`, or a block
    /// suspending first), inside a `with_lock` callback (R-Envelope via R-LockEnvelope; the
    /// atomic built-ins once dropped the operand's effects) or before the lock is taken, the
    /// result folded into the critical section (accepted). A helper that does not suspend is
    /// accepted in the callback too. A second task contends for the lock.
    fn atomic_cell_suspend(&mut self, out: &mut Vec<String>, d: u32) {
        let (Some(rx), Some(th), Some(al), Some(lk)) = (
            self.root_cap(CapK::Reactor),
            self.root_cap(CapK::Threads),
            self.root_cap(CapK::Alloc),
            self.root_cap(CapK::Lock),
        ) else {
            return self.atomic_stmt(out, d);
        };
        let key = if self.chance(0.3) {
            "Workers2"
        } else {
            "Workers1"
        };
        self.need(key);
        let (m, a, ex, pk) = (
            self.fresh("mx"),
            self.fresh("ac"),
            self.fresh("ex"),
            self.fresh("pick"),
        );
        let shape = self.rng.weighted(&[3, 2, 2, 2]);
        let cell = match shape {
            0 => {
                self.items.push(format!(
                    "fn {pk}[ex: Exec](c: &Atomic[Int]) -> &{{c}} Atomic[Int] {{ ex.readable(1); c }}"
                ));
                format!("{pk}[{ex}](&{a})")
            }
            1 => {
                self.items.push(format!(
                    "fn {pk}[ex: Exec](c: &Atomic[Int]) -> &{{c}} Atomic[Int] {{ let w = ex.waker(); ex.wake(w); ex.park(w); c }}"
                ));
                format!("{pk}[{ex}](&{a})")
            }
            2 => format!("{{ {ex}.readable(1); &{a} }}"),
            _ => {
                self.items.push(format!(
                    "fn {pk}(c: &Atomic[Int]) -> &{{c}} Atomic[Int] {{ c }}"
                ));
                format!("{pk}(&{a})")
            }
        };
        let quiet = shape == 3;
        let inside = self.chance(self.sloppy) || (quiet && self.chance(0.5));
        let v = 2 + self.rng.below(7);
        let op = match self.rng.below(7) {
            0 => format!("let o = fetch_add({cell}, {v}, SeqCst);"),
            1 => format!("let o = fetch_max({cell}, {v}, AcqRel);"),
            2 => format!("let o = fetch_or({cell}, {v}, Relaxed);"),
            3 => format!("let o = atomic_load({cell}, Acquire);"),
            4 => format!("let o = atomic_swap({cell}, {v}, AcqRel);"),
            5 => format!("atomic_store({cell}, {v}, Release); let o = 1;"),
            _ => format!(
                "let o = match compare_exchange({cell}, 0, {v}, SeqCst, Relaxed) {{ Ok(z) => z, Err(z) => z +% 10 }};"
            ),
        };
        let task = if inside {
            format!("{lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ {op} *x = *x +% o }})")
        } else {
            format!("{op} {lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ *x = *x +% o }})")
        };
        let init = self.simple_int().code;
        out.push(format!("let {m} = mutex(0);"));
        out.push(format!("let {a} = atomic({init});"));
        let other = if self.chance(0.6) {
            format!(
                " {ex}.spawn(|| -> Unit {{ {lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ *x = *x *% 3 }}) }});"
            )
        } else {
            String::new()
        };
        let g = self.guard();
        out.push(format!(
            "with {ex} = {key}[{rx}, {th}](slots[{al}]()) {{ {ex}.spawn(|| -> Unit {{ {task} }});{other} () }}{g};"
        ));
        self.bind_int(
            out,
            "acs",
            format!("{lk}.with_lock(&{m}, |x: &mut Int| -> Int {{ *x }}) *% 100 +% atomic_load(&{a}, SeqCst)"),
        );
    }

    /// `spin_loop(); ` now and then (a hint that changes nothing, decision 3884), else nothing.
    fn spin(&mut self) -> &'static str {
        if self.chance(0.2) {
            "spin_loop(); "
        } else {
            ""
        }
    }

    /// `Mutex[T]` critical sections with `Lock.with_lock` (R-LockEnvelope, R-SharedState):
    /// direct updates, tasks of a `TExec` synchronising on `&m` beside its body, a `shared`
    /// handler over `Mutex[Int]`, `CatchPanic` releasing the lock on unwind, a relock of `m`
    /// beside a suspension handled after the lock is released, the callback a literal or a
    /// helper's callback parameter, or (sloppy) suspending inside `with_lock`, on an executor
    /// or under a handler the callback installs (R-Envelope clause 8, decision 3640), or a
    /// callback storing (a borrow of) its payload out (`lock_payload`, decision 3725).
    fn mutex_stmt(&mut self, out: &mut Vec<String>) {
        let Some(lk) = self.root_cap(CapK::Lock) else {
            return;
        };
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let Some(ex) = self.texec(&al) else {
            return;
        };
        let v = self.simple_int().code;
        let ill = self.chance(self.sloppy);
        let m = self.fresh("mx");
        out.push(format!("let {m} = mutex({v});"));
        let g = self.guard();
        match self.rng.below(6) {
            5 => self.lock_payload(out, &lk, &m),
            0 => {
                let n = self.fresh("n");
                let r = self.fresh("mr");
                out.push(format!(
                    "with {n} = {ex} {{ {n}.yield_now(); {n}.spawn(|| -> Unit {{ {lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ *x = *x +% 1 }}) }}); {lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ *x = *x +% 2 }}) }}{g};"
                ));
                self.let_int(
                    out,
                    r,
                    format!("{lk}.with_lock(&{m}, |x: &mut Int| -> Int {{ *x }}){g}"),
                );
            }
            1 => {
                let cat = self.catch_item();
                let c = self.fresh("c");
                let r = self.fresh("mr");
                out.push(format!(
                    "with {c} = {cat} {{ {lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ *x = *x +% 1; if coin() {{ {c}.throw(\"m\") }} else {{ () }} }}) }}{g};"
                ));
                self.let_int(
                    out,
                    r,
                    format!("{lk}.with_lock(&{m}, |x: &mut Int| -> Int {{ *x +% 1 }}){g}"),
                );
            }
            2 if ill => {
                let io = self.fresh("io");
                out.push(format!(
                    "with {io} = LocalExecutor {{ {lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ {io}.readable(); *x = *x +% 1 }}) }}{g};"
                ));
            }
            3 => {
                self.need("Now1");
                let inner = if ill {
                    "with w = Now1 { w.pause() }; *x = *x +% 1"
                } else {
                    "*x = *x +% 1"
                };
                let cb = format!("|x: &mut Int| -> Unit {{ {inner} }}");
                let call = if self.chance(0.5) {
                    let f = self.fresh("crit");
                    self.items.push(format!(
                        "fn {f}[l: Lock](m: &Mutex[Int], f: fn(&mut Int) -> Unit) -> Unit {{ l.with_lock(m, f) }}"
                    ));
                    format!("{f}[{lk}](&{m}, {cb})")
                } else {
                    format!("{lk}.with_lock(&{m}, {cb})")
                };
                // The relock ran in a same-thread `Nursery` child pending at the pause, retired
                // with deferral (decision 13271): the body relocks before it.
                out.push(format!(
                    "{lk}.with_lock(&{m}, |x: &mut Int| -> Unit {{ *x = *x +% 3 }}); {call}; with w = Now1 {{ w.pause() }}{g};"
                ));
            }
            _ => {
                self.need("Sh");
                let h = self.fresh("ShM");
                let hn = self.fresh("hm");
                self.items.push(format!(
                    "handler {h}[l: Lock](n: Mutex[Int]) for Sh shared {{\n    tail ping() {{ l.with_lock(&self.n, |x: &mut Int| -> Unit {{ *x = *x +% 1 }}) }}\n    tail get() {{ l.with_lock(&self.n, |x: &mut Int| -> Int {{ *x }}) }}\n}}"
                ));
                let n = self.fresh("n");
                let r = self.fresh("mr");
                self.let_int(
                    out,
                    r,
                    format!(
                        "with {hn} = {h}[{lk}]({m}) {{ with {n} = {ex} {{ {n}.yield_now(); {n}.spawn(|| -> Unit {{ {hn}.ping() }}); {hn}.ping() }}; {hn}.get() }}{g}"
                    ),
                );
            }
        }
    }

    /// A `with_lock` closure-literal callback storing a borrow of its payload (`c` of `m`, or
    /// `*c` of a `Mutex[&Int]`) through a captured `&mut` into an outer local, then the mutex
    /// destroyed (or the borrowed local's block ended) before the outer local is read; or,
    /// inside a `shared cross` handler's `par` branch, written after the lock is released
    /// (R-lock-payload-borrow-stored-out, -inner-borrow-stored-out and their -par cases;
    /// borrow-liveness, data-race; decision 3725). The neighbours store the payload's value
    /// (A-lock-payload-value-stored-out, A-lock-payload-inner-value-stored-out).
    fn lock_payload(&mut self, out: &mut Vec<String>, lk: &str, m: &str) {
        let value = self.chance(0.2);
        let inner = self.chance(0.5);
        let (z, o, r) = (self.fresh("z"), self.fresh("o"), self.fresh("lpy"));
        if self.chance(0.3)
            && let Some(th) = self.root_cap(CapK::Threads)
        {
            let (st, eg, hg, gn) = (
                self.fresh("st"),
                self.fresh("Elp"),
                self.fresh("Hlp"),
                self.fresh("g"),
            );
            let store = if value { "**out = *c" } else { "*out = c" };
            self.items.push(format!(
                "fn {st}(c: &mut Int, out: &mut &mut Int) -> Unit {{ {store} }}"
            ));
            self.items
                .push(format!("effect {eg} {{ tail op go() -> Int; }}"));
            let body = match inner {
                false => format!(
                    "let mu = mutex(0); par[th] i in 0..2 {{ let z = 0; let o = &mut z; l.with_lock(&mu, |c: &mut Int| -> Unit {{ {st}(c, &mut o) }}); *o = *o +% 1 }}; let v = l.with_lock(&mu, |c: &mut Int| -> Int {{ *c }}); destroy mu; v"
                ),
                true => format!(
                    "let x = 0; let mu = mutex(&mut x); par[th] i in 0..2 {{ let z = 0; let o = &mut z; l.with_lock(&mu, |c: &mut &mut Int| -> Unit {{ {st}(*c, &mut o) }}); *o = *o +% 1 }}; destroy mu; 0"
                ),
            };
            self.items.push(format!(
                "handler {hg}[th: Threads, l: Lock] for {eg} shared cross {{ tail go() {{ {body} }} }}"
            ));
            self.let_int(
                out,
                r,
                format!("with {gn} = {hg}[{th}, {lk}] {{ {gn}.go() }}"),
            );
            return;
        }
        if inner {
            let (x, mu) = (self.fresh("x"), self.fresh("mu"));
            let (pre, store, read) = match value {
                true => (
                    String::new(),
                    format!("let ow = &mut {z}; *ow = **c"),
                    z.clone(),
                ),
                false => (
                    format!("let {o} = &{z}; "),
                    format!("let ow = &mut {o}; *ow = *c"),
                    format!("*{o}"),
                ),
            };
            out.push(format!(
                "let {z} = 0; {pre}{{ let {x} = 5; let {mu} = mutex(&{x}); {lk}.with_lock(&{mu}, |c: &mut &Int| -> Unit {{ {store} }}); destroy {mu} }};"
            ));
            self.let_int(out, r, read);
            return;
        }
        let store = if value { "**po = *c" } else { "*po = c" };
        out.push(format!(
            "let {z} = 0; let {o} = &mut {z}; {lk}.with_lock(&{m}, |c: &mut Int| -> Unit {{ let po = &mut {o}; {store} }}); destroy {m};"
        ));
        self.let_int(out, r, format!("*{o}"));
    }

    /// Portable callbacks (`f: fn(...) portable`, design decision 47): held across `WorkStealing`
    /// migrations and called by a task of a `TExec` the helper installs (so the task ends
    /// before the callback's captures can); sloppy variants omit `portable` or pass a
    /// non-portable `Rc[Int]` capture (R-Spawn, R-Migrate).
    fn portable_cb_stmt(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let v = self.simple_int().code;
        let ill = self.chance(self.sloppy);
        let f = self.fresh("serve_cb");
        let portable = !(ill && self.chance(0.4));
        let port_kw = if portable { " portable" } else { "" };
        self.items.push(format!(
            "fn {f}[th: Threads, al: Alloc, io: Io](cb: fn(Int) -> Int{port_kw}) -> Int {{ with n = TExec[th](slots[al]()) {{ n.spawn(|| -> Unit {{ let r = cb(1); () }}) }}; io.readable(); cb({v}) }}"
        ));
        let io = self.fresh("io");
        let r = self.fresh("cbr");
        let g = self.guard();
        let rc = if ill && portable {
            self.hole_rc(out)
        } else {
            None
        };
        let add = match rc {
            Some(rc) => format!("*{rc}"),
            None => {
                let k = self.fresh("k");
                out.push(format!("let {k} = {v};"));
                k
            }
        };
        self.let_int(
            out,
            r,
            format!(
                "with {io} = WorkStealing {{ {f}[{th}, {al}, {io}](|x: Int| -> Int {{ x +% {add} }}) }}{g}"
            ),
        );
    }

    /// A write of `x.x` (an `N` local: an `Int` local is a task's copy) made before a task of a
    /// `TExec` reads it, run by the executor's body after `yield_now()`, while the task may be
    /// running: a let-bound closure called or handed to `run_cb`, or `store` through an earlier
    /// `&mut x.x` (R-Spawn; data-race unchecked). A writer that only reads, or a run after the
    /// executor's `with`, is the neighbour (decision 148). The deferred `Nursery` writer is
    /// retired with deferral (decision 13271).
    fn late_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let Some(ex) = self.texec(&al) else {
            return;
        };
        self.need("N");
        let xn = self.fresh("lw");
        out.push(format!("let {xn} = N {{ x: 0 }};"));
        let x = format!("{xn}.x");
        let (n, w, y) = (self.fresh("n"), self.fresh("w"), self.fresh("y"));
        let write = if self.chance(0.8) {
            format!("{x} = 1;")
        } else {
            format!("let {y} = {x};")
        };
        let wait = if self.chance(0.5) {
            "with lx = LocalExecutor { lx.readable() };"
        } else {
            ""
        };
        let reader =
            format!("{n}.yield_now(); {n}.spawn(|| -> Unit {{ let {y} = {x}; () }}); {wait}");
        let g = self.guard();
        let (pre, run) = match 1 + self.rng.below(3) {
            1 => (
                format!("let {w} = || -> Unit {{ {write} () }};"),
                format!("{w}();"),
            ),
            2 => {
                self.need("run_cb");
                let pre = format!("let {w} = || -> Unit {{ {write} () }};");
                (pre, format!("run_cb({w});"))
            }
            _ => {
                self.need("store");
                (format!("let {w} = &mut {x};"), format!("store({w}, 1);"))
            }
        };
        out.push(pre);
        if self.chance(0.2) {
            out.push(format!("with {n} = {ex} {{ {reader} () }}{g};"));
            out.push(run);
        } else {
            out.push(format!("with {n} = {ex} {{ {reader} {run} }}{g};"));
        }
    }

    /// Writes to region storage while a task of a `TExec` holds a handle into it, the
    /// executor's body writing after `yield_now()`, beside the task: a copy of the task's
    /// `Ref`/`Gen` reaches the same node, allocating writes the region's allocator, and a callee
    /// may write through its parameter (`poke_ref`, `poke_gen`), so each counts against every
    /// local reaching the region (R-Spawn clause 12; data-race unchecked). So does a handler
    /// instance's clause or `finally` writing through a handle in its state, where it runs
    /// (clause 13, decision 309). Reads, a write after the executor's `with`, or a task that
    /// only reads are the neighbours (decision 233).
    fn region_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return self.late_write(out);
        };
        self.need("P");
        let pn = self.cap(CapK::Panic).filter(|_| self.chance(0.5));
        let (o, h, h2, n, y) = (
            self.fresh("o"),
            self.fresh("h"),
            self.fresh("h"),
            self.fresh("n"),
            self.fresh("y"),
        );
        let (owner, handle, alloc, poke) = match &pn {
            Some(pn) => {
                self.need("poke_gen");
                (
                    format!("pool[{al}]()"),
                    format!("gen_new({o}, P {{ x: 0 }})"),
                    format!("let {y} = gen_new({o}, P {{ x: 2 }});"),
                    format!("poke_gen[{pn}]({h2});"),
                )
            }
            None => {
                self.need("poke_ref");
                (
                    format!("arena[{al}]()"),
                    format!("alloc_ref({o}, P {{ x: 0 }})"),
                    format!("let {y} = alloc_ref({o}, P {{ x: 2 }});"),
                    format!("poke_ref({h2});"),
                )
            }
        };
        // A read of the node into `to`, and a write of it through handle `via`.
        let read = |to: &str| match &pn {
            Some(pn) => format!("let {to} = gen_get[{pn}]({h}).x;"),
            None => format!("let {to} = {h}.x;"),
        };
        let write = |via: &str| match &pn {
            Some(pn) => format!("let {y} = gen_set[{pn}]({via}, P {{ x: 1 }});"),
            None => format!("{via}.x = 1;"),
        };
        let child = if self.chance(0.2) {
            write(&h)
        } else {
            read(&y)
        };
        let arms = if pn.is_none() { 8 } else { 5 };
        let parent = match self.rng.below(arms) {
            0 => write(&h2),
            1 => alloc,
            2 => poke,
            5..=7 => {
                let (e, hd, k) = (self.fresh("Rw"), self.fresh("HRw"), self.fresh("k"));
                let (clause, fin) = match self.rng.below(3) {
                    0 => ("self.r.x = 1", ""),
                    1 => ("()", " finally { self.r.x = 1; }"),
                    _ => ("let z = self.r.x; ()", ""),
                };
                self.items.push(format!(
                    "effect {e} {{ tail op poke() -> Unit; }}\nhandler {hd}<q: region>(mut r: Ref[q] P) for {e} {{ tail poke() {{ {clause} }}{fin} }}"
                ));
                format!("with {k} = {hd}({h2}) {{ {k}.poke() }};")
            }
            _ => read(&format!("{y}p")),
        };
        let after = if self.chance(0.3) {
            write(&h2)
        } else {
            String::new()
        };
        let drop = if pn.is_some() {
            format!("destroy {o};")
        } else {
            String::new()
        };
        let g = self.guard();
        let Some(ex) = self.texec(&al) else {
            return;
        };
        out.push(format!(
            "{{ let {o} = {owner}; let {h} = {handle}; let {h2} = {h}; with {n} = {ex} {{ {n}.yield_now(); {n}.spawn(|| -> Unit {{ {child} () }}); {parent} () }}{g}; {after} {drop} () }};"
        ));
    }

    /// A write of `x.x` (an `N` local: an `Int` local is a task's copy) in another code unit
    /// while a task of a `TExec` reads it, the executor's body having yielded so that it runs
    /// beside the task: a clause through an `&mut x.x` its handler holds; a callee sharing `*r`
    /// with its task while it writes an aliasing `&mut` parameter or calls a callback that
    /// writes `x.x` (R-Spawn; data-race unchecked). Writing another local is the neighbour
    /// (decision 150). The callee that suspends while a deferred `Nursery` writer of `x` is
    /// pending is retired with deferral (decision 13271).
    fn cross_unit_write(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        self.need("N");
        let xn = self.fresh("cx");
        out.push(format!("let {xn} = N {{ x: 0 }};"));
        let x = format!("{xn}.x");
        let t = if self.chance(0.3) {
            let o = self.fresh("cx");
            out.push(format!("let {o} = N {{ x: 0 }};"));
            format!("{o}.x")
        } else {
            x.clone()
        };
        let (p, m) = (self.fresh("p"), self.fresh("m"));
        let reader = "n.yield_now(); n.spawn(|| -> Unit { let y = *r; () });";
        let g = self.guard();
        let code = match self.rng.below(3) {
            0 => {
                let (e, h, hn) = (self.fresh("Mw"), self.fresh("HMw"), self.fresh("h"));
                self.items.push(format!(
                    "effect {e} {{ tail op bump() -> Unit; }}\nhandler {h}(mut p: &mut Int) for {e} {{ tail bump() {{ *self.p = 1 }} }}"
                ));
                let child =
                    format!("{m}.yield_now(); {m}.spawn(|| -> Unit {{ let y = {x}; () }});");
                format!(
                    "let {p} = &mut {t}; with {hn} = {h}({p}) {{ with {m} = TExec[{th}](slots[{al}]()) {{ {child} {hn}.bump() }} }}{g};"
                )
            }
            1 => {
                let f = self.fresh("xwa");
                self.items.push(format!(
                    "fn {f}[th: Threads, al: Alloc](r: &Int, m: &mut Int) -> Unit {{ with n = TExec[th](slots[al]()) {{ {reader} *m = 1 }} }}"
                ));
                format!("let {p} = &mut {t}; {f}[{th}, {al}](&{x}, {p}){g};")
            }
            _ => {
                let f = self.fresh("xwc");
                self.items.push(format!(
                    "fn {f}[th: Threads, al: Alloc](r: &Int, g: fn() -> Unit) -> Unit {{ with n = TExec[th](slots[al]()) {{ {reader} g() }} }}"
                ));
                format!("{f}[{th}, {al}](&{x}, || -> Unit {{ {t} = 1 }}){g};")
            }
        };
        out.push(code);
    }

    /// A `shared` handler of `Sh` writing its state plainly (`ShP`, an affine token) or only
    /// atomically (`ShA`, portable), whose token (or a relay's, holding it in Δ_inst) crosses
    /// threads: tasks of a `TExec` with its body pinging too after `yield_now()` (the race), a
    /// helper that forks a task with it (R-Bound), a `WorkStealing` migration (R-Migrate) or
    /// executor tasks (R-Spawn). `LocalExecutor` is the thread-confined neighbour
    /// (A-shared-plain-write-local); the `Nursery` and `spawn_local` ones are retired with
    /// same-thread children (decision 13271).
    fn shared_cross(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        self.need("Sh");
        let plain = self.chance(0.5);
        let h = self.fresh(if plain { "ShP" } else { "ShA" });
        let draw = self.rng.below(if plain { 3 } else { 5 });
        let (atomic_n, with_m, ping) = match (plain, draw) {
            (true, 0) => (false, false, "self.n = self.n +% 1"),
            (true, 1) => (false, false, "let v = self.n; self.n = v +% 1"),
            (true, _) => (
                true,
                true,
                "let o = fetch_add(&self.n, self.m, SeqCst); self.m = self.m +% 1",
            ),
            (false, 0) => (true, false, "let o = fetch_add(&self.n, 1, SeqCst); ()"),
            (false, 1) => (
                true,
                false,
                "atomic_store(&self.n, atomic_load(&self.n, SeqCst) +% 1, SeqCst)",
            ),
            (false, 2) => (
                true,
                true,
                "match compare_exchange(&self.n, 0, self.m, SeqCst, SeqCst) { Ok(_) => (), Err(_) => { let o = fetch_add(&self.n, 1, SeqCst); () } }",
            ),
            (false, 3) => (true, false, "let o = fetch_or(&self.n, 1, SeqCst); ()"),
            (false, _) => (
                true,
                true,
                "match compare_exchange_weak(&self.n, 0, self.m, AcqRel, Acquire) { Ok(_) => (), Err(_) => { let o = fetch_xor(&self.n, 1, SeqCst); () } }",
            ),
        };
        let (n_ty, n_get) = if atomic_n {
            ("Atomic[Int]", "atomic_load(&self.n, SeqCst)")
        } else {
            ("Int", "self.n")
        };
        // A field `ping` writes plainly is declared `mut` (R-SharedState).
        let n_mut = if plain && !atomic_n { "mut " } else { "" };
        let (m_field, m_get) = match (with_m, plain) {
            (true, true) => (", mut m: Int", " +% self.m"),
            (true, false) => (", m: Int", " +% self.m"),
            (false, _) => ("", ""),
        };
        self.items.push(format!(
            "handler {h}({n_mut}n: {n_ty}{m_field}) for Sh shared {{ tail ping() {{ {ping} }} tail get() {{ {n_get}{m_get} }} }}"
        ));
        let v = self.simple_int().code;
        let mut args = if atomic_n { format!("atomic({v})") } else { v };
        if with_m {
            args.push_str(&format!(", {}", self.lit().code));
        }
        let hn = self.fresh("h");
        let o = self.open_with(format!("with {hn} = {h}({args})"));
        self.declare(hn.clone(), Ty::Cap(CapK::Sh), Deps::new());
        let mut body = Vec::new();
        if self.chance(0.3) {
            body.extend(self.hole_filler(d));
        }
        // The token the other thread uses: `h`, or a relay whose Δ_inst holds it.
        let relay = if self.chance(0.25) {
            self.need("ShL");
            let r = self.fresh("Rly");
            self.items.push(format!(
                "handler {r}[e: Sh] for ShL shared {{ tail log() {{ e.ping() }} }}"
            ));
            let l = self.fresh("l");
            Some((self.open_with(format!("with {l} = {r}[{hn}]")), l))
        } else {
            None
        };
        let tok = match &relay {
            Some((_, l)) => format!("{l}.log()"),
            None => format!("{hn}.ping()"),
        };
        let mut inner = Vec::new();
        // The task forms need `main`'s `Threads`; without it they fall to the executor tasks'.
        let (ex, th) = (self.texec(&al), self.cap(CapK::Threads));
        match (self.rng.below(7), ex, th) {
            (0..=2, Some(ex), _) => {
                let n = self.fresh("n");
                let mut nb = vec![
                    format!("{n}.yield_now();"),
                    format!("{n}.spawn(|| -> Unit {{ {tok} }});"),
                ];
                if self.chance(0.25) {
                    nb.push(format!("{n}.spawn(|| -> Unit {{ {hn}.ping() }});"));
                }
                // The body pings while the task may run: the race.
                if self.chance(0.6) {
                    let p = if self.chance(0.5) {
                        tok.clone()
                    } else {
                        format!("{hn}.ping()")
                    };
                    nb.push(format!("{p};"));
                }
                let g = self.guard();
                inner.push(format!("with {n} = {ex} {}{g};", render_block(&nb, None)));
            }
            (3, _, Some(th)) => {
                let f = self.fresh("sx");
                // Inferred (private), declared `portable`, or declared only `shared` (R-Bound
                // at the declaration: the body needs `portable`).
                let bound = match self.rng.weighted(&[10, 7, 3]) {
                    0 => "",
                    1 => " portable quiet",
                    _ => " shared quiet",
                };
                let vis = if bound.is_empty() { "" } else { "pub " };
                let parent = if self.chance(0.7) { "; e.ping()" } else { "" };
                self.need("TExec");
                self.items.push(format!(
                    "{vis}fn {f}[e: Sh{bound}, th: Threads, al: Alloc]() -> Unit {{ with n = TExec[th](slots[al]()) {{ n.yield_now(); n.spawn(|| -> Unit {{ e.ping() }}){parent} }} }}"
                ));
                let g = self.guard();
                inner.push(format!("{f}[{hn}, {th}, {al}](){g};"));
            }
            (4 | 5, _, _) => {
                let io = self.fresh("io");
                let (io, exec) = self.exec_io(&io, 0.8);
                let g = self.guard();
                if self.chance(0.5) {
                    let body = format!("{io}.readable(); {tok}");
                    inner.push(format!("{}{g};", Self::exec_under(&io, exec, &body)));
                } else {
                    let wait = Self::exec_under(&io, exec, &format!("{io}.readable()"));
                    inner.push(format!("{wait}{g};"));
                    inner.push(format!("{tok};"));
                }
            }
            _ => self.exec_tasks(&mut inner, d, Some(tok.clone())),
        }
        self.close_opt(relay.map(|(ro, _)| ro), inner, &mut body);
        self.close_with(o, body, Some(format!("{hn}.get()")), out);
    }

    /// `par` in a `shared cross` handler's `finally` (or `ping` clause), `[th: Threads]` from
    /// `main`'s root: branches update `self.n` and locals of the `finally` atomically, read
    /// plain state (or call a closure written before `par` that reads `c`), abort to an inner
    /// `Catch`, or contend for a `Mutex` with the root `Lock` and use what `with_lock` returns
    /// (decision 232: a waiter once got its own callback back); the racing neighbour writes
    /// shared state (a field or a local outside the branch, directly or through such a
    /// closure), or the clause writes `self.m` plainly so the token is not portable (R-Par;
    /// data-race unchecked).
    fn par_handler(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(th) = self.root_cap(CapK::Threads) else {
            return self.atomic_stmt(out, d);
        };
        self.need("Sh");
        let h = self.fresh("Par");
        let k = self.rng.pick(&[1, 2, 2, 2, 3]);
        let racy = self.chance(0.3);
        let has_c = self.chance(0.5);
        let has_a = self.chance(0.5);
        let lock = if self.chance(0.4) {
            self.root_cap(CapK::Lock)
        } else {
            None
        };
        let mut pre = Vec::new();
        if has_c {
            pre.push(format!("let c = {};", self.lit().code));
        }
        if has_a {
            pre.push("let a = atomic(0);".to_string());
        }
        if lock.is_some() {
            pre.push("let mx = mutex(0);".to_string());
        }
        let mut branch = Vec::new();
        for _ in 0..1 + self.rng.below(3) {
            let o = self.fresh("o");
            let s = match self.rng.below(9) {
                0 | 1 => {
                    let op = self
                        .rng
                        .pick(&["fetch_add", "fetch_add", "fetch_xor", "fetch_max"]);
                    format!("let {o} = {op}(&self.n, i, SeqCst);")
                }
                2 => format!(
                    "let {o} = atomic_load(&self.n, SeqCst) +% i +% self.m{};",
                    if has_c { " +% c" } else { "" }
                ),
                3 => "atomic_store(&self.n, i, SeqCst);".to_string(),
                4 => {
                    let cas = self
                        .rng
                        .pick(&["compare_exchange", "compare_exchange_weak"]);
                    format!(
                        "match {cas}(&self.n, 0, i +% 1, SeqCst, SeqCst) {{ Ok(_) => event(\"{h}\"), Err(_) => () }};"
                    )
                }
                5 if has_a => format!("let {o} = fetch_add(&a, 1, SeqCst);"),
                6 => {
                    let cat = self.catch_item();
                    format!("with x = {cat} {{ if i == 0 {{ x.throw(\"b\") }} else {{ () }} }};")
                }
                7 => {
                    let op = self
                        .rng
                        .pick(&["fetch_add", "fetch_and", "fetch_or", "fetch_min"]);
                    format!("let {o} = atomic(i); let {o}b = {op}(&{o}, 1, SeqCst);")
                }
                _ => format!("let {o} = self.m +% i;"),
            };
            branch.push(s);
        }
        let mut ping = "let o = fetch_add(&self.n, 1, SeqCst); ()".to_string();
        if racy {
            let bad = match self.rng.below(6) {
                0 | 1 => Some("self.m = self.m +% i;".to_string()),
                2 if has_c => Some("c = c +% i;".to_string()),
                3 => Some("let p = &mut self.m; *p = i;".to_string()),
                // A closure written before `par` and run in a branch (decision 148).
                4 if has_c => {
                    pre.push("let w = || -> Unit { c = c +% 1 };".to_string());
                    Some("w();".to_string())
                }
                _ => {
                    ping = "self.m = self.m +% 1".to_string();
                    None
                }
            };
            if let Some(bad) = bad {
                let at = self.rng.below(branch.len() + 1);
                branch.insert(at, bad);
            }
        } else if has_c && self.chance(0.2) {
            pre.push("let w = || -> Unit { let y = c; () };".to_string());
            branch.push("w();".to_string());
        }
        if lock.is_some() {
            let o = self.fresh("o");
            branch.push(format!(
                "let {o} = l.with_lock(&mx, |xv: &mut Int| -> Int {{ *xv = *xv +% i; *xv }}) +% 1;"
            ));
        }
        let par = format!("par[th] i in 0..{k} {}", render_block(&branch, None));
        let post = if has_a {
            format!("if atomic_load(&a, SeqCst) == {k} {{ () }} else {{ event(\"lost\") }}")
        } else {
            "if atomic_load(&self.n, SeqCst) == 0 { event(\"zero\") } else { () }".to_string()
        };
        let mut fin = pre;
        fin.push(format!("{par};"));
        fin.push(post);
        let fin = fin.join(" ");
        let caps = if lock.is_some() {
            "th: Threads, l: Lock"
        } else {
            "th: Threads"
        };
        // A field the clauses or `finally` write is declared `mut` (R-SharedState).
        let m_decl =
            if fin.contains("self.m =") || fin.contains("&mut self.m") || ping.contains("self.m =")
            {
                "mut m"
            } else {
                "m"
            };
        let item = if self.chance(0.8) {
            format!(
                "handler {h}[{caps}](n: Atomic[Int], {m_decl}: Int) for Sh shared cross {{\n    tail ping() {{ {ping} }}\n    tail get() {{ atomic_load(&self.n, SeqCst) +% self.m }}\n    finally {{ {fin} }}\n}}"
            )
        } else {
            format!(
                "handler {h}[{caps}](n: Atomic[Int], {m_decl}: Int) for Sh shared cross {{\n    tail ping() {{ {fin} }}\n    tail get() {{ atomic_load(&self.n, SeqCst) +% self.m }}\n}}"
            )
        };
        self.items.push(item);
        let (v, m) = (self.simple_int().code, self.lit().code);
        let c = self.fresh("c");
        let supplied = match &lock {
            Some(lk) => format!("{th}, {lk}"),
            None => th.clone(),
        };
        let o = self.open_with(format!("with {c} = {h}[{supplied}](atomic({v}), {m})"));
        self.declare(c.clone(), Ty::Cap(CapK::Sh), Deps::new());
        let mut body = vec![format!("{c}.ping();")];
        body.extend(self.hole_filler(d));
        self.close_with(o, body, Some(format!("{c}.get()")), out);
    }

    /// Tasks of a Pool-style executor (`Workers1`/`Workers2`, corpus.md §5.R
    /// A-exec-two-workers) updating an atomic declared before the `with`, using wakers and the
    /// reactor, spawning nested tasks, pinging `tok` (a shared token) if given; sometimes
    /// holding an `Rc` across a suspension (R-Migrate) or capturing a non-copy local of the
    /// `with` body (R-Held via R-Escape). Decision 137's shapes: sometimes the executor's `park`
    /// clause `migrate()`s (`Workers1M`, which moves only that continuation), a task performs an
    /// op of an outer `Mig` whose clause suspends on `main`'s executor (the executor form of
    /// R-exec-held-inline-migrates, decision 13640: the move takes the task's worker and the
    /// `par` drive below it), and the body suspends on the executor itself, directly or through
    /// `wait_ex`.
    fn exec_tasks(&mut self, out: &mut Vec<String>, d: u32, tok: Option<String>) {
        let (Some(rx), Some(th), Some(al)) = (
            self.root_cap(CapK::Reactor),
            self.root_cap(CapK::Threads),
            self.root_cap(CapK::Alloc),
        ) else {
            return self.atomic_stmt(out, d);
        };
        let two = self.chance(0.3);
        let key = if two {
            "Workers2"
        } else if self.chance(0.15) {
            "Workers1M"
        } else {
            "Workers1"
        };
        self.need(key);
        let mig = if self.chance(0.2)
            && let Some(mv) = self.cap(CapK::Mv)
        {
            self.need("Mig");
            let m = self.fresh("m");
            Some((self.open_with(format!("with {m} = Mig[{mv}]")), m))
        } else {
            None
        };
        let mut outer = Vec::new();
        let a = self.atomic_local(&mut outer);
        let a = self.use_var(a);
        let outer_n = self.pick_ty(Ty::N).map(|n| self.use_var(n));
        let ex = self.fresh("ex");
        let o = self.open_with(format!("with {ex} = {key}[{rx}, {th}](slots[{al}]())"));
        let mut body = Vec::new();
        let copy_local = if self.chance(0.4) {
            let v = self.simple_int().code;
            let id = self.let_val(&mut body, Ty::Int, Val::int(v), 0.0);
            Some(self.vars[id].name.clone())
        } else {
            None
        };
        let body_local = if self.chance(0.2) {
            self.need("N");
            let v = self.lit().code;
            let id = self.let_val(&mut body, Ty::N, Val::int(format!("N {{ x: {v} }}")), 0.0);
            Some(self.vars[id].name.clone())
        } else {
            None
        };
        if self.chance(0.3) {
            body.extend(self.hole_filler(d.saturating_sub(1)));
        }
        let ctx = TaskCtx {
            ex: ex.clone(),
            a,
            tok,
            outer_n,
            copy_local,
            body_local,
            short: two,
            mig: mig.as_ref().map(|(_, m)| m.clone()),
        };
        let ntasks = 1 + self.rng.below(2);
        for t in 0..ntasks {
            let tb = self.task_body(&ctx, 1, t == 0);
            body.push(format!(
                "{ex}.spawn(|| -> Unit {});",
                render_block(&tb, None)
            ));
        }
        // The body suspends on the executor itself: only the body's frames move (decision 138).
        match self.rng.below(8) {
            0 => body.push(format!("{ex}.readable(1);")),
            1 => {
                self.need("wait_ex");
                body.push(format!("wait_ex[{ex}]();"));
            }
            _ => {}
        }
        self.close_with(o, body, None, &mut outer);
        self.close_opt(mig.map(|(mo, _)| mo), outer, out);
    }

    /// The statements of one task; `first` makes sure the shared token, if any, is used.
    fn task_body(&mut self, c: &TaskCtx, depth: u32, first: bool) -> Vec<String> {
        let ex = &c.ex;
        let mut out = Vec::new();
        if first && let Some(t) = &c.tok {
            out.push(format!("{t};"));
        }
        let n = if c.short {
            1 + self.rng.below(2)
        } else {
            1 + self.rng.below(3)
        };
        // Nested tasks capture only `ex`, wakers and events, mostly: a nested capture of
        // anything else is rejected (R-Escape).
        let captures = depth > 0 || self.chance(0.2);
        for _ in 0..n {
            match self.rng.below(12) {
                0 | 1 if captures => {
                    let s = self.atomic_update(&format!("&{}", c.a));
                    out.push(s);
                }
                2 => out.push(format!("{ex}.readable({});", 1 + self.rng.below(2))),
                3 | 4 => {
                    let w = self.fresh("w");
                    out.push(match self.rng.below(5) {
                        0..=2 if depth > 0 => format!(
                            "let {w} = {ex}.waker(); {ex}.spawn(|| -> Unit {{ {ex}.wake({w}) }}); {ex}.park({w});"
                        ),
                        0..=3 => format!("let {w} = {ex}.waker(); {ex}.wake({w}); {ex}.park({w});"),
                        _ => format!("let {w} = {ex}.waker(); {ex}.park({w});"),
                    });
                }
                5 if depth > 0 && !c.short => {
                    let inner = self.task_body(c, depth - 1, false);
                    out.push(format!(
                        "{ex}.spawn(|| -> Unit {});",
                        render_block(&inner, None)
                    ));
                }
                6 if captures && c.tok.is_some() => {
                    out.push(format!("{};", c.tok.as_deref().unwrap_or_default()));
                }
                7 => match self.cap(CapK::Alloc) {
                    Some(cap) => {
                        let (r, y) = (self.fresh("r"), self.fresh("y"));
                        out.push(if self.chance(0.35) {
                            format!("let {r} = rc[{cap}](1); {ex}.readable(1); let {y} = *{r};")
                        } else {
                            format!("let {r} = rc[{cap}](1); let {y} = *{r}; {ex}.readable(1);")
                        });
                    }
                    None => out.push(format!("{ex}.readable(1);")),
                },
                8 if captures => {
                    let y = self.fresh("y");
                    match (&c.copy_local, &c.body_local, &c.outer_n) {
                        (_, Some(b), _) if self.chance(0.5) => {
                            out.push(format!("let {y} = {b}.x;"))
                        }
                        (_, _, Some(m)) if self.chance(0.5) => {
                            out.push(format!("let {y} = &{m}; let {y}v = {y}.x;"))
                        }
                        (Some(v), _, _) => out.push(format!("let {y} = {v} +% 1;")),
                        _ => out.push(format!("event(\"{y}\");")),
                    }
                }
                9 if c.mig.is_some() => {
                    out.push(format!("{}.hop();", c.mig.as_deref().unwrap_or_default()));
                }
                10 => {
                    self.need("wait_ex");
                    out.push(format!("wait_ex[{ex}]();"));
                }
                _ => {
                    let e = self.fresh("t");
                    out.push(format!("event(\"{e}\");"));
                }
            }
        }
        out
    }

    // ------------------------------------------------------------ sum types and `match`

    pub(super) fn enum_stmt(&mut self, out: &mut Vec<String>) {
        match self.rng.below(31) {
            28 | 29 => self.word_stmt(out),
            30 => self.raw_move_stmt(out),
            0 | 1 => self.enum_match_forms(out),
            2 => self.enum_shape_ref(out),
            3 => self.enum_shape_handler(out),
            4 => self.enum_destruct_box(out),
            5 => self.enum_linear_match(out),
            6 => self.enum_homed_link(out),
            7 => self.enum_borrow_escape(out),
            8 => self.enum_reassign_local(out),
            9..=13 => self.generic_stmt(out),
            14 | 15 => self.enum_shape_write(out),
            16 | 17 => self.enum_shape_finally(out),
            18 | 19 => self.fixed_int_stmt(out),
            20..=22 => self.float_stmt(out),
            23..=25 => self.simd_stmt(out),
            _ => self.align_stmt(out),
        }
    }

    fn enum_match_forms(&mut self, out: &mut Vec<String>) {
        self.need("Opt");
        let v = self.simple_int().code;
        let init = if self.chance(0.75) {
            format!("SomeI({v})")
        } else {
            "NoneI".to_string()
        };
        let e = self.fresh("opt");
        out.push(format!("let {e} = {init};"));
        self.bind_int(
            out,
            "m",
            format!("match &{e} {{ SomeI(p) => *p +% 1, NoneI => 0 }}"),
        );
        out.push(format!(
            "match &mut {e} {{ SomeI(p) => *p = *p +% 2, NoneI => () }};"
        ));
        self.bind_int(
            out,
            "mv",
            format!("match {e} {{ SomeI(n) => n, NoneI => 0 }}"),
        );
    }

    fn enum_shape_ref(&mut self, out: &mut Vec<String>) {
        self.need("CellOpt");
        let Some((_, a, _)) = self.hole_arena(out) else {
            return;
        };
        let v = self.simple_int().code;
        let c = self.fresh("co");
        out.push(format!(
            "let {c} = alloc_ref({a}, CellOpt {{ slot: SomeI({v}) }});"
        ));
        if self.chance(self.sloppy) {
            let m = if self.chance(0.5) { "&" } else { "&mut " };
            self.bind_int(
                out,
                "bad",
                format!(
                    "match {m}{c}.slot {{ SomeI(p) => {{ {c}.slot = NoneI; *p }}, NoneI => 0 }}"
                ),
            );
        } else {
            self.bind_int(
                out,
                "ok",
                format!("match &{c}.slot {{ SomeI(_) => 1, NoneI => 0 }}"),
            );
            out.push(format!("{c}.slot = NoneI;"));
            self.bind_int(
                out,
                "okv",
                format!("match {c}.slot {{ SomeI(n) => n, NoneI => 0 }}"),
            );
        }
    }

    fn enum_shape_handler(&mut self, out: &mut Vec<String>) {
        self.need("Opt");
        let eff = self.fresh("ShOpt");
        let h = self.fresh("HOpt");
        let c = self.fresh("ho");
        let shared = self.chance(0.5);
        let sh = if shared { " shared" } else { "" };
        self.items.push(format!(
            "effect {eff} {{ tail op peek() -> Int; tail op clear() -> Unit; }}"
        ));
        let peek_body = if shared && !self.chance(self.sloppy) {
            "match self.e { SomeI(n) => n, NoneI => 0 }"
        } else {
            "match &self.e { SomeI(p) => *p, NoneI => 0 }"
        };
        self.items.push(format!(
            "handler {h}(mut e: Opt) for {eff}{sh} {{\n    tail peek() {{ {peek_body} }}\n    tail clear() {{ self.e = NoneI }}\n}}"
        ));
        let v = self.simple_int().code;
        let g = self.guard();
        self.bind_int(
            out,
            "hv",
            format!(
                "with {c} = {h}(SomeI({v})) {{ let a = {c}.peek(); {c}.clear(); a +% {c}.peek() }}{g}"
            ),
        );
    }

    /// A `shared` handler's `finally` holds a payload borrow of `self.e` across a use of its own
    /// instance (R-Loan clause 6): a perform on its own capability, in a closure or helper too,
    /// and the `resume` or `cancel` of the parked body, whose code replaces `self.e`
    /// (R-finally-own-op-shape, R-finally-resume-own-shape, R-finally-cancel-own-shape). A
    /// careful `finally` reads the payload first.
    fn enum_shape_finally(&mut self, out: &mut Vec<String>) {
        self.need("Opt");
        let (eff, h, c) = (self.fresh("FsOpt"), self.fresh("HFs"), self.fresh("hf"));
        self.items.push(format!(
            "effect {eff} {{ once op park() -> Unit; tail op clear() -> Unit; }}"
        ));
        let using = match self.rng.below(4) {
            0 => String::new(),
            1 => "c.clear(); ".to_string(),
            2 => "let f = || -> Unit { c.clear() }; f(); ".to_string(),
            _ => {
                let f = self.fresh("fclr");
                self.items
                    .push(format!("fn {f}[c: {eff}]() -> Unit {{ c.clear() }}"));
                format!("{f}[c](); ")
            }
        };
        let drive = if self.chance(0.5) {
            "let r = resume k(()); ()"
        } else {
            "cancel k"
        };
        let arm = if self.chance(self.sloppy) {
            format!("{{ {using}{drive}; let v = *p; () }}")
        } else {
            format!("{{ let v = *p; {using}{drive} }}")
        };
        self.items.push(format!(
            "handler {h}(mut e: Opt, mut q: {QUEUE}) for {eff} shared {{\n    once park() cont k {{ push(self.q, k); 0 }}\n    tail clear() {{ self.e = NoneI }}\n    finally[c] {{\n        let k = pop(self.q);\n        match &self.e {{ SomeI(p) => {arm}, NoneI => {{ {drive} }} }};\n        drop_empty(self.q)\n    }}\n}}"
        ));
        let v = self.simple_int().code;
        self.bind_int(
            out,
            "fs",
            format!(
                "with {c} = {h}(SomeI({v}), queue()) {{ {c}.park() on_abort {{ {c}.clear() }}; {c}.clear(); 1 }}"
            ),
        );
    }

    fn enum_destruct_box(&mut self, out: &mut Vec<String>) {
        if self.chance(0.5) {
            self.need("OptG");
            let v = self.simple_int().code;
            let e = self.fresh("eg");
            let init = if self.chance(0.7) {
                format!("SomeG(G {{ n: {v} }})")
            } else {
                "NoneG".to_string()
            };
            out.push(format!("let {e} = {init};"));
            if self.chance(0.5) {
                out.push(format!("destroy {e};"));
            } else {
                let keep = if self.chance(self.sloppy) {
                    ""
                } else {
                    "destroy g; "
                };
                self.bind_int(
                    out,
                    "rg",
                    format!("match {e} {{ SomeG(g) => {{ let x = g.n; {keep}x }}, NoneG => 0 }}"),
                );
            }
        } else {
            self.need("OptBox");
            let Some((_, a, _)) = self.hole_arena(out) else {
                return;
            };
            let v = self.simple_int().code;
            let e = self.fresh("eb");
            out.push(format!(
                "let {e} = with {a} {{ SomeBox(new[{a}.alloc] N {{ x: {v} }}) }};"
            ));
            if !self.chance(self.sloppy) {
                out.push(format!("destroy {e};"));
            }
        }
    }

    fn enum_linear_match(&mut self, out: &mut Vec<String>) {
        self.need("OptTok");
        let v = self.simple_int().code;
        let e = self.fresh("et");
        out.push(format!("let {e} = SomeTok(Tok {{ n: {v} }});"));
        let arm = if self.chance(self.sloppy) {
            "SomeTok(_) => 1"
        } else {
            "SomeTok(tk) => { let n = tk.n; finish(tk); n }"
        };
        self.bind_int(out, "rt", format!("match {e} {{ {arm}, NoneTok => 0 }}"));
    }

    fn enum_homed_link(&mut self, out: &mut Vec<String>) {
        self.need("OptLink");
        let Some((_, a, _)) = self.hole_arena(out) else {
            return;
        };
        let v = self.simple_int().code;
        let n = self.fresh("nd");
        let l = self.fresh("lk");
        out.push(format!("let {n} = alloc_ref({a}, N {{ x: {v} }});"));
        out.push(format!("let {l} = SomeLink({n});"));
        self.bind_int(
            out,
            "lv",
            format!("match {l} {{ SomeLink(p) => p.x, NoneLink => 0 }}"),
        );
    }

    fn enum_borrow_escape(&mut self, out: &mut Vec<String>) {
        self.need("Opt");
        let y = self.fresh("y");
        let q = self.fresh("q");
        let s = self.fresh("s");
        out.push(format!("let {y} = 1;"));
        out.push(format!("let {q} = &{y};"));
        if self.chance(self.sloppy) {
            // The borrow outlives its arm: of a payload through `&s`'s scope, of a by-value
            // binder stored in an outer local, or of a by-value binder as the arm's value.
            let stmt = match self.rng.below(3) {
                0 => format!(
                    "{{ let {s} = SomeI(5); match &{s} {{ SomeI(p) => {q} = p, NoneI => () }} }};"
                ),
                1 => format!(
                    "let {s} = SomeI(5); match {s} {{ SomeI(p) => {q} = &p, NoneI => () }};"
                ),
                _ => format!(
                    "let {s} = SomeI(5); {q} = match {s} {{ SomeI(p) => &p, NoneI => &{y} }};"
                ),
            };
            out.push(stmt);
            self.bind_int(out, "esc", format!("*{q}"));
        } else {
            self.bind_int(
                out,
                "okq",
                format!("{{ let {s} = SomeI(5); match &{s} {{ SomeI(p) => {q} = p, NoneI => () }}; *{q} }}"),
            );
        }
    }

    fn enum_reassign_local(&mut self, out: &mut Vec<String>) {
        self.need("Opt");
        let e = self.fresh("er");
        let v = self.simple_int().code;
        out.push(format!("let {e} = SomeI({v});"));
        let body = if self.chance(self.sloppy) {
            format!("{{ {e} = NoneI; *p }}")
        } else {
            format!("{{ let x = *p; {e} = NoneI; x }}")
        };
        self.bind_int(
            out,
            "rv",
            format!("match &{e} {{ SomeI(p) => {body}, NoneI => 0 }}"),
        );
    }

    /// A write that may change the variant of a payload borrow's storage, through an alias, a
    /// callee, a closure, a struct field, an `&mut` parameter or the next loop iteration
    /// (R-ShapeStable, decision 251). The careful forms write after the borrow's last use, or
    /// write other storage.
    fn enum_shape_write(&mut self, out: &mut Vec<String>) {
        self.need("Opt");
        let v = self.simple_int().code;
        let (e, o, q) = (self.fresh("se"), self.fresh("so"), self.fresh("sq"));
        let bad = self.chance(self.sloppy);
        let after = !bad && self.chance(0.5);
        let arm = |w: &str, other: &str| {
            if bad {
                format!("{{ {w}; *p }}")
            } else if after {
                format!("{{ let x = *p; {w}; x }}")
            } else {
                format!("{{ {other}; *p }}")
            }
        };
        let unrelated = format!("{o} = NoneI");
        let mut pre = format!("let {e} = SomeI({v}); let {o} = SomeI(1);");
        let (scrut, body) = match self.rng.below(6) {
            0 => {
                pre.push_str(&format!(" let {q} = &mut {e};"));
                (format!("&{e}"), arm(&format!("*{q} = NoneI"), &unrelated))
            }
            1 => {
                self.need("clr_opt");
                let w = format!("clr_opt(&mut {e})");
                (format!("&mut {e}"), arm(&w, &format!("clr_opt(&mut {o})")))
            }
            2 => {
                pre.push_str(&format!(" let {q} = || -> Unit {{ {e} = NoneI }};"));
                (format!("&{e}"), arm(&format!("{q}()"), &unrelated))
            }
            3 => {
                self.need("SOpt");
                pre = format!("let {e} = SOpt {{ e: SomeI({v}), k: 0 }};");
                let w = format!("{e}.e = NoneI");
                (format!("&mut {e}.e"), arm(&w, &format!("{e}.k = 1")))
            }
            4 => {
                let f = self.fresh("take");
                let b = arm("*x = NoneI", "*k = 0");
                self.items.push(format!(
                    "fn {f}(x: &mut Opt, k: &mut Int) -> Int {{ match &mut *x {{ SomeI(p) => {b}, NoneI => 0 }} }}"
                ));
                self.bind_int(
                    out,
                    "sw",
                    format!("{{ {pre} let {q} = 0; {f}(&mut {e}, &mut {q}) }}"),
                );
                return;
            }
            _ => {
                // The borrow outlives the iteration that took it; a careful loop drops it first.
                let (d, i) = (self.fresh("sd"), self.fresh("si"));
                let reset = if bad {
                    String::new()
                } else {
                    format!("{q} = &{d}; ")
                };
                self.bind_int(
                    out,
                    "sw",
                    format!(
                        "{{ {pre} let {d} = 0; let {q} = &{d}; let {i} = 0; loop {{ if {i} == 1 {{ break *{q} }} else {{ () }}; match &{e} {{ SomeI(p) => {q} = p, NoneI => () }}; {reset}{e} = NoneI; {i} = {i} +% 1 }} }}"
                    ),
                );
                return;
            }
        };
        self.bind_int(
            out,
            "sw",
            format!("{{ {pre} match {scrut} {{ SomeI(p) => {body}, NoneI => 0 }} }}"),
        );
    }

    /// Structured exits (`return`, `break`, `continue`, labelled loops), including exits across
    /// `with`/`finally` and nested labelled loops.
    pub(super) fn exit_stmt(&mut self, out: &mut Vec<String>) {
        let v = self.simple_int().code;
        let ill = self.chance(self.sloppy);
        match self.rng.below(7) {
            0 | 1 => {
                // Labelled nested loops with `continue 'l` and `break 'l e`.
                let l1 = self.fresh("l");
                let l2 = self.fresh("m");
                let i = self.fresh("i");
                let brk_val = if ill && self.chance(0.5) {
                    "true".to_string()
                } else {
                    format!("{i} +% {v}")
                };
                let code = format!(
                    "{{ let {i} = 0; loop '{l1} {{ {i} = {i} +% 1; loop '{l2} {{ if {i} < 2 {{ continue '{l1} }} else if coin() {{ break '{l2} }} else {{ break '{l1} {brk_val} }} }}; break '{l1} {i} }} }}"
                );
                self.let_val(out, Ty::Int, Val::int(code), 0.0);
            }
            2 => {
                // `break` and `return` across `with`/`finally` inside a closure or helper.
                let e = self.fresh("Ex");
                let h = self.fresh("HEx");
                self.items.push(format!(
                    "effect {e} {{ tail op ping() -> Unit; }}\nhandler {h} for {e} {{ tail ping() {{ event(\"{h}\") }} finally {{ event(\"fin_{h}\") }} }}"
                ));
                let f = self.fresh("f");
                if self.chance(0.5) {
                    out.push(format!(
                        "let {f} = |a: Int| -> Int {{ with c = {h} {{ c.ping(); if a > 0 {{ return a +% {v} }} else {{ () }}; 0 }} }};"
                    ));
                    self.let_val(out, Ty::Int, Val::int(format!("{f}(1)")), 0.0);
                } else {
                    let code = format!(
                        "loop {{ with c = {h} {{ c.ping(); if coin() {{ break {v} }} else {{ continue }} }} }}"
                    );
                    self.let_val(out, Ty::Int, Val::int(code), 0.0);
                }
            }
            3 => {
                // `return` or `break` with a local `G` (destroyed before exit, or skipped when sloppy).
                self.need("G");
                let g = self.fresh("g");
                let destroy = if ill { "" } else { &format!("destroy {g}; ") };
                let code = format!(
                    "loop {{ let {g} = G {{ n: {v} }}; if coin() {{ {destroy}break {v} }} else {{ destroy {g}; break 0 }} }}"
                );
                self.let_val(out, Ty::Int, Val::int(code), 0.0);
            }
            4 if self.chance(0.4) => self.for_binder_exit(out, &v),
            4 => {
                // Borrow of an inner local across `break` (repointed to an outer local unless sloppy).
                let (x, y, q) = (self.fresh("x"), self.fresh("y"), self.fresh("q"));
                let fix = if ill { "" } else { &format!(" {q} = &{y};") };
                let code = format!(
                    "{{ let {y} = {v}; let {q} = &{y}; loop {{ let {x} = 5; {q} = &{x};{fix} break }}; *{q} }}"
                );
                self.let_val(out, Ty::Int, Val::int(code), 0.0);
            }
            5 => {
                // `return` inside a handler clause and `finally`.
                let e = self.fresh("Cl");
                let h = self.fresh("HCl");
                self.items.push(format!(
                    "effect {e} {{ tail op ask(x: Int) -> Int; }}\nhandler {h} for {e} {{\n    tail ask(x: Int) {{ if x > 0 {{ return x +% 1 }} else {{ () }}; 0 }}\n    finally {{ if coin() {{ return }} else {{ () }}; event(\"fin_{h}\") }}\n}}"
                ));
                let code = format!("with c = {h} {{ c.ask({v}) }}");
                self.let_val(out, Ty::Int, Val::int(code), 0.0);
            }
            _ => {
                // `break` out of a body a `once` clause resumed, past the clause's code after
                // `resume`: its guard destroys `G` (W-Exit clause 6), skipped when sloppy.
                self.need("G");
                self.need("FrameA");
                let e = self.fresh("Rx");
                let h = self.fresh("HRx");
                let guard = if ill { "" } else { " on_abort { destroy g; }" };
                self.items.push(format!(
                    "effect {e} {{ once op park() -> Unit; }}\nhandler {h}[fa: Alloc] for {e} {{\n    once park() cont k {{ let g = G {{ n: 1 }}; let r = resume k(()){guard}; destroy g; event(\"after_{h}\"); r }}\n    finally {{ event(\"fin_{h}\") }}\n}}"
                ));
                let code = format!(
                    "with fa = FrameA(array_repeat(0u8, 65536), 0usize) {{ loop {{ with c = {h}[fa] {{ c.park(); if coin() {{ break {v} }} else {{ () }}; 0 }}; break 0 }} }}"
                );
                self.let_val(out, Ty::Int, Val::int(code), 0.0);
            }
        }
    }

    /// A borrow of a counted `for`'s binder `i` leaving the binder's scope through an exit: a
    /// helper's `return &i`, an outer local pointed at `i` before a `break`, a labelled `break`
    /// value out of an enclosing loop (R-for-binder-return-borrow, R-for-binder-holder-break;
    /// decision 3665). The neighbours return or break with an outer borrow, point the local
    /// back first, or read `i` through a body `let` before the `break`
    /// (A-for-binder-holder-repointed, A-for-binder-let-borrow-break).
    fn for_binder_exit(&mut self, out: &mut Vec<String>, v: &str) {
        let ill = self.chance(0.6);
        let (i, y, q) = (self.fresh("i"), self.fresh("y"), self.fresh("q"));
        let k = 1 + self.rng.below(3);
        let c = self.rng.pick(&["coin()", "true"]);
        let code = match self.rng.below(3) {
            0 => {
                let f = self.fresh("fb_ret");
                let ret = if ill {
                    format!("&{i}")
                } else {
                    "z".to_string()
                };
                self.items.push(format!(
                    "fn {f}(z: &Int) -> &Int {{ for {i} in 0..{k} {{ if {c} {{ return {ret} }} else {{ () }} }}; z }}"
                ));
                format!("{{ let {y} = {v}; let {q} = {f}(&{y}); *{q} }}")
            }
            1 => {
                let body = match (ill, self.chance(0.5)) {
                    (true, _) => format!("{q} = &{i}; break"),
                    (false, true) => format!("{q} = &{i}; {q} = &{y}; break"),
                    (false, false) => {
                        let r = self.fresh("r");
                        format!("let {r} = &{i}; if *{r} == 0 {{ break }} else {{ () }}")
                    }
                };
                format!("{{ let {y} = {v}; let {q} = &{y}; for {i} in 0..{k} {{ {body} }}; *{q} }}")
            }
            _ => {
                let l = self.fresh("l");
                let val = if ill {
                    format!("&{i}")
                } else {
                    format!("&{y}")
                };
                format!(
                    "{{ let {y} = {v}; let {q} = loop '{l} {{ for {i} in 0..{k} {{ if {c} {{ break '{l} {val} }} else {{ () }} }}; break '{l} &{y} }}; *{q} }}"
                )
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    // ------------------------------------------------------------ exit states, glue, groups, state

    /// `let x: T = uninit` locals set whole or field by field before the exits that end their
    /// scope or join after it: a `loop`'s `break`, a helper's `return`, a `with` whose op may
    /// abort (decision 457: R-init-after-break, -break-partial, -return-partial, -after-abort),
    /// an abort whose guard completes the local (decision 837), or destroys a box its guarded
    /// block set (decision 3060). The hole variant skips one initialisation on the exit path,
    /// or the guard's `destroy`, or re-initialises after it; the rest are neighbours.
    fn init_exit(&mut self, out: &mut Vec<String>, d: u32) {
        let ill = self.chance(0.3);
        let heap = self.cap(CapK::Alloc).zip(self.cap(CapK::Free));
        match (self.rng.below(4), heap) {
            // `heap` also ensures a `Free` in scope, for the bare `destroy` of a `US`.
            (0, heap) => self.init_break(out, d, ill, heap.map(|(al, _)| al)),
            (1, Some((al, fr))) => self.init_return(out, ill, &al, &fr),
            (2, Some((al, _))) => self.init_guard(out, ill, &al),
            _ => self.init_abort(out, d, ill),
        }
    }

    /// `loop { …; if c { …; break } else { () }; …; break }` setting an outer `Int` whole and/or
    /// completing an inner `US` (holding a heap box, allocated with `al`) on both exits.
    fn init_break(&mut self, out: &mut Vec<String>, d: u32, ill: bool, al: Option<String>) {
        let part = al.is_some() && self.chance(0.6);
        let whole = !part || self.chance(0.5);
        // Which initialisation the hole variant's early `break` skips.
        let skip_part = part && (!whole || self.chance(0.5));
        let (x, s) = (self.fresh("ub"), self.fresh("ubs"));
        let (v, w) = (self.simple_int().code, self.simple_int().code);
        let c = self.cond().code;
        let saved = (self.loop_floor, self.loops);
        self.loop_floor = self.vars.len();
        self.loops += 1;
        let filler = self.hole_filler(d);
        (self.loop_floor, self.loops) = saved;
        let mut body = Vec::new();
        if !filler.is_empty() {
            body.push(format!("{};", render_block(&filler, None)));
        }
        let (mut early, mut late) = (String::new(), String::new());
        if let Some(al) = al.filter(|_| part) {
            self.need("US");
            body.push(format!("let {s}: US = uninit;"));
            body.push(format!("{s}.a = new[{al}] N {{ x: {v} }};"));
            if !(ill && skip_part) {
                early.push_str(&format!("{s}.b = {w}; destroy {s}; "));
            }
            late.push_str(&format!("{s}.b = {v}; "));
            if whole {
                late.push_str(&format!("{x} = {s}.a.x +% {s}.b; "));
            }
            late.push_str(&format!("destroy {s}; "));
        } else if whole {
            late.push_str(&format!("{x} = {v} +% 1; "));
        }
        if whole && !(ill && !skip_part) {
            early.push_str(&format!("{x} = {w}; "));
        }
        body.push(format!("if {c} {{ {early}break }} else {{ () }};"));
        body.push(format!("{late}break"));
        if whole {
            out.push(format!("let {x}: Int = uninit;"));
        }
        out.push(format!("loop {};", render_block(&body, None)));
        if whole {
            let id = self.declare(x, Ty::Int, Deps::new());
            let r = self.read(id);
            self.let_val(out, Ty::Int, r, 0.0);
        }
    }

    /// A helper whose `US` local holds a heap box and ends at a `return` on one path; the hole
    /// variant returns before completing it. A whole `Int` set on the other path is the
    /// neighbour.
    fn init_return(&mut self, out: &mut Vec<String>, ill: bool, al: &str, fr: &str) {
        self.need("US");
        let f = self.fresh("uret");
        let early = if ill { "" } else { "s.b = 1; destroy s; " };
        let (decl, set, read) = if self.chance(0.4) {
            ("let x: Int = uninit;\n    ", "x = v +% 1; ", " +% x")
        } else {
            ("", "", "")
        };
        self.items.push(format!(
            "fn {f}[al: Alloc[heap], f: Free[heap]](c: Bool, v: Int) -> Int {{\n    {decl}let s: US = uninit;\n    s.a = new[al] N {{ x: v }};\n    if c {{ {early}return v }} else {{ {set}() }};\n    s.b = 2;\n    let r = s.a.x +% s.b{read};\n    destroy s;\n    r\n}}"
        ));
        let c = self.cond().code;
        let v = self.simple_int().code;
        let call = self.guarded(Val::int(format!("{f}[{al}, {fr}]({c}, {v})")).calling(true));
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// An owner over a handler whose `free` clause writes `y` is released while a fact read
    /// through a borrow of `y` stands: at a block's end, over an overwritten slot, by a callee
    /// handed the slot (decisions 16577, 16578). Neighbour: the fact is read again first.
    fn release_writes_fact(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (k, w, need, mk, empty) = (
            self.fresh("Kx"),
            self.fresh("Wx"),
            self.fresh("needx"),
            self.fresh("mkx"),
            self.fresh("emptyx"),
        );
        let (a, y, b, p, o) = (
            self.fresh("ax"),
            self.fresh("yx"),
            self.fresh("bx"),
            self.fresh("px"),
            self.fresh("ox"),
        );
        self.items
            .push(format!("struct {k}: forget copy {{ v: Int }}"));
        self.items.push(format!(
            "handler {w}<r: region>[up: Alloc](y: Ref[r] {k}) for Alloc region up shared {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(m: Mem[_]) {{ let y = self.y; y.v = 99; up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items
            .push(format!("fn {need}(x: Int) -> Int requires x < 10 {{ x }}"));
        self.items.push(format!(
            "fn {mk}[b: Alloc]() -> Option<Arena> {{ let a = arena[b](); let r = alloc_ref(a, 5); Some<Arena>(a) }}"
        ));
        self.items.push(format!(
            "fn {empty}(h: &mut Option<Arena>) -> Unit {{ *h = None<Arena>() }}"
        ));
        let release = match self.rng.below(3) {
            0 => format!("{{ let hx = {o}; () }}"),
            1 => format!("{o} = None<Arena>()"),
            _ => format!("{empty}(&mut {o})"),
        };
        let read = match self.chance(0.35) {
            true => format!("if {p}.v < 10 {{ {need}({p}.v) }} else {{ 0 }}"),
            false => format!("{need}({p}.v)"),
        };
        out.push(format!(
            "{{ let {a} = arena[{al}](); let {y} = alloc_ref({a}, {k} {{ v: 3 }}); with {b} = {w}[{al}]({y}) {{ let {p} = &*{y}; let {o} = {mk}[{b}](); if {p}.v < 10 {{ {release}; {read} }} else {{ 0 }} }}; () }};"
        ));
    }

    /// An arena over a handler whose `free` clause writes `y` is handed on beside `y` or a
    /// borrow of it: to a function whose closure empties the slot, one that reads the borrow
    /// around the release, a capability whose state holds the slot, a struct's `drop`
    /// (decisions 16635, 16636). Neighbour: a node of another arena.
    fn owner_handed_writes(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (k, w, need, mk, empty) = (
            self.fresh("Kx"),
            self.fresh("Wx"),
            self.fresh("needx"),
            self.fresh("mkx"),
            self.fresh("emptyx"),
        );
        let (a, y, c, z, b, o, use_) = (
            self.fresh("ax"),
            self.fresh("yx"),
            self.fresh("cx"),
            self.fresh("zx"),
            self.fresh("bx"),
            self.fresh("ox"),
            self.fresh("usex"),
        );
        self.items
            .push(format!("struct {k}: forget copy {{ v: Int }}"));
        self.items.push(format!(
            "handler {w}<r: region>[up: Alloc](y: Ref[r] {k}) for Alloc region up shared {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(m: Mem[_]) {{ let y = self.y; y.v = 99; up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items
            .push(format!("fn {need}(x: Int) -> Int requires x < 10 {{ x }}"));
        self.items.push(format!(
            "fn {mk}[b: Alloc]() -> Option<Arena> {{ let a = arena[b](); let r = alloc_ref(a, 5); Some<Arena>(a) }}"
        ));
        self.items.push(format!(
            "fn {empty}(h: &mut Option<Arena>) -> Unit {{ *h = None<Arena>() }}"
        ));
        let at = match self.chance(0.35) {
            true => &z,
            false => &y,
        };
        let call = match self.rng.below(4) {
            0 => {
                let run = self.fresh("runx");
                self.items
                    .push(format!("fn {run}(f: fn() -> Unit) -> Unit {{ f() }}"));
                self.items.push(format!(
                    "fn {use_}<r: region>(o: &mut Option<Arena>, y: Ref[r] {k}) -> Int {{ let p = &*y; if p.v < 10 {{ {run}(|| -> Unit {{ {empty}(&mut *o) }}); {need}(p.v) }} else {{ 0 }} }}"
                ));
                format!("{use_}(&mut {o}, {at})")
            }
            1 => {
                self.items.push(format!(
                    "fn {use_}(o: &mut Option<Arena>, p: &{k}) -> Int {{ let n = p.v; {empty}(o); n +% p.v }}"
                ));
                format!("{use_}(&mut {o}, &*{at})")
            }
            2 => {
                let (e, h, g) = (self.fresh("Ex"), self.fresh("Hx"), self.fresh("gx"));
                self.items
                    .push(format!("effect {e} {{ tail op go() -> Unit; }}"));
                self.items.push(format!(
                    "handler {h}(mut o: &mut Option<Arena>) for {e} {{ tail go() {{ *self.o = None<Arena>() }} }}"
                ));
                self.items.push(format!(
                    "fn {use_}<r: region>[g: {e}](y: Ref[r] {k}) -> Int {{ let p = &*y; if p.v < 10 {{ g.go(); {need}(p.v) }} else {{ 0 }} }}"
                ));
                format!("with {g} = {h}(&mut {o}) {{ {use_}[{g}]({at}) }}")
            }
            _ => {
                let (s, d) = (self.fresh("Sx"), self.fresh("dx"));
                self.items.push(format!(
                    "fn {use_}(o: &mut Option<Arena>, p: &{k}) -> Int {{ let n = p.v; {empty}(o); n +% p.v }}"
                ));
                self.items.push(format!(
                    "struct {s}: destruct {{ o: Option<Arena>, p: &{k} }} drop {{ let n = {use_}(&mut self.o, self.p); () }}"
                ));
                format!("{{ let {d} = {s} {{ o: {mk}[{b}](), p: &*{at} }}; destroy {d}; 0 }}")
            }
        };
        out.push(format!(
            "{{ let {a} = arena[{al}](); let {y} = alloc_ref({a}, {k} {{ v: 3 }}); let {c} = arena[{al}](); let {z} = alloc_ref({c}, {k} {{ v: 4 }}); with {b} = {w}[{al}]({y}) {{ let {o} = {mk}[{b}](); {call} }}; () }};"
        ));
    }
    /// A capability whose clause runs a callback holds a node in its state and relies on what it
    /// read there; what the run writes is that node: the closure handed, another capability, one
    /// made over a parameter, a second instance of a `with` (decision 16640). Neighbour: a node
    /// of another arena.
    fn cap_beside_writer(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (k, v, go, h, w, need) = (
            self.fresh("Kx"),
            self.fresh("Vx"),
            self.fresh("Gx"),
            self.fresh("Hx"),
            self.fresh("Wx"),
            self.fresh("needx"),
        );
        let (a, y, c, z, g, s, use_) = (
            self.fresh("ax"),
            self.fresh("yx"),
            self.fresh("cx"),
            self.fresh("zx"),
            self.fresh("gx"),
            self.fresh("sx"),
            self.fresh("usex"),
        );
        self.items
            .push(format!("struct {k}: forget copy {{ v: Int }}"));
        self.items.push(format!(
            "effect {v} {{ tail op visit(f: fn() -> Unit) -> Int; }}"
        ));
        self.items
            .push(format!("effect {go} {{ tail op go() -> Unit; }}"));
        self.items
            .push(format!("fn {need}(x: Int) -> Int requires x < 10 {{ x }}"));
        self.items.push(format!(
            "handler {h}<r: region>(y: Ref[r] {k}) for {v} {{ tail visit(f: fn() -> Unit) {{ let y = self.y; let p = &*y; if p.v < 10 {{ f(); {need}(p.v) }} else {{ 0 }} }} }}"
        ));
        self.items.push(format!(
            "handler {w}<r: region>(y: Ref[r] {k}) for {go} {{ tail go() {{ let y = self.y; y.v = 99 }} }}"
        ));
        let at = match self.chance(0.35) {
            true => &z,
            false => &y,
        };
        let call = match self.rng.below(5) {
            0 => format!("{g}.visit(|| -> Unit {{ {at}.v = 99 }})"),
            1 => {
                self.items.push(format!(
                    "fn {use_}[g: {v}](f: fn() -> Unit) -> Int {{ g.visit(f) }}"
                ));
                format!("{use_}[{g}](|| -> Unit {{ {at}.v = 99 }})")
            }
            2 => {
                self.items.push(format!(
                    "fn {use_}[g: {v}, w: {go}]() -> Int {{ g.visit(|| -> Unit {{ w.go() }}) }}"
                ));
                format!("with {s} = {w}({at}) {{ {use_}[{g}, {s}]() }}")
            }
            3 => {
                self.items.push(format!(
                    "fn {use_}<r: region>[g: {v}](y: Ref[r] {k}) -> Int {{ g.visit(|| -> Unit {{ y.v = 99 }}) }}"
                ));
                format!("{use_}[{g}]({at})")
            }
            _ => {
                let (e, t, x) = (self.fresh("Ex"), self.fresh("Tx"), self.fresh("tx"));
                self.items
                    .push(format!("effect {e} {{ tail op two() -> Int; }}"));
                self.items.push(format!(
                    "handler {t}[g: {v}, w: {go}] for {e} {{ tail two() {{ g.visit(|| -> Unit {{ w.go() }}) }} }}"
                ));
                format!("with {s} = {w}({at}) {{ with {x} = {t}[{g}, {s}] {{ {x}.two() }} }}")
            }
        };
        out.push(format!(
            "{{ let {a} = arena[{al}](); let {y} = alloc_ref({a}, {k} {{ v: 3 }}); let {c} = arena[{al}](); let {z} = alloc_ref({c}, {k} {{ v: 4 }}); let n = with {g} = {h}({y}) {{ {call} }}; () }};"
        ));
    }

    /// A slot declared in a guarded block holds an arena over a handler installed inside it,
    /// where an abort crosses that `with` and then ends the block on its way to the guard
    /// (decision 16575), in one arm or two, by a `cancel`, the slot an `Option`. Neighbour: the
    /// slot refilled over the outer allocator before the abort.
    fn guarded_slot_abort(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (e, h, up) = (self.fresh("Ex"), self.fresh("Hx"), self.fresh("Ux"));
        let (mk, s, b, c) = (
            self.fresh("mkx"),
            self.fresh("sx"),
            self.fresh("bx"),
            self.fresh("cx"),
        );
        self.items
            .push(format!("effect {e} {{ once op quit() -> Unit; }}"));
        let clause = match self.chance(0.5) {
            true => "cancel k",
            false => "cancel k; ()",
        };
        self.items.push(format!(
            "handler {h} for {e} {{ once quit() cont k {{ {clause} }} }}"
        ));
        self.items.push(format!(
            "handler {up}[up: Alloc](mut n: Int) for Alloc region up {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(m: Mem[_]) {{ self.n = self.n +% 1; up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items.push(format!(
            "fn {mk}[b: Alloc]() -> Option<Arena> {{ let a = arena[b](); let r = alloc_ref(a, 5); Some<Arena>(a) }}"
        ));
        let refill = match self.chance(0.35) {
            true => format!(" {s} = {mk}[{al}]();"),
            false => String::new(),
        };
        let cond = self.cond().code;
        let mut code = format!(
            "{{ let {s} = {mk}[{al}](); with {b} = {up}[{al}](0) {{ {s} = {mk}[{b}]();{refill} if {cond} {{ {c}.quit() }} else {{ () }}; {s} = {mk}[{al}]() }}; () }} on_abort {{ () }}"
        );
        if self.chance(0.4) {
            code = format!("{{ {code}; () }} on_abort {{ () }}");
        }
        out.push(format!("with {c} = {h} {{ {code} }};"));
    }

    /// A `US` local holding a heap box, `{ … } on_abort { s.b = w; destroy s; }` completing it
    /// on an abort that then ends it, then completed and destroyed on the normal path: the
    /// guard or an outer guard destroys it (A-init-guard-complete-destroy, -outer-destroy),
    /// either possibly inside a `with` the abort crosses on its way to its target (decision
    /// 837). The hole variant's guard leaves the completed `s` to the abort
    /// (R-init-guard-complete-abort, R-init-guard-whole-past-with).
    fn init_guard(&mut self, out: &mut Vec<String>, ill: bool, al: &str) {
        self.need("US");
        let (tc, wrap) = self.abort_target();
        let o = self.open_target(&tc, wrap);
        let s = self.fresh("ugs");
        let (v, w) = (self.simple_int().code, self.simple_int().code);
        let throw = self.abort_to(&tc);
        // A box the guarded block itself initialises before it may abort, which the guard
        // destroys (decision 3060); the hole variant's guard stores a new one after.
        if self.chance(0.35) {
            let again = if ill {
                format!(" {s} = new[{al}] N {{ x: {w} }};")
            } else {
                String::new()
            };
            let inner = vec![format!(
                "{{ let {s}: Box[heap] N = uninit; {{ {s} = new[{al}] N {{ x: {v} }}; {throw} }} on_abort {{ destroy {s};{again} }}; destroy {s}; }};"
            )];
            self.close_opt(o, inner, out);
            return;
        }
        let outer = !ill && self.chance(0.3);
        let done = if ill || outer {
            String::new()
        } else {
            format!(" destroy {s};")
        };
        let mut guarded = format!("{{ {throw} }} on_abort {{ {s}.b = {w};{done} }}");
        if outer {
            guarded = format!("{{ {guarded} }} on_abort {{ destroy {s}; }}");
        }
        if self.chance(0.4) {
            let (h, c) = (self.catch_item(), self.fresh("c"));
            guarded = format!("with {c} = {h} {{ {guarded} }}");
        }
        let inner = vec![format!(
            "{{ let {s}: US = uninit; {s}.a = new[{al}] N {{ x: {v} }}; {guarded}; {s}.b = {v}; destroy {s}; }};"
        )];
        self.close_opt(o, inner, out);
    }

    /// `let x: Int = uninit; with c = Catch { …; x = v; … }; x`: the hole variant may abort to
    /// `c` before `x` is set, so the read after the `with` finds it uninitialised.
    fn init_abort(&mut self, out: &mut Vec<String>, d: u32, ill: bool) {
        let h = self.catch_item();
        let (c, x) = (self.fresh("c"), self.fresh("ua"));
        let v = self.simple_int().code;
        out.push(format!("let {x}: Int = uninit;"));
        let o = self.open_with(format!("with {c} = {h}"));
        self.declare(c.clone(), Ty::Cap(CapK::Throw), Deps::new());
        let mut body = Vec::new();
        if ill {
            body.push(self.abort_to(&c));
        }
        body.push(format!("{x} = {v};"));
        body.extend(self.hole_filler(d));
        if !ill && self.chance(0.5) {
            body.push(self.abort_to(&c));
        }
        self.close_with(o, body, None, out);
        let id = self.declare(x, Ty::Int, Deps::new());
        let r = self.read(id);
        self.let_val(out, Ty::Int, r, 0.0);
    }

    /// A local declared before a bounded loop whose body changes its state, read after the
    /// loop (decision 8720): a counted `for` over `0..k`, empty when `k <= 0`, setting an `Int`
    /// whole (R-for-init-empty-range) or a `PF` field by field (R-for-init-fields-empty-range),
    /// or assigning a moved `SF` again (R-for-reinit-moved-empty-range); or a variant loop over
    /// `VoidF`, which has none, setting an `Int` (R-field-loop-no-variant-init). The hole
    /// variant reads the local after the loop, which ran no iteration on some path; the
    /// neighbours read it only in the body, set it before the loop, or move and assign it in
    /// each iteration (A-for-init-read-in-body, A-for-reassign-initialised,
    /// A-for-reinit-each-iteration).
    fn init_for(&mut self, out: &mut Vec<String>, d: u32) {
        let ill = self.chance(0.5);
        let (x, i, acc) = (self.fresh("uf"), self.fresh("i"), self.fresh("acc"));
        let (v, w) = (self.simple_int().code, self.simple_int().code);
        // The hole variant mostly runs the path of no iteration, so its run reads the local.
        let k = match self.rng.below(if ill { 10 } else { 3 }) {
            1 => self.simple_int().code,
            2 => format!("{}", 1 + self.rng.below(3)),
            _ => "0".to_string(),
        };
        let saved = (self.loop_floor, self.loops);
        self.loop_floor = self.vars.len();
        self.loops += 1;
        let filler = self.hole_filler(d);
        (self.loop_floor, self.loops) = saved;
        let filler = match filler.is_empty() {
            true => String::new(),
            false => format!(" {};", render_block(&filler, None)),
        };
        let head = format!("for {i} in 0..{k}");
        let (decl, body, after) = match self.rng.below(7) {
            // An `Int` set whole: after the loop, only in the body, or set before it too.
            0..=2 => match (ill, self.rng.below(2)) {
                (true, _) => (
                    format!("let {x}: Int = uninit;"),
                    format!("{x} = {v};"),
                    x.clone(),
                ),
                (false, 0) => (
                    format!("let {x}: Int = uninit; let {acc} = {w};"),
                    format!("{x} = {v}; {acc} = {acc} +% {x};"),
                    acc.clone(),
                ),
                (false, _) => (
                    format!("let {x}: Int = {w};"),
                    format!("{x} = {v};"),
                    x.clone(),
                ),
            },
            // A `PF` set field by field, or set before the loop and written in it.
            3 | 4 => {
                self.need("PF");
                let before = if ill {
                    String::new()
                } else {
                    format!(" {x}.a = {w}; {x}.b = 0;")
                };
                (
                    format!("let {x}: PF = uninit;{before}"),
                    format!("{x}.a = {v}; {x}.b = {i};"),
                    format!("{x}.a +% {x}.b"),
                )
            }
            // A moved `SF` assigned again, or moved and assigned again in each iteration.
            5 => {
                self.need("SF");
                let decl = format!("let {x} = SF {{ a: {w} }};");
                match ill {
                    true => (
                        format!("{decl} let {acc} = take_sf({x});"),
                        format!("{x} = SF {{ a: {v} }};"),
                        format!("{acc} +% take_sf({x})"),
                    ),
                    false => (
                        decl,
                        format!("let {acc} = take_sf({x}); {x} = SF {{ a: {acc} +% {v} }};"),
                        format!("take_sf({x})"),
                    ),
                }
            }
            // A variant loop over an enum with no variant.
            _ => {
                self.need("VoidF");
                let f = self.fresh("fvoid");
                let decl = match ill {
                    true => "let x: Int = uninit;",
                    false => "let x: Int = 0;",
                };
                self.items.push(format!(
                    "fn {f}<T: reflect>(v: Int) -> Int {{\n    {decl}\n    comptime for c in variants<T>() {{ x = v }};\n    x\n}}"
                ));
                self.let_val(out, Ty::Int, Val::int(format!("{f}<VoidF>({v})")), 0.0);
                return;
            }
        };
        out.push(decl);
        out.push(format!("{head} {{ {body}{filler} }};"));
        self.let_val(out, Ty::Int, Val::int(after), 0.0);
    }

    /// A generic struct whose drop glue destroys its `T` field (decision 458:
    /// R-glue-struct-drops-cap-name, A-glue-struct-drops-effect). The glue's capability is of
    /// the bound's effect, named `fs`, `c` or `Fs`; the hole variant's is named `Fs` but is of
    /// another effect, whose handler is also in scope at the release.
    fn glue_drops_bound(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("File");
        self.need("FsLog");
        let ill = self.chance(0.3);
        let other = (ill || self.chance(0.3)).then(|| {
            let (e, h) = (self.fresh("Lg"), self.fresh("HLg"));
            self.items.push(format!(
                "effect {e} {{ tail op log(m: Str) -> Unit; }}\nhandler {h} for {e} {{ tail log(m: Str) {{ event(\"{h}\") }} }}"
            ));
            (e, h)
        });
        let glue = match &other {
            Some((e, _)) if ill => format!("drop[Fs: {e}] {{ let v = self.v; destroy v }}"),
            _ => self
                .rng
                .pick(&[
                    "drop[fs: Fs] { let v = self.v; destroy[fs] v }",
                    "drop[c: Fs] { let v = self.v; destroy v }",
                    "drop[Fs: Fs] { let v = self.v; destroy[Fs] v }",
                ])
                .to_string(),
        };
        let w = self.fresh("DropsW");
        self.items
            .push(format!("struct {w}<T>: destruct {{ v: T }} {glue}"));
        let v = self.simple_int().code;
        let (ty, val) = match self.rng.below(4) {
            0 | 1 => ("File".to_string(), format!("File {{ fd: {v} }}")),
            2 => (
                format!("{w}<File>"),
                format!("{w}<File> {{ v: File {{ fd: {v} }} }}"),
            ),
            _ => ("Int".to_string(), v),
        };
        let lo = other.map(|(_, h)| {
            let l = self.fresh("l");
            self.open_with(format!("with {l} = {h}"))
        });
        let fs = self.fresh("fs");
        let o = self.open_with(format!("with {fs} = FsLog"));
        self.declare(fs.clone(), Ty::Cap(CapK::Fs), Deps::new());
        // Before the value exists: the model does not know it must be destroyed on an abort.
        let mut body = self.hole_filler(d);
        let x = self.fresh("dw");
        body.push(format!("let {x} = {w}<{ty}> {{ v: {val} }};"));
        body.push(if lo.is_none() && self.chance(0.5) {
            format!("destroy[{fs}] {x};")
        } else {
            format!("destroy {x};")
        });
        let mut inner = Vec::new();
        self.close_with(o, body, None, &mut inner);
        self.close_opt(lo, inner, out);
    }

    /// A fact learnt where code runs after it (decisions 689 to 691): `lo < hi && d` and
    /// `n <= i || d` with `d` evaluated after the test (R-overflow-fact-and-write,
    /// R-overflow-fact-or-write), a counted `for` whose upper bound is evaluated after its lower
    /// one (R-for-bound-hi-writes), an `on_abort` block run after its expression wrote
    /// (R-overflow-fact-guard-write), a canonical consumer with an entry fact
    /// (R-entry-fact-canonical-consumer), and a counted `for` that may run no iteration
    /// (R-for-empty-range-shift, decision 1480). The hole variants write what the fact names in
    /// between (or establish nothing for the consumer, or leave the range empty); the neighbours
    /// write nothing it names (or loop over a range that is not empty).
    fn fact_after_test(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(0.3);
        let f = self.fresh("fact_f");
        let a = self.rng.below(4);
        let b = a + 1 + self.rng.below(5);
        let call = match self.rng.below(6) {
            0 => {
                let d = if ill {
                    "{ lo = 64usize; true }"
                } else {
                    self.rng
                        .pick(&["hi <= 100usize", "if hi == 9usize { false } else { true }"])
                };
                self.items.push(format!(
                    "fn {f}(lo: usize, hi: usize) -> usize {{\n    if if lo < hi {{ {d} }} else {{ false }} {{ sub_proved(hi, lo) }} else {{ 0usize }}\n}}"
                ));
                format!("{f}({a}usize, {b}usize)")
            }
            1 => {
                let d = if ill {
                    "{ i = 64usize; false }"
                } else {
                    "i == 7usize"
                };
                self.items.push(format!(
                    "fn {f}(i: usize, n: usize) -> usize {{\n    if if n <= i {{ true }} else {{ {d} }} {{ 0usize }} else {{ sub_proved(n, i) }}\n}}"
                ));
                format!("{f}({a}usize, {b}usize)")
            }
            2 => {
                let hi = if ill {
                    "{ n = 50usize; 60usize }"
                } else {
                    "{ 9usize }"
                };
                self.items.push(format!(
                    "fn {f}(n: usize) -> usize {{\n    let s = 0usize;\n    for i in n..{hi} {{ s = sub_proved(i, n); }};\n    s\n}}"
                ));
                format!("{f}({a}usize)")
            }
            3 => {
                let (h, both) = (self.fresh("FactCatch"), self.fresh("fact_both"));
                self.items.push(format!(
                    "handler {h} for Throw {{ raise throw(m: Str) {{ () }} }}"
                ));
                self.items
                    .push(format!("fn {both}(a: Unit, b: Unit) -> Unit {{ () }}"));
                let w = if ill { "k" } else { "m" };
                self.items.push(format!(
                    "fn {f}() -> usize {{\n    let k = {b}usize;\n    let m = 0usize;\n    with c = {h} {{\n        if 0usize < k {{\n            {both}({{ {w} = 0usize; () }}, c.throw(\"x\")) on_abort {{ let z = div_proved(10usize, k); () }};\n        }} else {{ () }};\n    }};\n    m\n}}"
                ));
                format!("{f}()")
            }
            4 => {
                let lo = if ill { "n" } else { "0usize" };
                self.items.push(format!(
                    "fn {f}(n: usize) -> usize {{\n    for i in {lo}..5usize {{ if 4usize < n {{ return 0usize }} else {{ () }} }};\n    sub_proved(4usize, n)\n}}"
                ));
                format!("{f}({}usize)", b + 3)
            }
            _ => {
                let (h, t) = (self.fresh("FactCatch"), self.fresh("FactTx"));
                let (rb, cm) = (self.fresh("fact_rb"), self.fresh("fact_cm"));
                self.items.push(format!(
                    "handler {h} for Throw {{ raise throw(m: Str) {{ () }} }}"
                ));
                self.items.push(format!(
                    "#[on_abort = {rb}]\nstruct {t}: linear {{ k: usize }}\nfn {rb}(tx: {t}) -> Unit requires 0usize < tx.k {{ let z = div_proved(10usize, tx.k); discard tx }}\nfn {cm}(tx: {t}) -> Unit {{ discard tx }}"
                ));
                let body = if ill {
                    format!(
                        "let tx = {t} {{ k: 0usize }};\n        c.throw(\"x\") on_abort tx;\n        {cm}(tx)"
                    )
                } else {
                    format!(
                        "let tx = {t} {{ k: {b}usize }};\n        if 0usize < tx.k {{ c.throw(\"x\") on_abort tx; {cm}(tx) }} else {{ {cm}(tx) }}"
                    )
                };
                self.items.push(format!(
                    "fn {f}() -> usize {{\n    with c = {h} {{\n        {body}\n    }};\n    0usize\n}}"
                ));
                format!("{f}()")
            }
        };
        let v = Val::int(format!("wrap<usize, Int>({call})")).calling(true);
        self.let_val(out, Ty::Int, v, 0.0);
    }

    /// An operation operand of `usize` offset by a literal (hole 4560, R-fact-operand-range-
    /// target-term and -flip): its type's range is the widest target's, not the 32-bit floor
    /// `require` checks against. The hole variants rest the proof on that floor (a term past it,
    /// or a literal at it minus a remainder by a divisor past it); the neighbours bound the
    /// operation by its own operands (`a < t`, a divisor at most `2^32`).
    fn operand_type_range(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(0.3);
        let f = self.fresh("range_f");
        let call = if self.chance(0.5) {
            let fact = if ill { "4294967296usize <= t" } else { "a < t" };
            self.items.push(format!(
                "fn {f}(a: usize, b: usize, t: usize) -> usize requires b <= a, {fact} {{\n    add_proved(sub_proved(a, b), 1usize)\n}}"
            ));
            if ill {
                format!("{f}(18446744073709551615usize, 0usize, 4294967296usize)")
            } else {
                let a = self.rng.below(9);
                format!("{f}({a}usize, 0usize, {}usize)", a + 1)
            }
        } else {
            let fact = if ill { "" } else { ", b <= 4294967296usize" };
            self.items.push(format!(
                "fn {f}(a: usize, b: usize) -> usize requires 0usize < b{fact} {{\n    sub_proved(4294967295usize, rem_proved(a, b))\n}}"
            ));
            if ill {
                format!("{f}(1099511627775usize, 1099511627776usize)")
            } else {
                format!("{f}({}usize, 4294967296usize)", self.rng.below(9))
            }
        };
        let v = Val::int(format!("wrap<usize, Int>({call})")).calling(true);
        self.let_val(out, Ty::Int, v, 0.0);
    }

    /// A proved division or remainder whose dividend is no value of the fact fragment, a call's
    /// result or a wrapping operation on one, which R-OverflowFact clause 13 reads only for
    /// `MIN / -1` (decision 8780). The neighbours divide by a positive literal, a negative
    /// literal other than `-1` or a `const`; the unsound variants divide `i32::MIN`, reached
    /// through the call, by `-1` or by a divisor the facts keep only from `0`, which is `-1`.
    fn proved_dividend_unread(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(0.3);
        let m = self.fresh("dmin");
        self.items.push(format!(
            "fn {m}(k: i32) -> i32 {{ k -% 2147483647i32 -% 1i32 }}"
        ));
        let k = if ill { 0 } else { self.rng.below(4) };
        let a = match self.rng.below(3) {
            0 => format!("{m}({k}i32)"),
            1 => format!("{m}({k}i32) +% 0i32"),
            _ => format!("{m}({k}i32) -% 0i32"),
        };
        let op = self.rng.pick(&["div_proved", "rem_proved"]);
        let call = match (ill, self.rng.below(3)) {
            (true, 0) => {
                let q = self.fresh("dq");
                self.items.push(format!(
                    "fn {q}(d: i32) -> i32 {{ if d == 0i32 {{ 0i32 }} else {{ {op}({a}, d) }} }}"
                ));
                format!("{q}(0i32 -% 1i32)")
            }
            (true, _) => format!("{op}({a}, sub_proved(0i32, 1i32))"),
            (false, 0) => format!("{op}({a}, {}i32)", 1 + self.rng.below(12)),
            (false, 1) => format!("{op}({a}, sub_proved(0i32, {}i32))", 2 + self.rng.below(9)),
            (false, _) => {
                let c = self.fresh("DK").to_uppercase();
                let n = 2 + self.rng.below(9);
                self.items.push(format!("const {c}: i32 = {n}i32;"));
                format!("{op}({a}, {c})")
            }
        };
        let v = Val::int(format!("wrap<i32, Int>({call})")).calling(true);
        self.let_val(out, Ty::Int, v, 0.0);
    }

    /// A call of a `requires` function handed two `&mut` arguments under the `if` that proves
    /// its fact, judged where the arguments begin (R-EntryFact clause 3, decision 8781). The
    /// unsound variant writes the fact's field in the other operand, evaluated before the
    /// fact's place is borrowed, so the facts where the arguments begin are stale at entry.
    fn entry_two_mut(&mut self, out: &mut Vec<String>) {
        self.need("GE");
        let ill = self.chance(0.3);
        let f = self.fresh("two_mut");
        let first = !ill && self.chance(0.5);
        let (pa, pb) = if first { ("a", "b") } else { ("b", "a") };
        self.items.push(format!(
            "fn {f}({pa}: &mut GE, {pb}: &mut GE) -> Int requires a.hp >= 4 {{ b.atk = a.hp; a.hp }}"
        ));
        let (v, s) = (self.fresh("ge"), self.fresh("ge"));
        out.push(format!(
            "let {v} = GE {{ hp: {}, atk: 0 }};",
            4 + self.rng.below(6)
        ));
        out.push(format!("let {s} = GE {{ hp: 0, atk: 0 }};"));
        let other = if ill {
            format!("{{ {v}.hp = 0; &mut {s} }}")
        } else {
            format!("&mut {s}")
        };
        let args = if first {
            format!("&mut {v}, {other}")
        } else {
            format!("{other}, &mut {v}")
        };
        let call = format!("if 4 <= {v}.hp {{ {f}({args}) }} else {{ 0 }}");
        self.let_val(out, Ty::Int, Val::int(call).calling(true), 0.0);
    }

    /// A function declaring `ensures result.lo < 8`, or `Some(p) => p.lo < 8`, returning a literal
    /// of a fresh struct whose `lo` is a local, indexed by at its call (decision 11585). The
    /// unsound variant's later field rewrites that local, so its term read after the literal is
    /// not `lo`'s value (R-ensures-literal-later-write); the neighbours write nothing in the
    /// literal, or rewrite the local in a statement before it.
    fn ensures_literal_write(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(0.3);
        let s = self.fresh("ELit");
        self.items.push(format!(
            "struct {s}: forget copy {{ lo: usize, hi: usize }}"
        ));
        let lit = if ill {
            format!("let k = 20usize; {s} {{ lo: k, hi: {{ k = 0usize; 0usize }} }}")
        } else if self.chance(0.5) {
            format!("let k = 3usize; {s} {{ lo: k, hi: 5usize }}")
        } else {
            format!("let k = 20usize; k = 3usize; {s} {{ lo: k, hi: 0usize }}")
        };
        let f = self.fresh("lit_ens");
        let a = self.fresh("arr");
        out.push(format!("let {a} = array_repeat(1, 8usize);"));
        let call = if self.chance(0.5) {
            self.items
                .push(format!("fn {f}() -> {s} ensures result.lo < 8 {{ {lit} }}"));
            format!("array_get(&{a}, {f}().lo)")
        } else {
            let lit = lit.replacen(&format!("{s} {{"), &format!("Some<{s}>({s} {{"), 1) + ")";
            self.items.push(format!(
                "fn {f}() -> Option<{s}> ensures Some(p) => p.lo < 8 {{ {lit} }}"
            ));
            format!("match {f}() {{ Some(p) => array_get(&{a}, p.lo), None => 0 }}")
        };
        self.let_val(out, Ty::Int, Val::int(call).calling(true), 0.0);
    }

    /// A comparison whose right operand is a call promising `result == 8` that writes the
    /// local its left operand reads (decision 11978): the branch is read after the write, so it
    /// learns nothing of the local (R-fact-cmp-operand-writes-lt, -ne); the neighbours pass the
    /// local by value, which writes nothing, and index under `x < 8` or, past `x == 8`, under
    /// `x <= 8`, which the `else`'s `x != 8` tightens.
    fn compare_operand_write(&mut self, out: &mut Vec<String>) {
        let (ill, lt) = (self.chance(0.3), self.chance(0.5));
        let (f, x, a) = (self.fresh("cmp_w"), self.fresh("cx"), self.fresh("arr"));
        // Past `x < 8` the write leaves 100; past `x == 8`, which tested the old 0, it leaves 8.
        let written = if lt { 100 } else { 8 };
        let (param, body, arg) = if ill {
            let body = format!("*p = {written}usize; 8usize");
            ("p: &mut usize", body, format!("&mut {x}"))
        } else {
            ("p: usize", "8usize".to_string(), x.clone())
        };
        self.items.push(format!(
            "fn {f}({param}) -> usize ensures result == 8 {{ {body} }}"
        ));
        out.push(format!("let {a} = array_repeat(1, 8usize);"));
        out.push(format!("let {x} = 0usize;"));
        let test = if lt {
            format!("if {x} < {f}({arg}) {{ array_get(&{a}, {x}) }} else {{ 0 }}")
        } else {
            format!(
                "if {x} == {f}({arg}) {{ 0 }} else {{ if {x} <= 8usize {{ array_get(&{a}, {x}) }} else {{ 0 }} }}"
            )
        };
        self.let_val(out, Ty::Int, Val::int(test).calling(true), 0.0);
    }

    /// Writes through handler state `self.f` that M3's place typing must see (decision 460):
    /// an invariant field of a struct in state (R-invariant-handler-state), a `Buf`'s length
    /// (R-buf-field-write-handler-state), a slice's length (R-slice-len-write-handler-state).
    /// The neighbours write another field of state or only read the length.
    fn state_place_write(&mut self, out: &mut Vec<String>, d: u32) {
        self.need("Pk");
        let ill = self.chance(0.3);
        let hn = self.fresh("h");
        let v = self.simple_int().code;
        let heap = self.cap(CapK::Alloc).zip(self.cap(CapK::Free));
        match (self.rng.below(3), heap) {
            (1, Some((al, fr))) => {
                self.need("bpeek");
                let h = self.fresh("BufSt");
                let write = if ill {
                    "self.v.len = 100usize; "
                } else {
                    self.rng.pick(&[
                        "self.n = 7; ",
                        "self.n = self.n +% 1; ",
                        "let k = self.v.len; ",
                    ])
                };
                self.items.push(format!(
                    "handler {h}<r: region>[f: Free[r]](v: Buf<Int>[r], mut n: Int) for Pk {{\n    tail poke() {{ {write}bpeek(&self.v) +% self.n }}\n    finally {{ let v = self.v; destroy[f] v }}\n}}"
                ));
                let b = self.fresh("bv");
                out.push(format!("let {b} = buf_with_capacity<Int>[{al}](1usize);"));
                out.push(format!("buf_push<Int>[{al}](&mut {b}, {v});"));
                let o = self.open_with(format!("with {hn} = {h}[{fr}]({b}, 0)"));
                let body = self.hole_filler(d);
                self.close_with(o, body, Some(format!("{hn}.poke()")), out);
            }
            (2, Some((al, fr))) => {
                self.need("speek");
                let h = self.fresh("SliceSt");
                let write = if ill {
                    "self.s.len = 100usize; "
                } else {
                    self.rng.pick(&["", "let k = self.s.len; "])
                };
                self.items.push(format!(
                    "handler {h}(mut s: &mut Slice Int) for Pk {{ tail poke() {{ {write}speek(&*self.s) }} }}"
                ));
                let b = self.fresh("sv");
                out.push(format!("let {b} = buf_with_capacity<Int>[{al}](4usize);"));
                out.push(format!("buf_push<Int>[{al}](&mut {b}, {v});"));
                let code = format!(
                    "if 1usize <= {b}.len {{ with {hn} = {h}(buf_slice_mut<Int>(&mut {b}, 0usize, 1usize)) {{ {hn}.poke() }} }} else {{ 0 }}"
                );
                self.let_val(out, Ty::Int, Val::int(code), 0.0);
                out.push(format!("destroy[{fr}] {b};"));
            }
            _ => {
                self.need("Lv");
                let h = self.fresh("InvSt");
                let write = if ill {
                    let k = self.rng.pick(&["11u8", "20u8", "40u8"]);
                    format!("self.l.lvl = {k}; ")
                } else {
                    self.rng
                        .pick(&["self.l.hits = 20u8; ", "self.l.hits = self.l.lvl; ", ""])
                        .to_string()
                };
                self.items.push(format!(
                    "handler {h}(mut l: Lv) for Pk {{ tail poke() {{ {write}lv_bump(self.l) }} }}"
                ));
                let lvl = self.rng.pick(&["0u8", "3u8", "10u8"]);
                let o = self.open_with(format!("with {hn} = {h}(Lv {{ lvl: {lvl}, hits: 0u8 }})"));
                let body = self.hole_filler(d);
                self.close_with(o, body, Some(format!("{hn}.poke()")), out);
            }
        }
    }

    /// An element borrow of a `Buf` (`buf_ref`, `buf_mut`, or a view `buf_slice` read through
    /// `slice_ref`) used after a call handed `&mut` of the buffer (decision 551):
    /// `buf_pop` and `buf_push`, directly or in a helper whose footprint is theirs, change which
    /// elements are live or where they live (R-buf-elem-borrow-pop, R-buf-elem-borrow-push,
    /// R-slice-pop-ends-view, R-buf-elem-borrow-pop-helper); `buf_replace`, directly or in a
    /// helper, writes elements only and keeps the borrow (A-footprint-buf-replace). The elements
    /// are a non-`copy` struct, so a slot `buf_pop` moved out is uninitialised to the `raw`
    /// monitor. Or an `on_abort` block stores the `buf_ref` into an outer local, used after the
    /// `with` and the call (R-guard-store-element-pop-after; decision 709).
    fn elem_borrow_write(&mut self, out: &mut Vec<String>, d: u32) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return self.state_place_write(out, d);
        };
        self.need("EP");
        let [b, e, q, o, y] = ["eb", "ee", "eq", "eo", "ey"].map(|n| self.fresh(n));
        let i = self.rng.pick(&["0usize", "1usize"]);
        let j = self.rng.pick(&["0usize", "1usize"]);
        let (lend, used) = match self.rng.below(3) {
            0 => (format!("buf_ref<EP>(&{b}, {i})"), format!("{e}.n")),
            1 => (format!("buf_mut<EP>(&mut {b}, {i})"), format!("{e}.n")),
            _ => (
                format!("buf_slice<EP>(&{b}, 0usize, 2usize)"),
                format!(
                    "if {i} < {e}.len {{ let {q} = slice_ref<EP>({e}, {i}); {q}.n }} else {{ 0 }}"
                ),
            ),
        };
        let write = match self.rng.below(12) {
            0..=2 => format!("let {o} = buf_pop<EP>(&mut {b});"),
            3 | 4 => {
                self.need("ep_pop");
                format!("let {o} = ep_pop(&mut {b});")
            }
            5 | 6 => format!("buf_push<EP>[{al}](&mut {b}, EP {{ n: 9 }});"),
            7 => format!(
                "if {b}.len < {b}.cap {{ let {y} = EP {{ n: 9 }}; buf_push_within_capacity<EP>(&mut {b}, {y}) }} else {{ () }};"
            ),
            8 | 9 => {
                format!("let {y} = EP {{ n: 9 }}; let {o} = buf_replace<EP>(&mut {b}, {j}, {y});")
            }
            10 => {
                self.need("ep_put");
                format!("let {o} = ep_put(&mut {b}, {j});")
            }
            _ => format!("let {o} = {b}.len;"),
        };
        let cap = self.rng.pick(&["2usize", "3usize"]);
        out.push(format!("let {b} = buf_with_capacity<EP>[{al}]({cap});"));
        for n in [1, 2] {
            out.push(format!("buf_push<EP>[{al}](&mut {b}, EP {{ n: {n} }});"));
        }
        if self.chance(0.2) {
            let (r, z, c) = (self.fresh("er"), self.fresh("ez"), self.fresh("c"));
            let h = self.catch_item();
            out.push(format!(
                "let {z} = EP {{ n: 0 }}; let {r} = &{z}; with {c} = {h} {{ {c}.throw(\"g\") on_abort {{ if 1usize < {b}.len {{ {r} = buf_ref<EP>(&{b}, {i}); () }} else {{ () }} }}; }}; {write}"
            ));
            self.let_val(out, Ty::Int, Val::int(format!("{r}.n")), 0.0);
        } else {
            let code =
                format!("if 1usize < {b}.len {{ let {e} = {lend}; {write} {used} }} else {{ 0 }}");
            self.let_val(out, Ty::Int, Val::int(code), 0.0);
        }
        out.push(format!("destroy[{fr}] {b};"));
    }

    /// A payload borrow into element `i` of a `Buf<ES>`, read after a call writes element `j`
    /// of its storage (decision 5345): `buf_replace` (footprint `{[i]}`), or a helper doing it
    /// at its own parameter (`es_clear`, `{[i]}` handed on) or through another (`es_wrap`).
    /// The hole variant writes the borrowed slot, which the call's footprint covers, so its
    /// activation ends the borrow's loan (R-Loan); the neighbour writes the other slot, apart
    /// from the borrow's range, or reads `len` only, and keeps it (R-Footprint clauses 6, 8).
    fn elem_footprint_write(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        self.need("ES");
        let [b, p, x, o] = ["fb", "fp", "fx", "fo"].map(|n| self.fresh(n));
        let i = self.rng.pick(&["0usize", "1usize"]);
        let j = self.rng.pick(&["0usize", "1usize"]);
        let write = match self.rng.below(4) {
            0 => format!("let {o} = buf_replace<ES>(&mut {b}, {j}, E);"),
            1 => {
                self.need("es_clear");
                format!("es_clear(&mut {b}, {j});")
            }
            2 => {
                self.need("es_wrap");
                format!("es_wrap(&mut {b}, {j});")
            }
            _ => format!("let {o} = {b}.len;"),
        };
        out.push(format!("let {b} = buf_with_capacity<ES>[{al}](2usize);"));
        for n in [1, 2] {
            out.push(format!("buf_push<ES>[{al}](&mut {b}, F({n}));"));
        }
        let code = format!(
            "if 1usize < {b}.len {{ let {p} = buf_mut<ES>(&mut {b}, {i}); match &mut *{p} {{ F({x}) => {{ {write} *{x} }}, E => 0 }} }} else {{ 0 }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
        out.push(format!("destroy[{fr}] {b};"));
    }

    /// A shared borrow of a box's contents, `x`, that an `&mut` `m` lends, read after a call
    /// replaces the box behind `m` and the old one is destroyed (decisions 5375-5377): a callee
    /// writing `**r` (`mb_set`) or through the `&mut` it copies out of `*r` (`mb_swap`), a
    /// result handed out from behind `m` and written through, taken before the borrow or after
    /// it as a lending cursor's item is (`mb_get`), or a write through `m` under a result
    /// borrowing behind it (`mb_peek`). The hole variant reads the borrow after the write
    /// (R-Loan; unchecked, object-liveness); the neighbour reads it first.
    fn mut_behind_write(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        let [x, m, w, p, o, t] = ["bx", "bm", "bw", "bp", "bo", "bt"].map(|n| self.fresh(n));
        let new = format!("new[{al}] (5)");
        let get = format!("let {p} = mb_get(&mut {m});");
        let (key, before, write) = match self.rng.below(5) {
            0 => ("mb_set", "", format!("let {o} = mb_set(&mut {m}, {new});")),
            1 => (
                "mb_swap",
                "",
                format!("let {o} = mb_swap(&mut {m}, {new});"),
            ),
            2 => (
                "mb_get",
                "",
                format!("{get} let {o} = replace({p}, {new});"),
            ),
            3 => (
                "mb_get",
                get.as_str(),
                format!("let {o} = replace({p}, {new});"),
            ),
            _ => ("mb_peek", "", format!("let {o} = replace({m}, {new});")),
        };
        self.need(key);
        let lend = match key {
            "mb_peek" => format!("mb_peek(&mut {m})"),
            _ => format!("&*{x}"),
        };
        out.push(format!(
            "let {x} = new[{al}] (1); let {m} = &mut {x}; {before} let {w} = {lend};"
        ));
        let read = format!("let {t} = *{w};");
        let freed = format!("destroy[{fr}] {o};");
        out.push(match self.chance(0.5) {
            true => format!("{write} {freed} {read}"),
            false => format!("{read} {write} {freed}"),
        });
        out.push(format!("destroy[{fr}] {x};"));
        self.let_val(out, Ty::Int, Val::int(t), 0.0);
    }

    /// A closure made in each pass of a loop the checker iterates twice (its counter's facts
    /// change), whose body runs an inner loop that writes byte array storage `b` and borrows it
    /// `&mut` into `s` for the next iteration: checked again in a fresh code unit, the inner loop
    /// starts from its previous fixpoint, where `s` holds the loan of `b` (decision 688). The
    /// hole writes through `s` after `b`'s write and before the reborrow
    /// (R-loop-closure-warm-loan, a dropped byte array to borrow-liveness); sloppier, `s` starts as
    /// an `Int` (R-loop-closure-warm-loan-ill-typed); the neighbour reborrows first
    /// (A-loop-closure-warm-loan-reborrowed).
    fn closure_loop_loan(&mut self, out: &mut Vec<String>) {
        let Some(pn) = self.cap(CapK::Panic) else {
            return;
        };
        let flaw = if self.chance(self.sloppy) {
            self.rng.below(3)
        } else {
            3
        };
        let init = if flaw == 2 {
            "0"
        } else {
            "slice_mut[pn](array_view_mut(&mut c), 1, 4)"
        };
        let (put, lend) = (
            "put_str[pn](s, 0usize, \"x\");",
            "s = slice_mut[pn](array_view_mut(&mut b), 1, 4);",
        );
        let body = if flaw < 3 {
            format!("{put} {lend}")
        } else {
            format!("{lend} {put}")
        };
        let (ob, ib) = (self.rng.pick(&[1, 2]), self.rng.pick(&[1, 2]));
        let call = if self.chance(0.8) { "f();" } else { "" };
        let name = self.fresh("loop_loan");
        self.items.push(format!(
            "fn {name}[pn: Panic]() -> Int {{\n    let i = 0u32;\n    loop {{\n        let f = || -> Unit {{\n            let b: Array[4] u8 = array_repeat(0u8, 4);\n            let c: Array[4] u8 = array_repeat(0u8, 4);\n            let s = {init};\n            let j = 0u32;\n            loop {{\n                b = array_repeat(0u8, 4);\n                {body}\n                if j < {ib}u32 {{ j = add_proved(j, 1u32) }} else {{ break }}\n            }};\n        }};\n        {call}\n        if i < {ob}u32 {{ i = add_proved(i, 1u32) }} else {{ break }}\n    }};\n    1\n}}"
        ));
        let call = Val::int(format!("{name}[{pn}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A closure with its own capability parameter (`fn[i: Io]`, or `fn[i: Panic]`) handed to a
    /// callee that supplies a handler of its own (cancelling, catching or not) or its own
    /// parameter, which the caller supplies; the caller holds a needs-drop `g`, guarded or not,
    /// the closure body one of its own, guarded or not, and the call is inside a `shield` or not.
    /// The closure's edges through its parameter are the callee's (A-closure-own-cap-…), except
    /// through what the callee hands on from the caller (R-closure-own-cap-callee-param-abort);
    /// a body local is crossed by them wherever the call is (R-closure-own-cap-shield-cancel,
    /// explicit-drop; decisions 1020, 1023).
    fn closure_own_cap(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (g, run, name) = (
            self.fresh("Og"),
            self.fresh("own_run"),
            self.fresh("own_cap"),
        );
        self.items.push(format!(
            "struct {g}: destruct {{}} drop {{ event(\"{g}\") }}"
        ));
        let io = self.chance(0.5);
        let (eff, op, local) = if io {
            let c = self.fresh("Ocancel");
            self.items.push(format!(
                "handler {c}[al: Alloc] for Io {{ once readable() cont k {{ cancel k; 0 }} }}"
            ));
            let local = match self.rng.below(3) {
                0 => format!("{c}[al]"),
                1 => "LocalExecutor".to_string(),
                _ => "WorkStealing".to_string(),
            };
            ("Io", "i.readable()".to_string(), local)
        } else {
            let c = self.fresh("Ocatch");
            self.catch_panic(&c, "caught", "0");
            ("Panic", "i.panic(\"x\")".to_string(), c)
        };
        let own_param = self.chance(0.4);
        let (params, supply) = if own_param {
            (format!("[al: Alloc, q: {eff}]"), "f[q]()".to_string())
        } else {
            (
                "[al: Alloc]".to_string(),
                format!("with l = {local} {{ f[l]() }}"),
            )
        };
        self.items.push(format!(
            "fn {run}{params}(f: fn[i: {eff}]() -> Int) -> Int {{ {supply} }}"
        ));
        let inner = match self.rng.below(3) {
            0 => format!("let h = {g} {{}}; {op}; destroy h; 2"),
            1 => format!("let h = {g} {{}}; {op} on_abort {{ destroy h }}; destroy h; 2"),
            _ => format!("{op}; 2"),
        };
        let caps = if own_param { "[al, c]" } else { "[al]" };
        let guard = if self.chance(0.5) {
            " on_abort { destroy g }"
        } else {
            ""
        };
        let mut call = format!("{run}{caps}(fn[i: {eff}] || -> Int {{ {inner} }}){guard}");
        if self.chance(0.4) {
            call = format!("shield {{ {call} }}");
        }
        let body = if own_param {
            format!("with c = {local} {{ let g = {g} {{}}; let v = {call}; destroy g; v }}")
        } else {
            format!("let g = {g} {{}}; let v = {call}; destroy g; v")
        };
        self.items
            .push(format!("fn {name}[al: Alloc]() -> Int {{ {body} }}"));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A closure that stores a borrow of `b.x` into storage outside it (a capture, or what an
    /// `&mut` parameter points to) and writes `b`, on every path or one, called directly or
    /// through a second closure; `*r` is read after the call or not. Store then write: the loan
    /// ends in the body, so the summary carries it ended to the call (R-closure-store-then-write,
    /// -branch, -nested, object-liveness; decision 717); write then store, or no read, are the
    /// neighbours (A-closure-write-then-store, A-closure-store-then-write-unread).
    fn closure_store_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let p = self.fresh("Sw");
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        let by_param = self.chance(0.4);
        let (params, holder, arg) = if by_param {
            ("q: &mut &Int", "q", "&mut r")
        } else {
            ("", "&mut r", "")
        };
        let store = format!("let o = replace({holder}, &b.x); forget o;");
        let mut write = format!("let m = replace(&mut b, new[a] {p} {{ x: 2 }}); destroy m;");
        if self.chance(0.4) {
            write = format!("if coin() {{ {write} }} else {{ () }};");
        }
        let body = if self.chance(0.75) {
            format!("{store} {write}")
        } else {
            format!("{write} {store}")
        };
        let call = if self.chance(0.4) {
            format!(
                "let g = |{params}| -> Unit {{ f({}); }}; g({arg});",
                if by_param { "q" } else { "" }
            )
        } else {
            format!("f({arg});")
        };
        let read = if self.chance(0.8) { "*r" } else { "0" };
        let name = self.fresh("store_write");
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let b = new[a] {p} {{ x: 1 }};\n    let s = 0;\n    let r = &s;\n    let f = |{params}| -> Unit {{ {body} }};\n    {call}\n    let v = {read};\n    destroy b;\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A closure that captures `s`, a borrow of the box `b`'s field (shared or `&mut`), and
    /// replaces `b` directly, writes through `s`, or writes neither; called directly or handed to
    /// a callback parameter; `*s` read after or not. The direct write ends `s`'s loan though the
    /// closure holds it (R-closure-write-under-captured-mut, -handed-…, object-liveness;
    /// decision 719); a write through `s` keeps it (A-closure-write-through-captured-mut).
    fn closure_write_under_loan(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, run) = (self.fresh("Wl"), self.fresh("run_cb"));
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        self.items
            .push(format!("fn {run}(g: fn() -> Unit) -> Unit {{ g() }}"));
        let excl = self.chance(0.5);
        let lend = if excl { "&mut b.x" } else { "&b.x" };
        let capture = self.rng.pick(&["let t = &s;", "let t = *s;"]);
        let write = match self.rng.below(3) {
            0 | 1 => format!("let m = replace(&mut b, new[a] {p} {{ x: 2 }}); destroy m;"),
            _ if excl => "*s = 5;".to_string(),
            _ => String::new(),
        };
        let call = if self.chance(0.5) {
            format!("{run}(f);")
        } else {
            "f();".to_string()
        };
        let read = if self.chance(0.8) { "*s" } else { "0" };
        let name = self.fresh("write_under_loan");
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let b = new[a] {p} {{ x: 1 }};\n    let s = {lend};\n    let f = || -> Unit {{ {capture} {write} }};\n    {call}\n    let v = {read};\n    destroy b;\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A shared borrow `w = &n` live across code that writes `n` through an `&mut n` held
    /// elsewhere (decision 6580): a perform on an instance whose field holds it, a call handed
    /// that capability, an instance whose Δ_inst does, an allocation through an allocator
    /// holding it, a `with`'s exit whose `finally` writes through it, `destroy` of a struct whose
    /// glue does, or such a struct handed to a call by value. The hole variant reads `*w` after
    /// that code (R-Loan; unchecked, frozen-referent); the neighbour reads it before. And a
    /// function result borrowing `*p` made before such an exit (R-Loan where it leaves) or after.
    fn inst_field_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [e, b, g, f, s, c, go] =
            ["Ib", "Ib", "Ig", "If", "Is", "Ic", "ib_go"].map(|n| self.fresh(n));
        let (eg, bf) = (format!("{e}G"), format!("{b}F"));
        self.items
            .push(format!("effect {e} {{ tail op bump() -> Unit; }}"));
        self.items
            .push(format!("effect {eg} {{ tail op go() -> Unit; }}"));
        self.items.push(format!(
            "handler {b}(mut m: &mut Int) for {e} {{ tail bump() {{ *self.m = *self.m +% 1 }} }}"
        ));
        self.items.push(format!(
            "handler {bf}(mut m: &mut Int) for {e} {{ tail bump() {{ () }} finally {{ *self.m = 9 }} }}"
        ));
        self.items.push(format!(
            "handler {g}[x: {e}] for {eg} {{ tail go() {{ x.bump() }} }}"
        ));
        self.items.push(format!(
            "struct {s}: destruct {{ r: &mut Int }} drop {{ *self.r = *self.r +% 1 }}"
        ));
        self.items
            .push(format!("struct {f}: forget {{ r: &mut Int }}"));
        self.items.push(format!(
            "handler {c}[up: Alloc](mut n: &mut Int) for Alloc region up {{\n    tail alloc(l: Layout) {{ *self.n = *self.n +% 1; up.alloc(l) }}\n    tail free(p: Mem[_]) {{ up.free(p) }}\n    tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }}\n}}"
        ));
        self.items
            .push(format!("fn {go}[x: {e}]() -> Unit {{ x.bump() }}"));
        let put = self.fresh("ib_put");
        self.items
            .push(format!("fn {put}(v: {f}) -> Unit {{ *v.r = *v.r +% 1 }}"));
        // (setup, the code writing `n`, teardown) around `let w = &n; … *w`, and whether it
        // allocates through `a`.
        let (open, run, close, alloc) = match self.rng.below(7) {
            0 => (
                format!("with h = {b}(&mut n) {{"),
                "h.bump();".to_string(),
                "};",
                false,
            ),
            1 => (
                format!("with h = {b}(&mut n) {{"),
                format!("{go}[h]();"),
                "};",
                false,
            ),
            2 => (
                format!("with h = {b}(&mut n) {{ with k = {g}[h] {{"),
                "k.go();".to_string(),
                "} };",
                false,
            ),
            3 => (
                format!("with c = {c}[a](&mut n) {{"),
                "let bx = new[c] (5); destroy bx;".to_string(),
                "};",
                true,
            ),
            4 => (
                format!("let s = {s} {{ r: &mut n }};"),
                "destroy s;".to_string(),
                "",
                false,
            ),
            5 => (
                format!("let s = {f} {{ r: &mut n }};"),
                format!("{put}(s);"),
                "",
                false,
            ),
            _ if self.chance(0.5) => {
                // The exit of a `with` whose `finally` writes `n`, `w` assigned in its body.
                let read = if self.chance(0.5) { "*w" } else { "0" };
                let name = self.fresh("inst_field_exit");
                self.items.push(format!(
                    "fn {name}() -> Int {{\n    let n = 0;\n    let z = 0;\n    let w = &z;\n    with h = {bf}(&mut n) {{ h.bump(); w = &n }};\n    {read}\n}}"
                ));
                let call = Val::int(format!("{name}()")).calling(true);
                self.let_val(out, Ty::Int, call, 0.0);
                return;
            }
            _ => {
                // A result borrowing `*p` that crosses such an exit, or is made after it.
                let tail = match self.chance(0.5) {
                    true => format!("with h = {bf}(&mut *p) {{ h.bump(); &*p }}"),
                    false => format!("with h = {bf}(&mut *p) {{ h.bump() }};\n    &*p"),
                };
                let (lend, name) = (self.fresh("inst_field_lend"), self.fresh("inst_field_ret"));
                self.items
                    .push(format!("fn {lend}(p: &mut Int) -> &Int {{\n    {tail}\n}}"));
                self.items.push(format!(
                    "fn {name}() -> Int {{\n    let n = 0;\n    let w = {lend}(&mut n);\n    *w\n}}"
                ));
                let call = Val::int(format!("{name}()")).calling(true);
                self.let_val(out, Ty::Int, call, 0.0);
                return;
            }
        };
        let body = match self.chance(0.5) {
            true => format!("let w = &n; {run} t = *w;"),
            false => format!("let w = &n; t = *w; {run}"),
        };
        let name = self.fresh("inst_field_write");
        let (params, args) = match alloc {
            true => ("[a: Alloc]", format!("[{al}]")),
            false => ("", String::new()),
        };
        self.items.push(format!(
            "fn {name}{params}() -> Int {{\n    let n = 0;\n    let t = 0;\n    {open} {body} {close}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A shared borrow live across a write through the `&mut n` a struct stored in an `Rc`, an
    /// `alloc_ref` cell or a pool node (`Gen`) holds (decision 6581): an assignment through the
    /// stored `&mut`, a call handed it as an operand, or a callee given a shared borrow of the
    /// handle. The borrow is `w = &n`, or `w = &b` of the local holding the handle; the hole
    /// variant reads it after the write (R-Loan; unchecked, frozen-referent where it borrows
    /// `n`), the neighbour before. And a write of the payload's own field under `w = &b`, which
    /// ends no loan. Or an `&mut` view of an array `n` handed to a call beside a borrow of its
    /// element, which the callee reads after writing it through the view (R-Loan; unchecked,
    /// frozen-referent), the neighbour reading the element before making the view.
    /// Decision 7715: the stored `&mut` is a shared borrow past the handle, so every write
    /// through it is W-Type; the payload's own `x` stays the accepted twin (`b.x = 5` above),
    /// and for a pool node, whose payload no borrow reaches, one draw in three writes `x` in
    /// place through `(*[pa] b)` and reads it back there.
    fn handle_mut_write(&mut self, out: &mut Vec<String>) {
        if self.rng.below(4) == 3 {
            let [view, name] = ["hm_view", "handle_mut_view"].map(|n| self.fresh(n));
            self.items.push(format!(
                "fn {view}(w: &Int, h: &mut Slice Int) -> Int {{\n    if 0usize < h.len {{ let e = slice_ref_mut<Int>(h, 0usize); *e = *e +% 1 }} else {{ () }};\n    *w\n}}"
            ));
            let body = match self.chance(0.5) {
                true => {
                    format!("let h = array_view_mut(&mut n);\n    {view}(array_ref(&n, 0usize), h)")
                }
                false => format!(
                    "let r = array_ref(&n, 0usize);\n    let t = *r;\n    let h = array_view_mut(&mut n);\n    {view}(&t, h)"
                ),
            };
            self.items.push(format!(
                "fn {name}() -> Int {{\n    let n = [1, 2];\n    {body}\n}}"
            ));
            let call = Val::int(format!("{name}()")).calling(true);
            self.let_val(out, Ty::Int, call, 0.0);
            return;
        }
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s, cp, set, poke, name] =
            ["Hm", "HmP", "hm_set", "hm_poke", "handle_mut_write"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ x: Int, r: &mut Int }}"));
        self.items.push(format!(
            "handler {cp} for Panic {{ raise panic(m: Str) {{ 0 }} }}"
        ));
        self.items
            .push(format!("fn {set}(r: &mut Int) -> Unit {{ *r = *r +% 1 }}"));
        let lit = format!("{s} {{ x: 0, r: &mut n }}");
        // (setup, the stored struct's place, the callee given `&b` where there is one, teardown)
        let (setup, h, callee, close) = match self.rng.below(3) {
            0 => (
                format!("let b = rc[a]({lit});"),
                "b",
                Some(format!(
                    "fn {poke}(b: &Rc[heap] {s}) -> Unit {{ *b.r = 5 }}"
                )),
                "destroy b;",
            ),
            1 => (
                format!("let ar = arena[a](); let b = alloc_ref(ar, {lit});"),
                "b",
                Some(format!(
                    "fn {poke}<r: region>(b: &Ref[r] {s}) -> Unit {{ *b.r = 5 }}"
                )),
                "",
            ),
            _ => (
                format!("let p = pool[a](); let b = gen_new(p, {lit});"),
                "(*[pa] b)",
                None,
                "destroy p;",
            ),
        };
        let pooled = callee.is_none();
        let write = match self.rng.below(if pooled { 2 } else { 3 }) {
            0 => format!("*{h}.r = *{h}.r +% 1;"),
            1 => format!("{set}({h}.r);"),
            _ => {
                self.items.extend(callee);
                format!("{poke}(&b);")
            }
        };
        let (borrow, read, write) = match self.rng.below(if pooled { 1 } else { 3 }) {
            0 => ("let w = &n;", "*w", write),
            1 => ("let w = &b;", "*(*w).r", write),
            _ => ("let w = &b;", "(*w).x", "b.x = 5;".to_string()),
        };
        let write = match pooled {
            true => format!("with pa = {cp} {{ {write} 0 }};"),
            false => write,
        };
        let body = match (pooled && self.rng.below(3) == 0, self.chance(0.5)) {
            (true, _) => {
                format!("with pa = {cp} {{ {h}.x = 5; 0 }}; t = with pa = {cp} {{ {h}.x }};")
            }
            (false, true) => format!("{borrow} {write} t = {read};"),
            (false, false) => format!("{borrow} t = {read}; {write}"),
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    let t = 0;\n    {setup}\n    {body}\n    {close}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7130's entry kernel: a unit (a function, a closure handed to a callee, a `dyn`
    /// literal, a clause, `finally` over its state's field, drop glue over its field) receives
    /// storage at depth three or more, or through a by-value holder or an `Rc`:
    /// `&mut &mut &mut Int`, `&mut &mut S`, a by-value struct holding `&mut S` or
    /// `&mut &mut Int`, or a by-value struct or a shared borrow of one holding `&Rc[home] S`,
    /// the `Rc`'s payload holding `&mut n`.
    /// The hole variant writes through the deepest `&mut` while a shared borrow above it is live
    /// (one the unit makes, or the shared position it received) and reads through that borrow
    /// after (R-Loan clause 15; unchecked, frozen-referent; R-loan-received-*). The neighbours read
    /// before the write, or only read the chain (A-loan-received-*). In `finally` a borrow the unit
    /// makes of its state is decision 7136's unobservable class: rejected, no monitor.
    /// Decision 7715: the `Rc`'s `&mut` is a shared borrow past the handle, so a write through
    /// it is W-Type; the `Rc` holders' twin, one draw in three, holds an `Int` `v` in the
    /// payload instead and writes it in place.
    fn received_deep_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s2, sh, gl, name, unit, eff, hd] = [
            "Rv",
            "RvH",
            "RvG",
            "received_deep_write",
            "rv_unit",
            "Rve",
            "RveH",
        ]
        .map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s2}: forget {{ r: &mut Int }}"));
        // (received type, setup, argument, teardown, a borrow above the write, the write, the read
        // through that borrow `Y` or through the received value `X`)
        let (ty, setup, arg, close, borrow, write, read) = match self.rng.below(6) {
            0 => (
                "&mut &mut &mut Int".to_string(),
                "let m = &mut n; let mm = &mut m;".to_string(),
                "&mut mm".to_string(),
                "",
                Some("&**X"),
                "***X = 5",
                "**Y",
            ),
            1 => (
                format!("&mut &mut {s2}"),
                format!("let s2 = {s2} {{ r: &mut n }}; let m = &mut s2;"),
                "&mut m".to_string(),
                "",
                Some("&(**X).r"),
                "*(**X).r = 5",
                "**Y",
            ),
            2 => {
                self.items
                    .push(format!("struct {sh}: forget {{ h: &mut {s2} }}"));
                (
                    sh.clone(),
                    format!("let s2 = {s2} {{ r: &mut n }};"),
                    format!("{sh} {{ h: &mut s2 }}"),
                    "",
                    Some("&(*X.h).r"),
                    "*(*X.h).r = 5",
                    "**Y",
                )
            }
            3 => {
                self.items
                    .push(format!("struct {sh}: forget {{ r: &mut &mut Int }}"));
                (
                    sh.clone(),
                    "let m = &mut n;".to_string(),
                    format!("{sh} {{ r: &mut m }}"),
                    "",
                    Some("&*X.r"),
                    "**X.r = 5",
                    "**Y",
                )
            }
            // The holder names the `Rc`'s region `home`, so the `Rc` an `a: Alloc` parameter
            // makes fits it (a field typed `&Rc[heap]` does not).
            k => {
                let twin = self.rng.below(3) == 0;
                let (pay, lit) = match twin {
                    true => {
                        let pv = self.fresh("RvV");
                        self.items.push(format!("struct {pv}: forget {{ v: Int }}"));
                        (pv.clone(), format!("{pv} {{ v: 0 }}"))
                    }
                    false => (s2.clone(), format!("{s2} {{ r: &mut n }}")),
                };
                self.items
                    .push(format!("struct {sh}: forget {{ h: &Rc[home] {pay} }}"));
                let rc = format!("let b = rc[a]({lit});");
                let (write, read) = match (k, twin) {
                    (4, false) => ("*(*X.h).r = 5", "*(*X.h).r"),
                    (4, true) => ("(*X.h).v = 5", "(*X.h).v"),
                    (_, false) => ("*(*(*X).h).r = 5", "*(*(*X).h).r"),
                    (_, true) => ("(*(*X).h).v = 5", "(*(*X).h).v"),
                };
                match k {
                    4 => (
                        format!("{sh}[_]"),
                        rc,
                        format!("{sh} {{ h: &b }}"),
                        "destroy b;",
                        None,
                        write,
                        read,
                    ),
                    _ => (
                        format!("&{sh}[_]"),
                        format!("{rc} let hb = {sh} {{ h: &b }};"),
                        "&hb".to_string(),
                        "destroy b;",
                        None,
                        write,
                        read,
                    ),
                }
            }
        };
        let variant = self.rng.below(3);
        let body = |x: &str| {
            let sub = |s: &str| s.replace('X', x);
            let place = sub(write.split(" =").next().unwrap_or(write));
            let (pre, rd) = match borrow {
                Some(b) => (format!("let y = {}; ", sub(b)), read.replace('Y', "y")),
                None => (String::new(), sub(read)),
            };
            match variant {
                0 => format!("{pre}{}; {rd}", sub(write)),
                1 => format!("{pre}let k = {rd}; {}; k", sub(write)),
                _ => format!("{pre}let k = {rd}; k +% {place}"),
            }
        };
        let call = match self.rng.below(6) {
            0 => {
                self.items
                    .push(format!("fn {unit}(x: {ty}) -> Int {{ {} }}", body("x")));
                format!("{unit}({arg})")
            }
            1 => {
                self.items.push(format!(
                    "fn {unit}(g: fn({ty}) -> Int, x: {ty}) -> Int {{ g(x) }}"
                ));
                format!("{unit}(|x: {ty}| -> Int {{ {} }}, {arg})", body("x"))
            }
            2 => format!(
                "{{ let d = dyn[a] |x: {ty}| -> Int {{ {} }}; let u = d({arg}); destroy[a] d; u }}",
                body("x")
            ),
            3 => {
                self.items
                    .push(format!("effect {eff} {{ tail op poke(x: {ty}) -> Int; }}"));
                self.items.push(format!(
                    "handler {hd} for {eff} {{ tail poke(x: {ty}) {{ {} }} }}",
                    body("x")
                ));
                format!("with c = {hd} {{ c.poke({arg}) }}")
            }
            4 => {
                self.items
                    .push(format!("effect {eff} {{ tail op poke() -> Int; }}"));
                self.items.push(format!(
                    "handler {hd}(mut h: {ty}) for {eff} {{ tail poke() {{ 0 }} finally {{ let z = {{ {} }}; let hh = self.h; }} }}",
                    body("self.h")
                ));
                format!("with c = {hd}({arg}) {{ c.poke() }}")
            }
            _ => {
                self.items.push(format!(
                    "struct {gl}: destruct {{ h: {} }} drop {{ let z = {{ {} }}; }}",
                    ty.replace("[_]", "[home]"),
                    body("self.h")
                ));
                format!("{{ let s = {gl} {{ h: {arg} }}; destroy s; 0 }}")
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    {setup}\n    let v = {call};\n    {close}\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 9090: a function, a closure or a clause receives an `&mut` to an array (the
    /// parameter itself, a by-value struct's field, a field behind an `&mut`), lends element 0
    /// through a view (`std::slice::index_mut`), borrows the place holding the `&mut` shared,
    /// writes through the element and reads through the borrow: R-Loan; unchecked,
    /// frozen-referent (the base accepted every form). The neighbours, one draw in two, take the
    /// borrow after the write, or lend the element from a local array: accepted, quiet
    /// (A-loan-param-mut-elem-*).
    fn received_elem_write(&mut self, out: &mut Vec<String>) {
        let [s, unit, eff, hd, name] =
            ["ReS", "re_unit", "ReE", "ReH", "received_elem_write"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ r: &mut Array[2] Int }}"));
        // (received type, argument, the array the view lends from, the place holding the `&mut`)
        let (ty, arg, arr, holder) = match self.rng.below(3) {
            0 => (
                "&mut Array[2] Int".to_string(),
                "&mut n".to_string(),
                "X",
                "X",
            ),
            1 => (
                s.clone(),
                format!("{s} {{ r: &mut n }}"),
                "&mut *X.r",
                "X.r",
            ),
            _ => (
                format!("&mut {s}"),
                "&mut m".to_string(),
                "&mut *(*X).r",
                "(*X).r",
            ),
        };
        let form = self.rng.below(4);
        let body = |x: &str| {
            let sub = |t: &str| t.replace('X', x);
            let elem = |a: &str| format!("slice_ref_mut<Int>(array_view_mut({a}), 0usize)");
            let (arr, holder) = (sub(arr), sub(holder));
            match form {
                0 | 1 => format!(
                    "let e = {}; let v = &{holder}; *e = 22; array_get(&**v, 0usize)",
                    elem(&arr)
                ),
                2 => format!(
                    "let e = {}; *e = 22; let v = &{holder}; array_get(&**v, 0usize)",
                    elem(&arr)
                ),
                _ => format!(
                    "let a = [1, 2]; let e = {}; let v = &{holder}; *e = 22; array_get(&**v, 0usize) +% array_get(&a, 0usize)",
                    elem("&mut a")
                ),
            }
        };
        let call = match self.rng.below(3) {
            0 => {
                self.items
                    .push(format!("fn {unit}(x: {ty}) -> Int {{ {} }}", body("x")));
                format!("{unit}({arg})")
            }
            1 => {
                self.items.push(format!(
                    "fn {unit}(g: fn({ty}) -> Int, x: {ty}) -> Int {{ g(x) }}"
                ));
                format!("{unit}(|x: {ty}| -> Int {{ {} }}, {arg})", body("x"))
            }
            _ => {
                self.items
                    .push(format!("effect {eff} {{ tail op poke(x: {ty}) -> Int; }}"));
                self.items.push(format!(
                    "handler {hd} for {eff} {{ tail poke(x: {ty}) {{ {} }} }}",
                    body("x")
                ));
                format!("with c = {hd} {{ c.poke({arg}) }}")
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let n = [1, 2];\n    let m = {s} {{ r: &mut n }};\n    {call}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 10050: a range of an array's view (`range(array_view(&a), lo, hi)`, what `&a[lo..hi]`
    /// elaborates to) leaving the array's scope: a helper returns a range of its local array, of
    /// its by-value array parameter or of its local struct's array field, or a block's value is a
    /// range of the block's array (R-Escape: the range's `Element` node ends where the storage it
    /// lends from does); or the struct's array field is written whole while a range of it lives
    /// (R-Loan: the range lies at the path of the loan it refines). Unchecked, the sum through
    /// the range reads storage that ended (`raw`) or was written under it (frozen-referent). The
    /// base accepted every form. The neighbours, one draw in three, take the range of an array
    /// the caller lends, sum it inside the block, or write the struct's other field: accepted,
    /// quiet (A-array-core-view-len).
    fn array_range_escape(&mut self, out: &mut Vec<String>) {
        let [s, sum, view, name] =
            ["ArS", "ar_sum", "ar_view", "array_range_escape"].map(|n| self.fresh(n));
        self.items.push(format!(
            "struct {s}: forget {{ arr: Array[3] Int, k: Int }}"
        ));
        self.items.push(format!(
            "fn {sum}(v: &Slice Int) -> Int {{ let acc = 0; for i in 0usize..v.len {{ acc = acc +% slice_get<Int>(v, i) }}; acc }}"
        ));
        let hi = 1 + self.rng.below(3);
        let lo = self.rng.below(hi + 1);
        let range = |a: &str| format!("slice_sub<Int>(array_view({a}), {lo}usize, {hi}usize)");
        let lit = format!("{s} {{ arr: [1, 2, 3], k: 0 }}");
        let body = if self.rng.below(3) == 0 {
            match self.rng.below(3) {
                0 => {
                    self.items.push(format!(
                        "fn {view}(a: &Array[3] Int) -> &Slice Int {{ {} }}",
                        range("a")
                    ));
                    format!("let o = [1, 2, 3];\n    {sum}({view}(&o))")
                }
                1 => format!(
                    "let v = {{ let a = [1, 2, 3]; {sum}({}) }};\n    v",
                    range("&a")
                ),
                _ => format!(
                    "let h = {lit};\n    let r = {};\n    h.k = 5;\n    {sum}(r) +% h.k",
                    range("&h.arr")
                ),
            }
        } else {
            match self.rng.below(5) {
                0 => {
                    self.items.push(format!(
                        "fn {view}() -> &Slice Int {{ let a = [1, 2, 3]; {} }}",
                        range("&a")
                    ));
                    format!("{sum}({view}())")
                }
                1 => {
                    self.items.push(format!(
                        "fn {view}(a: Array[3] Int) -> &Slice Int {{ {} }}",
                        range("&a")
                    ));
                    format!("{sum}({view}([1, 2, 3]))")
                }
                2 => {
                    self.items.push(format!(
                        "fn {view}() -> &Slice Int {{ let h = {lit}; let s = array_view(&h.arr); slice_sub<Int>(s, {lo}usize, {hi}usize) }}"
                    ));
                    format!("{sum}({view}())")
                }
                3 => format!(
                    "let v = {{ let a = [1, 2, 3]; {} }};\n    {sum}(v)",
                    range("&a")
                ),
                _ => format!(
                    "let h = {lit};\n    let r = {};\n    h.arr = [4, 5, 6];\n    {sum}(r)",
                    range("&h.arr")
                ),
            }
        };
        self.items
            .push(format!("fn {name}() -> Int {{\n    {body}\n}}"));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 10790: a value whose borrow field points into a sibling field of the same value
    /// (`s.b = &s.a`, at depth 1 or 2, directly or through a local, or a `copy` pair's
    /// `s._1 = &s._0`) leaves its place: moved to a `let`, passed by value, returned, stored
    /// into another struct's field, destructured by value or handed to a handler's state
    /// (R-Escape: the value depends on itself, R-Store clause 1). Unchecked, the read through
    /// the field reads moved-out (object-liveness) or ended (borrow-liveness) storage. And
    /// decision 10791's: `s` written whole with a value borrowing its old storage, directly or
    /// through a local (R-Loan: the write ends the loan the stored value holds; unchecked,
    /// frozen-referent). The base accepted every form (R-escape-self-loan-*,
    /// R-loan-assign-borrows-overwritten*). The neighbours, one draw in three, read in place,
    /// re-point the field away before the move, overwrite `s` with a value borrowing `x`, or
    /// copy the pair and read the copy: accepted (A-escape-self-loan-*, A-loan-assign-*).
    fn self_loan_escape(&mut self, out: &mut Vec<String>) {
        let [i, s, w, take, make, eff, h, name] = [
            "SlI",
            "SlS",
            "SlW",
            "sl_take",
            "sl_make",
            "SlG",
            "SlH",
            "self_loan_escape",
        ]
        .map(|n| self.fresh(n));
        // The type's declarations, a literal whose borrow field is `@`, the borrow field's path
        // and the path of the field it is made to borrow.
        let copy = self.rng.below(4) == 0;
        let (lit, slot, lent) = match (copy, self.rng.below(3)) {
            (true, _) => {
                self.items
                    .push(format!("struct {s}: forget copy {{ _0: Int, _1: &Int }}"));
                (format!("{s} {{ _0: 41, _1: @ }}"), "_1", "_0")
            }
            (false, 0) => {
                self.items
                    .push(format!("struct {s}: forget {{ a: Int, b: &Int }}"));
                (format!("{s} {{ a: 41, b: @ }}"), "b", "a")
            }
            (false, 1) => {
                self.items
                    .push(format!("struct {i}: forget {{ a: Int, b: &Int }}"));
                self.items.push(format!("struct {s}: forget {{ i: {i} }}"));
                (format!("{s} {{ i: {i} {{ a: 41, b: @ }} }}"), "i.b", "i.a")
            }
            _ => {
                self.items.push(format!("struct {i}: forget {{ b: &Int }}"));
                self.items
                    .push(format!("struct {s}: forget {{ a: Int, i: {i} }}"));
                (format!("{s} {{ a: 41, i: {i} {{ b: @ }} }}"), "i.b", "a")
            }
        };
        let with = |r: &str| lit.replace('@', r);
        let store = if self.rng.below(2) == 0 {
            format!("s.{slot} = &s.{lent};")
        } else {
            format!("let r = &s.{lent}; s.{slot} = r;")
        };
        let build = format!("let s = {};\n    {store}", with("x"));
        let own = with(&format!("&s.{lent}"));
        let body = if self.rng.below(3) == 0 {
            match (copy, self.rng.below(3)) {
                (true, 0) => format!("{build}\n    let t = s;\n    *t.{slot}"),
                (false, 0) => format!("{build}\n    *s.{slot} +% 1"),
                (_, 1) => format!("{build}\n    s = {};\n    *s.{slot}", with("x")),
                _ => format!("{build}\n    s.{slot} = x;\n    let t = s;\n    *t.{slot}"),
            }
        } else {
            // A `copy` pair stays owned when copied: only the return or a write ends it.
            let route = if copy {
                [1, 6, 7][self.rng.below(3)]
            } else {
                self.rng.below(8)
            };
            match route {
                0 => format!("{build}\n    let t = s;\n    *t.{slot}"),
                1 => {
                    self.items.push(format!(
                        "fn {make}(x: &Int) -> {s} {{\n    {build}\n    s\n}}"
                    ));
                    format!("let s = {make}(x);\n    *s.{slot}")
                }
                2 => {
                    self.items
                        .push(format!("fn {take}(v: {s}) -> Int {{ *v.{slot} }}"));
                    format!("{build}\n    {take}(s)")
                }
                3 => {
                    self.items.push(format!("struct {w}: forget {{ w: {s} }}"));
                    format!("{build}\n    let o = {w} {{ w: s }};\n    *o.w.{slot}")
                }
                4 => format!("{build}\n    {{\n        let p = s;\n        *p.{slot}\n    }}"),
                5 => {
                    self.items
                        .push(format!("effect {eff} {{ tail op get() -> Int; }}"));
                    self.items.push(format!(
                        "handler {h}(v: {s}) for {eff} {{ tail get() {{ *self.v.{slot} }} }}"
                    ));
                    format!("{build}\n    with g = {h}(s) {{ g.get() }}")
                }
                6 => format!("{build}\n    s = {own};\n    *s.{slot}"),
                _ => format!("{build}\n    let t = {own};\n    s = t;\n    *s.{slot}"),
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let x0 = 0;\n    let x = &x0;\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 13430: a local holding an `&mut` and, stored into its other field, a borrow
    /// taken through that `&mut` (`s.p = &(*s.w).x`, of a struct field or an enum payload,
    /// directly or through a local, at depth 1 or 2), handed whole to code that writes through
    /// the one and reads the other: by value, by `&mut`, wrapped in another struct, or returned
    /// to a caller that does (R-Loan at the hand-over, R-Escape at the return: the local
    /// depends on itself, R-Store clause 1). Unchecked, frozen-referent or shape reports the
    /// read. The base accepted every struct-field form. The neighbours, one draw in three:
    /// read in place, the borrow taken through another local's `&mut`, or held in a local and
    /// never stored, then handed: accepted (A-escape-self-reborrow-*).
    fn self_reborrow_escape(&mut self, out: &mut Vec<String>) {
        let [pt, s, i, wr, take, make, name] = [
            "SrP",
            "SrS",
            "SrI",
            "SrW",
            "sr_take",
            "sr_make",
            "self_reborrow",
        ]
        .map(|n| self.fresh(n));
        // The pointee's declaration and value, a borrow into it through `@` (an `&mut`), and
        // the receiver's write through `@`.
        let (decl, value, into, write) = match self.rng.below(2) {
            0 => (
                format!("struct {pt}: forget copy {{ x: Int, y: Int }}"),
                format!("{pt} {{ x: 41, y: 0 }}"),
                "&(*@).x".to_string(),
                "(*@).x = 5".to_string(),
            ),
            _ => (
                format!("enum {pt}: forget copy {{ Full(Int), Empty }}"),
                "Full(41)".to_string(),
                "match &*@ { Full(q) => q, Empty => x }".to_string(),
                "*@ = Empty".to_string(),
            ),
        };
        self.items.push(decl);
        // The holder: the `&mut`'s path below `s`, and a literal whose `&mut` field is `@`.
        let (w, lit) = if self.rng.below(2) == 0 {
            self.items
                .push(format!("struct {s}: forget {{ p: &Int, w: &mut {pt} }}"));
            ("w", format!("{s} {{ p: x, w: @ }}"))
        } else {
            self.items
                .push(format!("struct {i}: forget {{ w: &mut {pt} }}"));
            self.items
                .push(format!("struct {s}: forget {{ p: &Int, i: {i} }}"));
            ("i.w", format!("{s} {{ p: x, i: {i} {{ w: @ }} }}"))
        };
        let at = |t: &str, v: &str| t.replace('@', v);
        let through = |v: &str| at(&into, &format!("{v}.{w}"));
        let store = if self.rng.below(2) == 0 {
            format!("s.p = {};", through("s"))
        } else {
            format!("let q = {};\n    s.p = q;", through("s"))
        };
        let recv = |v: &str| format!("{}; *{v}.p", at(&write, &format!("{v}.{w}")));
        let build = format!("let s = {};\n    {store}", at(&lit, "&mut o"));
        let body = if self.rng.below(3) == 0 {
            self.items
                .push(format!("fn {take}(v: {s}) -> Int {{ {} }}", recv("v")));
            match self.rng.below(3) {
                0 => format!("{build}\n    *s.p +% 1"),
                1 => format!(
                    "let o2 = {value};\n    let r = &mut o2;\n    let s = {};\n    s.p = {};\n    {take}(s)",
                    at(&lit, "&mut o"),
                    at(&into, "r")
                ),
                _ => format!(
                    "let s = {};\n    let q = {};\n    let k = *q;\n    {take}(s) +% k",
                    at(&lit, "&mut o"),
                    through("s")
                ),
            }
        } else {
            match self.rng.below(4) {
                0 => {
                    self.items
                        .push(format!("fn {take}(v: {s}) -> Int {{ {} }}", recv("v")));
                    format!("{build}\n    {take}(s)")
                }
                1 => {
                    self.items.push(format!(
                        "fn {take}(v: &mut {s}) -> Int {{ {} }}",
                        recv("(*v)")
                    ));
                    format!("{build}\n    {take}(&mut s)")
                }
                2 => {
                    self.items.push(format!("struct {wr}: forget {{ s: {s} }}"));
                    self.items
                        .push(format!("fn {take}(v: {wr}) -> Int {{ {} }}", recv("v.s")));
                    format!("{build}\n    {take}({wr} {{ s: s }})")
                }
                _ => {
                    self.items.push(format!(
                        "fn {make}(x: &Int, m: &mut {pt}) -> {s} {{\n    {}\n    s\n}}",
                        build.replace("&mut o", "m")
                    ));
                    format!("let s = {make}(x, &mut o);\n    {}", recv("s"))
                }
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let x0 = 0;\n    let x = &x0;\n    let o = {value};\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 14890: a local holding an `&mut` and a borrow stored into it through that `&mut`
    /// (`s.p = &(*s.w).x`, R-Escape clause 4) handed behind a second `&mut`, `&mut ss` of `ss =
    /// &mut s`, of `s2 = &mut s1` with `s1 = &mut s`, or of a wrapper `W { s: &mut s }`, to code
    /// that writes through the one and reads the other: R-Loan at the call (clause 15), as when
    /// `s` itself is the operand. Unchecked, frozen-referent reports the read; the base accepted
    /// every form. The neighbour, one draw in three: the borrow taken through another local's
    /// `&mut` (`s.p = &(*r).x`), handed the same way: accepted, as is a `Ctx` of two sibling
    /// fields' borrows that no store made depend on itself (A-loan-closure-ctx-*).
    fn self_reborrow_behind_mut(&mut self, out: &mut Vec<String>) {
        let [pt, s, wr, take, name] =
            ["SbP", "SbS", "SbW", "sb_take", "self_behind"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {pt}: forget copy {{ x: Int, y: Int }}"));
        self.items
            .push(format!("struct {s}: forget {{ p: &Int, w: &mut {pt} }}"));
        let recv = |v: &str| format!("(*{v}.w).x = 5; *{v}.p");
        let store = match self.rng.below(3) {
            0 => {
                format!("let o2 = {pt} {{ x: 7, y: 0 }};\n    let r = &mut o2;\n    s.p = &(*r).x;")
            }
            _ => "s.p = &(*s.w).x;".to_string(),
        };
        let call = match self.rng.below(3) {
            0 => {
                self.items.push(format!(
                    "fn {take}(v: &mut &mut {s}) -> Int {{ {} }}",
                    recv("(**v)")
                ));
                format!("let ss = &mut s;\n    {take}(&mut ss)")
            }
            1 => {
                self.items.push(format!(
                    "fn {take}(v: &mut &mut &mut {s}) -> Int {{ {} }}",
                    recv("(***v)")
                ));
                format!("let s1 = &mut s;\n    let s2 = &mut s1;\n    {take}(&mut s2)")
            }
            _ => {
                self.items
                    .push(format!("struct {wr}: forget {{ s: &mut {s} }}"));
                self.items.push(format!(
                    "fn {take}(v: &mut {wr}) -> Int {{ {} }}",
                    recv("(*(*v).s)")
                ));
                format!("let wr = {wr} {{ s: &mut s }};\n    {take}(&mut wr)")
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let z = 0;\n    let o = {pt} {{ x: 41, y: 0 }};\n    let s = {s} {{ p: &z, w: &mut o }};\n    {store}\n    {call}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 15301: the `&mut` a call reads out of a local's slot (`pick(&mut m)` returning
    /// `*b` or `&mut **b`, the slot one no `&mut Int` points into) put in a holder, a shared
    /// reborrow `w = &*t.m` taken through it (bound, or stored beside it in the holder), the
    /// holder then handed whole to a callee writing through its `&mut`, and `w` read: R-Loan at
    /// the read (clause 15); unchecked, frozen-referent. The base's write landed nowhere. The
    /// neighbour, one draw in three: `w` read before the call, accepted
    /// (A-loan-holder-call-result-read-first).
    fn holder_call_result(&mut self, out: &mut Vec<String>) {
        let [s, pick, fset, name] =
            ["HcS", "hc_pick", "hc_fset", "holder_call"].map(|n| self.fresh(n));
        let stored = self.rng.below(2) == 0;
        self.items.push(match stored {
            true => format!("struct {s}: forget {{ a: &Int, m: &mut Int }}"),
            false => format!("struct {s}: forget {{ m: &mut Int }}"),
        });
        let read = match self.rng.below(2) {
            0 => "*b",
            _ => "&mut **b",
        };
        self.items.push(format!(
            "fn {pick}(b: &mut &mut Int) -> &mut Int {{ {read} }}"
        ));
        self.items
            .push(format!("fn {fset}(t: &mut {s}) -> Unit {{ *(*t).m = 5 }}"));
        let holder = match stored {
            true => format!(
                "let k = 1;\n    let t = {s} {{ a: &k, m: u }};\n    let w = &*t.m;\n    t.a = w;"
            ),
            false => format!("let t = {s} {{ m: u }};\n    let w = &*t.m;"),
        };
        let used = if stored { "*t.a" } else { "*w" };
        let tail = match self.rng.below(3) {
            0 => format!("let r = {used};\n    {fset}(&mut t);\n    r"),
            _ => format!("{fset}(&mut t);\n    {used}"),
        };
        self.items.push(format!(
            "fn {name}(m: &mut Int) -> Int {{\n    let u = {pick}(&mut m);\n    {holder}\n    {tail}\n}}"
        ));
        self.items.push(format!(
            "fn {name}_go() -> Int {{\n    let n = 0;\n    {name}(&mut n)\n}}"
        ));
        let call = Val::int(format!("{name}_go()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 15420 (backlog L60 item 1): a shared borrow of a holder's `&mut` field
    /// (`&s.w`) handed to a call returning a borrow of what it points to (`get(&s.w)`, beside a
    /// second source, through a generic or a forwarder), stored into a sibling field
    /// (`s.p = …`), the referent then written (`*s.w`, a writer copied or reborrowed out of
    /// `s`, one read out by `getw(&mut s)`, a callee) and `s.p` read: R-Loan at the write or the
    /// read (clause 14: the shared loan lends what the `&mut` points to); unchecked,
    /// frozen-referent. Rust refuses each (E0506). The neighbours, one draw in three: the `&mut`
    /// in a local (`get(&w0)`) read before the write, or no write: accepted.
    fn shared_holder_freeze(&mut self, out: &mut Vec<String>) {
        let [s, get, getw, set, name] =
            ["ShS", "sh_get", "sh_getw", "sh_set", "shared_holder"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ p: &Int, w: &mut Int }}"));
        self.items
            .push(format!("fn {getw}(s: &mut {s}) -> &mut Int {{ (*s).w }}"));
        self.items
            .push(format!("fn {set}(w: &mut Int) -> Unit {{ *w = 5 }}"));
        let call = |x: &str, this: &mut Self| match this.rng.below(4) {
            0 => {
                this.items
                    .push(format!("fn {get}(x: &&mut Int) -> &Int {{ &**x }}"));
                format!("{get}({x})")
            }
            1 => {
                this.items.push(format!(
                    "fn {get}(x: &&mut Int, d: &Int) -> &Int {{ &**x }}"
                ));
                format!("{get}({x}, &z)")
            }
            2 => {
                this.items
                    .push(format!("fn {get}<U>(x: &&mut U) -> &U {{ &**x }}"));
                format!("{get}<Int>({x})")
            }
            _ => {
                this.items.push(format!(
                    "fn {get}_in(x: &&mut Int) -> &Int {{ &**x }}\nfn {get}(x: &&mut Int) -> &Int {{ {get}_in(x) }}"
                ));
                format!("{get}({x})")
            }
        };
        let body = match self.rng.below(6) {
            0 => {
                let got = call("&w0", self);
                format!(
                    "let w0 = &mut o;\n    let r = {got};\n    let v = *r;\n    *w0 = 5;\n    v"
                )
            }
            1 => {
                let got = call("&s.w", self);
                format!("let s = {s} {{ p: &z, w: &mut o }};\n    s.p = {got};\n    *s.p")
            }
            _ => {
                let got = call("&s.w", self);
                let write = match self.rng.below(5) {
                    0 => "*s.w = 5;".to_string(),
                    1 => "let w = s.w; *w = 5;".to_string(),
                    2 => "let w = &mut *s.w; *w = 5;".to_string(),
                    3 => format!("let w = {getw}(&mut s); *w = 5;"),
                    _ => format!("{set}(s.w);"),
                };
                format!(
                    "let s = {s} {{ p: &z, w: &mut o }};\n    s.p = {got};\n    {write}\n    *s.p"
                )
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let o = 41;\n    let z = 0;\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 15421 (decision 14979's finding): in `finally[c]` a result borrowing `self`'s
    /// state through the own capability (`c.peek()`, a callee handed `c`) is held while a field
    /// is moved out (`let m = self.k`, handed to a callee), then read: R-Loan at the read
    /// (clauses 6, 15: the move ends the loan as a write does); unchecked, object-liveness when
    /// the moved field is the one lent. Rust refuses it (E0505). The neighbour, one draw in
    /// three: the result read before the move, accepted.
    fn finally_move_result(&mut self, out: &mut Vec<String>) {
        let [k, e, h, g, eat, name] =
            ["FmK", "Fm", "FmH", "fm_get", "fm_eat", "finally_move"].map(|n| self.fresh(n));
        self.items.push(format!("struct {k}: forget {{ v: Int }}"));
        self.items
            .push(format!("effect {e} {{ tail op peek() -> &Int; }}"));
        let take = match self.rng.below(2) {
            0 => "let p = c.peek();".to_string(),
            _ => {
                self.items
                    .push(format!("fn {g}[r: {e}]() -> &Int {{ r.peek() }}"));
                format!("let p = {g}[c]();")
            }
        };
        // The lent field, three draws in four; else the other, which the result lends too.
        let field = if self.rng.below(4) == 0 { "j" } else { "k" };
        let mv = match self.rng.below(2) {
            0 => format!("let m = self.{field};"),
            _ => {
                self.items
                    .push(format!("fn {eat}(m: {k}) -> Int {{ m.v }}"));
                format!("let m = {eat}(self.{field});")
            }
        };
        let steps = match self.rng.below(3) {
            0 => format!("{take} let v = *p; {mv}"),
            _ => format!("{take} {mv} let v = *p;"),
        };
        self.items.push(format!(
            "handler {h}(k: {k}, j: {k}) for {e} {{ tail peek() {{ &self.k.v }} finally[c] {{ {steps} () }} }}"
        ));
        self.items.push(format!(
            "fn {name}() -> Int {{ with c = {h}({k} {{ v: 1 }}, {k} {{ v: 2 }}) {{ 0 }} }}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Loan clause 15 (decision 16730): `bump(&mut p.a, &z.b)`, `z` holding a borrow of `p` (in a
    /// local, taken through another, in a struct, or an `&mut`), writes `p.a` beside an operand taken
    /// through `z`, inline or from a local, in either order, and `z.a` is read after it: R-Loan
    /// (unchecked, frozen-referent but for the `&mut`). The base accepted each. The neighbours read
    /// `p.a` or what the call hands back of `z.b`.
    fn operand_through_holder(&mut self, out: &mut Vec<String>) {
        let [t, w, bump, name] = ["Oh", "OhW", "oh_bump", "operand_through"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {t}: forget {{ a: Int, b: Int }}"));
        let (hold, z) = match self.rng.below(4) {
            0 => ("let z = &p;".to_string(), "z"),
            1 => ("let z0 = &p; let z = &*z0;".to_string(), "z"),
            2 => ("let z = &mut p;".to_string(), "z"),
            _ => {
                self.items
                    .push(format!("struct {w}: forget {{ r: &{t}, n: Int }}"));
                (format!("let w = {w} {{ r: &p, n: 0 }};"), "w.r")
            }
        };
        let (bind, y) = match self.chance(0.5) {
            true => (String::new(), format!("&{z}.b")),
            false => (format!("let y = &{z}.b;"), "y".to_string()),
        };
        let (params, args) = match self.chance(0.5) {
            true => ("x: &mut Int, y: &Int", format!("&mut p.a, {y}")),
            false => ("y: &Int, x: &mut Int", format!("{y}, &mut p.a")),
        };
        self.items
            .push(format!("fn {bump}({params}) -> &{{y}} Int {{ *x = 5; y }}"));
        let read = match self.rng.below(3) {
            0 => "p.a".to_string(),
            1 => "*r".to_string(),
            _ => format!("{z}.a"),
        };
        let v = self.simple_int().code;
        self.items.push(format!(
            "fn {name}(n: Int) -> Int {{\n    let p = {t} {{ a: n, b: 2 }};\n    {hold} {bind}\n    let r = {bump}({args});\n    {read}\n}}"
        ));
        let call = Val::int(format!("{name}({v})")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Escape clause 2 (decision 16734): a function or op declared `-> &{p.a} Int`, `&{p.k.u}`
    /// or `&mut {p.a}` lends storage of what its argument borrows, a local's holding another
    /// borrow or what a received `&mut` points to (a parameter, one a struct holds, a clause's
    /// state), which is then written, or ends with its block, before the result is read: R-Loan
    /// or R-Escape (unchecked, frozen-referent or borrow-liveness but for the `&mut`). The base
    /// accepted each. The neighbours read the result first, or declare the field that is a
    /// borrow out of storage the result could not point at.
    fn field_origin_storage(&mut self, out: &mut Vec<String>) {
        let [k, t, w, get, e, h, go, hs, name] = [
            "FoK",
            "FoP",
            "FoW",
            "fo_get",
            "FoE",
            "FoH",
            "FoG",
            "FoS",
            "field_origin",
        ]
        .map(|n| self.fresh(n));
        self.items
            .push(format!("struct {k}: forget copy {{ u: Int, v: Int }}"));
        let v = self.simple_int().code;
        let call = Val::int(format!("{name}({v})")).calling(true);
        if self.rng.below(5) == 0 {
            self.items
                .push(format!("struct {t}: forget {{ r: &Int, s: &Int }}"));
            self.items
                .push(format!("fn {get}(p: &{t}) -> &{{p.r}} Int {{ p.r }}"));
            self.items.push(format!(
                "fn {name}(n: Int) -> Int {{ let r = {{ let p = {t} {{ r: &n, s: &n }}; {get}(&p) }}; *r }}"
            ));
            self.let_val(out, Ty::Int, call, 0.0);
            return;
        }
        self.items
            .push(format!("struct {t}: forget {{ a: Int, k: {k}, r: &Int }}"));
        let (m, path) = [("", "a"), ("", "k.u"), ("mut ", "a")][self.rng.below(3)];
        let sig = format!("(p: &{m}{t}) -> &{m}{{p.{path}}} Int");
        let made = format!("{t} {{ a: n, k: {k} {{ u: n, v: 1 }}, r: &z }}");
        let of_op = self.chance(0.3);
        let get = match of_op {
            true => {
                self.items
                    .push(format!("effect {e} {{ tail op {get}{sig}; }}"));
                self.items.push(format!(
                    "handler {h} for {e} {{ tail {get}(p: &{m}{t}) {{ &{m}p.{path} }} }}"
                ));
                format!("g.{get}")
            }
            false => {
                self.items.push(format!("fn {get}{sig} {{ &{m}p.{path} }}"));
                get
            }
        };
        let read_first = self.rng.below(4) == 0;
        let body = |p: &str| {
            let body = match read_first {
                true => format!("let r = {get}(&{m}{p}); let x = *r; {p}.{path} = 9; x"),
                false => format!("let r = {get}(&{m}{p}); {p}.{path} = 9; *r"),
            };
            match of_op {
                true => format!("with g = {h} {{ {body} }}"),
                false => body,
            }
        };
        let main = match self.rng.below(5) {
            0 => format!("let p = {made}; {}", body("p")),
            1 if !of_op => format!("let r = {{ let p = {made}; {get}(&{m}p) }}; *r"),
            2 => {
                self.items
                    .push(format!("struct {w}: forget {{ p: &mut {t}, n: Int }}"));
                self.items.push(format!(
                    "fn {go}(w: &mut {w}) -> Int {{ {} }}",
                    body("(*w.p)")
                ));
                format!("let p = {made}; let w = {w} {{ p: &mut p, n: 0 }}; {go}(&mut w)")
            }
            3 => {
                self.items
                    .push(format!("effect {go} {{ tail op go() -> Int; }}"));
                self.items.push(format!(
                    "handler {hs}(mut p: &mut {t}) for {go} {{ tail go() {{ {} }} }}",
                    body("(*self.p)")
                ));
                format!("let p = {made}; with s = {hs}(&mut p) {{ s.go() }}")
            }
            _ => {
                self.items.push(format!(
                    "fn {go}(p: &mut {t}) -> Int {{ {} }}",
                    body("(*p)")
                ));
                format!("let p = {made}; {go}(&mut p)")
            }
        };
        self.items
            .push(format!("fn {name}(n: Int) -> Int {{ let z = 0; {main} }}"));
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 16735 to 16737: a struct holding an `&mut` beside a shared borrow of the place
    /// that points to, got as the result of a call that writes nothing (`ro(&mut a)`, in the
    /// literal or by a store), by a getter declared to borrow the `&mut`'s field, or through the
    /// received `&mut` and stored beside it, then written through before the shared one is read:
    /// R-Loan (unchecked, frozen-referent). The base accepted each. The neighbours borrow another
    /// place, or read first.
    fn mut_beside_shared(&mut self, out: &mut Vec<String>) {
        let [t, ro, get, us, name] =
            ["MbS", "mb_ro", "mb_get", "mb_us", "mut_beside"].map(|n| self.fresh(n));
        let extra = self.chance(0.5);
        let (field, init) = match extra {
            true => (", n: Int", ", n: 3"),
            false => ("", ""),
        };
        self.items.push(format!(
            "struct {t}: forget {{ w: &mut Int, p: &Int{field} }}"
        ));
        let read_first = self.rng.below(4) == 0;
        let end = |w: &str, p: &str| match read_first {
            true => format!("let x = {p}; {w} = 5; x"),
            false => format!("{w} = 5; {p}"),
        };
        let v = self.simple_int().code;
        match self.rng.below(4) {
            k @ (0 | 1) => {
                let b = if self.rng.below(4) == 0 { "b" } else { "a" };
                self.items
                    .push(format!("fn {ro}(x: &mut Int) -> &Int {{ &*x }}"));
                self.items.push(format!(
                    "fn {us}(s: {t}) -> Int {{ {} }}",
                    end("*s.w", "*s.p")
                ));
                let made = match k {
                    0 => format!("{us}({t} {{ w: &mut a, p: {ro}(&mut {b}){init} }})"),
                    _ => format!(
                        "let s = {t} {{ w: &mut a, p: &z{init} }}; s.p = {ro}(&mut {b}); {us}(s)"
                    ),
                };
                self.items.push(format!(
                    "fn {name}(n: Int) -> Int {{ let a = n; let b = 1; let z = 0; {made} }}"
                ));
            }
            2 => {
                self.items
                    .push(format!("fn {get}(s: &{t}) -> &{{s.w}} Int {{ &*s.w }}"));
                self.items.push(format!(
                    "fn {us}(s: {t}) -> Int {{ let r = {get}(&s); {} }}",
                    end("*s.w", "*r")
                ));
                self.items.push(format!(
                    "fn {name}(n: Int) -> Int {{ let a = n; let z = 0; {us}({t} {{ w: &mut a, p: &z{init} }}) }}"
                ));
            }
            _ => {
                self.items.push(format!(
                    "fn {us}(s: {t}) -> Int {{ s.p = &*s.w; {} }}",
                    end("*s.w", "*s.p")
                ));
                self.items.push(format!(
                    "fn {name}(n: Int) -> Int {{ let a = n; let z = 0; {us}({t} {{ w: &mut a, p: &z{init} }}) }}"
                ));
            }
        }
        let call = Val::int(format!("{name}({v})")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Init clause 2 (decision 16731): `&out` parameter `p` named by a borrow (`&mut p`, `&p`,
    /// kept in a local or handed to a callee that reads through it) or pointed elsewhere (`p = q`)
    /// before `*p` is set, each accepted by the base (unchecked, an uninitialised read in the
    /// callee or the caller). The neighbours, one draw in three, set `*p` first.
    fn out_param_named(&mut self, out: &mut Vec<String>) {
        let [t, peek, init, name] =
            ["Ou", "ou_peek", "ou_init", "out_param"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {t}: forget copy {{ a: Int }}"));
        self.items
            .push(format!("fn {peek}(p: &mut &mut {t}) -> Int {{ (**p).a }}"));
        let named = match self.rng.below(5) {
            0 => "let z = &mut p; let r = (**z).a;".to_string(),
            1 => "let z = &p; let r = (**z).a;".to_string(),
            2 => format!("let r = {peek}(&mut p);"),
            3 => "let z = &mut p; *z = q; let r = 1;".to_string(),
            _ => "p = q; let r = 1;".to_string(),
        };
        let body = match self.rng.below(3) {
            0 => format!("p.a = 4; {named}"),
            _ => format!("{named} p.a = 4;"),
        };
        self.items.push(format!(
            "fn {init}(p: &out {t}, q: &mut {t}) -> Int {{ {body} r }}"
        ));
        let v = self.simple_int().code;
        self.items.push(format!(
            "fn {name}(n: Int) -> Int {{\n    let s: {t} = uninit;\n    let o = {t} {{ a: n }};\n    let r = {init}(&mut s, &mut o);\n    r +% s.a\n}}"
        ));
        let call = Val::int(format!("{name}({v})")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Clause clause 7 (decision 16732): a clause whose value is made of the answer `r` it is
    /// given as if that were a borrow (`&mut *r`, `&*r`), so that its type mentions a reported
    /// error, which the base took for the answer's and matched with every body (unchecked, `*`
    /// meets an `Int`), or is an array of `r`, no type `r` could have. The neighbours hand `r`
    /// back or use it as an `Int`.
    fn answer_unfixed(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [e, h, n] = ["Au", "AuH", "h"].map(|n| self.fresh(n));
        let value = [
            "&mut *r",
            "&*r",
            "{ let q = &mut *r; q }",
            "[r]",
            "r",
            "r +% 1",
        ][self.rng.below(6)];
        let kind = ["once", "linear"][self.rng.below(2)];
        self.items
            .push(format!("effect {e} {{ {kind} op a() -> Unit; }}"));
        self.items.push(format!(
            "handler {h}[al: Alloc] for {e} {{ {kind} a() cont k {{ let r = resume k(()); {value} }} }}"
        ));
        let v = self.simple_int().code;
        let code = format!("with {n} = {h}[{al}] {{ {n}.a(); {v} }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Decision 13710: an `&mut` of a place holding an `&mut` (`&mut w` of `w: &mut P`, `&mut t`
    /// of a struct whose field is one, the copy of `ww: &mut &mut P`, which reborrows `&mut *ww`)
    /// taken beside a borrow through that `&mut` (`&(*w).x`, `&mut (*w).x`, a payload binder of
    /// `match &*w`), both put in one struct literal (in either order) handed whole, let-bound,
    /// wrapped or passed through `id<T>` to code that writes through the one and reads the
    /// other: the struct a closure handed for a generic `F: Fn` lowers to. R-Loan where the
    /// literal uses the ended borrow (clause 14); unchecked, frozen-referent or shape reports the
    /// read. The base accepted every form. The neighbours, one draw in three: the borrow taken
    /// after the call, the holder borrowed shared, or the `&mut` and the borrow of distinct fields
    /// in two locals: accepted (A-loan-mut-of-holder-*, A-loan-shared-of-holder). Decision
    /// 13714's reversed pair, one hole draw in three of a struct pointee: `p = &mut (*w).x`
    /// handed beside `&w`, written through and the holder read (R-loan-mut-pair-shared-holder).
    fn mut_of_holder(&mut self, out: &mut Vec<String>) {
        let [pt, t, k, wr, take, id, name] = [
            "MhP",
            "MhT",
            "MhK",
            "MhW",
            "mh_take",
            "mh_id",
            "mut_of_holder",
        ]
        .map(|n| self.fresh(n));
        let field = self.rng.below(2) == 0;
        // The pointee, a borrow into it through `@` (an `&mut`) with its type, and the write.
        let (decl, value, into, write) = match (field, self.rng.below(2)) {
            (true, _) | (false, 0) => (
                format!("struct {pt}: forget copy {{ x: Int, y: Int }}"),
                format!("{pt} {{ x: 41, y: 1 }}"),
                ("&(*@).x", "&Int"),
                "(*@).x = 5",
            ),
            _ => (
                format!("enum {pt}: forget copy {{ Full(Int), Empty }}"),
                "Full(41)".to_string(),
                ("match &*@ { Full(q) => q, Empty => x }", "&Int"),
                "*@ = Empty",
            ),
        };
        let into = match (field, self.rng.below(3)) {
            (true, 0) => ("&mut (*@).x", "&mut Int"),
            _ => into,
        };
        self.items.push(decl);
        let at = |s: &str, v: &str| s.replace('@', v);
        // The holder: its setup, the place a borrow goes through, the field's value and type, and
        // the `&mut` the receiver writes through, from the field `k.h`.
        let (setup, via, h, hty, wv) = match self.rng.below(4) {
            0 => (
                "let w = &mut o;".to_string(),
                "w",
                "&mut w",
                format!("&mut &mut {pt}"),
                "*k.h",
            ),
            1 => {
                self.items
                    .push(format!("struct {t}: forget {{ w: &mut {pt} }}"));
                (
                    format!("let t = {t} {{ w: &mut o }};"),
                    "t.w",
                    "&mut t",
                    format!("&mut {t}"),
                    "(*k.h).w",
                )
            }
            2 => (
                "let w0 = &mut o;\n    let w = &mut *w0;".to_string(),
                "w",
                "&mut w",
                format!("&mut &mut {pt}"),
                "*k.h",
            ),
            _ => (
                "let w = &mut o;\n    let ww = &mut w;".to_string(),
                "*ww",
                "ww",
                format!("&mut &mut {pt}"),
                "*k.h",
            ),
        };
        let neighbour = self.rng.below(3) == 0;
        let body = if neighbour {
            match self.rng.below(3) {
                // The borrow taken after the call the `&mut` was handed to.
                0 => {
                    self.items
                        .push(format!("struct {k}: forget {{ h: {hty}, p: &Int }}"));
                    self.items.push(format!(
                        "fn {take}(k: {k}) -> Int {{ {}; *k.p }}",
                        at(write, wv)
                    ));
                    format!(
                        "{setup}\n    let a = {take}({k} {{ h: {h}, p: x }});\n    let p = {};\n    a +% *p",
                        at(into.0, via).replace("&mut ", "&")
                    )
                }
                // The holder borrowed shared, read only.
                1 if h != "ww" => {
                    let shty = hty.replacen("&mut ", "&", 1);
                    self.items
                        .push(format!("struct {k}: forget {{ h: {shty}, p: &Int }}"));
                    self.items
                        .push(format!("fn {take}(k: {k}) -> Int {{ *k.p }}"));
                    format!(
                        "{setup}\n    let p = {};\n    {take}({k} {{ h: {}, p: p }})",
                        at(into.0, via).replace("&mut ", "&"),
                        h.replacen("&mut ", "&", 1)
                    )
                }
                // The `&mut` and the borrow of distinct fields, in two locals.
                _ => {
                    self.items
                        .push(format!("struct {pt}2: forget copy {{ x: Int, y: Int }}"));
                    self.items.push(format!(
                        "struct {k}: forget {{ h: &mut &mut Int, p: &Int }}"
                    ));
                    self.items
                        .push(format!("fn {take}(k: {k}) -> Int {{ **k.h = 5; *k.p }}"));
                    format!(
                        "let d = {pt}2 {{ x: 41, y: 1 }};\n    let wx = &mut d.x;\n    let py = &d.y;\n    {take}({k} {{ h: &mut wx, p: py }}) +% d.x"
                    )
                }
            }
        } else if field && h != "ww" && self.rng.below(3) == 0 {
            // The pair reversed (decision 13714): `p = &mut (*w).x` handed, by `&mut p` or
            // moved, beside the holder shared, written through and the holder read; the
            // shared borrow ends `p`'s loan.
            let (shared, shty) = (h.replacen("&mut ", "&", 1), hty.replacen("&mut ", "&", 1));
            let (pv, pty, pw) = match self.rng.below(2) {
                0 => ("&mut p", "&mut &mut Int", "**k.p = 3"),
                _ => ("p", "&mut Int", "*k.p = 3"),
            };
            self.items
                .push(format!("struct {k}: forget {{ p: {pty}, h: {shty} }}"));
            self.items
                .push(format!("fn {take}(k: {k}) -> Int {{ {pw}; (*{wv}).x }}"));
            let lit = match self.rng.below(2) {
                0 => format!("{k} {{ p: {pv}, h: {shared} }}"),
                _ => format!("{k} {{ h: {shared}, p: {pv} }}"),
            };
            let p = at("&mut (*@).x", via);
            format!("{setup}\n    let p = {p};\n    {take}({lit})")
        } else {
            self.items
                .push(format!("struct {k}: forget {{ h: {hty}, p: {} }}", into.1));
            self.items.push(format!(
                "fn {take}(k: {k}) -> Int {{ {}; *k.p }}",
                at(write, wv)
            ));
            let lit = match self.rng.below(2) {
                0 => format!("{k} {{ h: {h}, p: p }}"),
                _ => format!("{k} {{ p: p, h: {h} }}"),
            };
            let hand = match self.rng.below(4) {
                0 => format!("{take}({lit})"),
                1 => format!("let k = {lit};\n    {take}(k)"),
                2 => {
                    self.items.push(format!("struct {wr}: forget {{ k: {k} }}"));
                    self.items.push(format!(
                        "fn {take}2(v: {wr}) -> Int {{ match v {{ {wr}(k) => {take}(k) }} }}"
                    ));
                    format!("{take}2({wr} {{ k: {lit} }})")
                }
                _ => {
                    self.items.push(format!("fn {id}<T>(v: T) -> T {{ v }}"));
                    format!("{take}({id}<{k}>({lit}))")
                }
            };
            format!("{setup}\n    let p = {};\n    {hand}", at(into.0, via))
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let x0 = 0;\n    let x = &x0;\n    let o = {value};\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 13705: `&mut o` handed for a parameter a generic callee sees only at its type
    /// parameter, beside `p = &o.x`, the callee handing the `&mut` back: `id<T>` returning it,
    /// `wrap<T>` returning it in a generic struct, `fwd<U>` forwarding to `id<U>`, `put<T>`
    /// storing it through an `&mut Slot<T>`, or a monomorphic wrapper of `id` (whose footprint
    /// it publishes). The result, or the slot, put in one struct literal beside `p` (in either
    /// order) and handed to code that writes through the one and reads the other. R-Loan where
    /// the literal uses the ended borrow; unchecked, frozen-referent reports the read. The base
    /// accepted every form. The neighbours, one draw in three: the borrow taken after the
    /// call, a callee returning only another parameter (`snd<A, B> -> B`), or the `&mut` of a
    /// field apart from the borrowed one: accepted (A-loan-mut-generic-*).
    fn generic_hand_back(&mut self, out: &mut Vec<String>) {
        let [pt, k, gs, slot, take, id, wrap, fwd, put, wr, snd, name] = [
            "GbP",
            "GbK",
            "GbG",
            "GbSlot",
            "gb_take",
            "gb_id",
            "gb_wrap",
            "gb_fwd",
            "gb_put",
            "gb_g",
            "gb_snd",
            "generic_hand_back",
        ]
        .map(|n| self.fresh(n));
        self.items
            .push(format!("struct {pt}: forget copy {{ x: Int, y: Int }}"));
        self.items.push(format!("fn {id}<T>(x: T) -> T {{ x }}"));
        let m = format!("&mut {pt}");
        // What hands the `&mut` back: statements before the literal, the value put in it, its
        // type, and the write through the literal's field `k.w`.
        let (pre, value, wty, write) = match self.rng.below(5) {
            0 => (
                String::new(),
                format!("{id}<{m}>(&mut o)"),
                m.clone(),
                "(*k.w).x = 5",
            ),
            1 => {
                self.items
                    .push(format!("struct {gs}<T>: forget {{ v: T }}"));
                self.items.push(format!(
                    "fn {wrap}<T>(x: T) -> {gs}<T> {{ {gs}<T> {{ v: x }} }}"
                ));
                (
                    String::new(),
                    format!("{wrap}<{m}>(&mut o)"),
                    format!("{gs}<{m}>"),
                    "(*k.w.v).x = 5",
                )
            }
            2 => {
                self.items
                    .push(format!("fn {fwd}<U>(x: U) -> U {{ {id}<U>(x) }}"));
                (
                    String::new(),
                    format!("{fwd}<{m}>(&mut o)"),
                    m.clone(),
                    "(*k.w).x = 5",
                )
            }
            3 => {
                self.items
                    .push(format!("struct {slot}<T: forget>: forget {{ v: T }}"));
                self.items.push(format!(
                    "fn {put}<T: forget>(s: &mut {slot}<T>, x: T) -> Unit {{ let old = replace(&mut (*s).v, x); forget old }}"
                ));
                (
                    format!(
                        "let d = {pt} {{ x: 0, y: 0 }};\n    let s = {slot}<{m}> {{ v: &mut d }};\n    {put}<{m}>(&mut s, &mut o);\n    "
                    ),
                    "s".to_string(),
                    format!("{slot}<{m}>"),
                    "(*k.w.v).x = 5",
                )
            }
            _ => {
                self.items
                    .push(format!("fn {wr}(x: {m}) -> {m} {{ {id}<{m}>(x) }}"));
                (
                    String::new(),
                    format!("{wr}(&mut o)"),
                    m.clone(),
                    "(*k.w).x = 5",
                )
            }
        };
        self.items
            .push(format!("struct {k}: forget {{ w: {wty}, p: &Int }}"));
        self.items
            .push(format!("fn {take}(k: {k}) -> Int {{ {write}; *k.p }}"));
        let body = match (self.rng.below(3) == 0, self.rng.below(3)) {
            // The borrow taken after the call.
            (true, 0) => format!(
                "{pre}let a = {take}({k} {{ w: {value}, p: x }});\n    let p = &o.x;\n    a +% *p"
            ),
            // A callee returning only its other parameter writes nothing through the first.
            (true, 1) => {
                self.items.push(format!(
                    "fn {snd}<A: forget, B>(a: A, b: B) -> B {{ forget a; b }}"
                ));
                format!("let p = &o.x;\n    let n = {snd}<{m}, Int>(&mut o, 3);\n    *p +% n")
            }
            // The `&mut` handed back lends a field apart from the borrowed one.
            (true, _) => format!(
                "let p = &o.x;\n    let w = {id}<&mut Int>(&mut o.y);\n    *w = 5;\n    *p +% o.y"
            ),
            (false, order) => {
                let lit = match order {
                    0 => format!("{k} {{ w: {value}, p: p }}"),
                    _ => format!("{k} {{ p: p, w: {value} }}"),
                };
                format!("let p = &o.x;\n    {pre}{take}({lit})")
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let x0 = 0;\n    let x = &x0;\n    let o = {pt} {{ x: 41, y: 1 }};\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 12630 and 12631: drop glue reading a peer through a borrow its value holds,
    /// after the peer's destructor ran. A tracked value handed a borrow of a value of its own
    /// region, through its handle after the peer is allocated (directly or by a closure) or at
    /// its `alloc_ref` after the peer (R-RegionRef clause 3, which counted only `get⟨r⟩`); or a
    /// value whose field borrows a sibling field (`s.x.p = &s.a`), destroyed (R-Escape clause 4,
    /// which covered its move and its scope end). The borrow is `&L`, `&u8` into it, or inside
    /// a `copy` struct; the glue reads it, hands it to a function or never reads it. Unchecked,
    /// a read reports object-liveness. The base accepted every form. The neighbours, one draw
    /// in three: the tracked value handed a borrow of a value outside the region that outlives
    /// it, and a self-loaned value whose destruction runs no glue that can see a borrow:
    /// accepted. `u8` keeps every draw outside Kernel W (decision 12632).
    fn glue_peer_borrow(&mut self, out: &mut Vec<String>) {
        let al = match self.chance(0.6) {
            true => match self.arena_alloc() {
                Some(al) => Some(al),
                None => return,
            },
            false => None,
        };
        let [l, n, c, s, look, name] =
            ["GpL", "GpN", "GpC", "GpS", "gp_look", "glue_peer"].map(|x| self.fresh(x));
        // The borrow field's type, a borrow of the place `@`, and the glue's body.
        let read = |test: &str| format!("if {test} == 1u8 {{ event(\"one\") }} else {{ () }}");
        let (leaf, plain) = (format!("&{l}"), "&@".to_string());
        let (ty, bor, glue) = match self.rng.below(5) {
            0 => (leaf, plain, read("self.p.d")),
            1 => ("&u8".to_string(), "&@.d".to_string(), read("*self.p")),
            2 => {
                self.items
                    .push(format!("struct {c}: forget copy {{ r: &{l} }}"));
                (c.clone(), format!("{c} {{ r: &@ }}"), read("self.p.r.d"))
            }
            3 => {
                self.items
                    .push(format!("fn {look}(v: &{l}) -> u8 {{ v.d }}"));
                (leaf, plain, read(&format!("{look}(self.p)")))
            }
            _ => (leaf, plain, "event(\"node\")".to_string()),
        };
        self.items.push(format!(
            "struct {l}: destruct {{ d: u8 }} drop {{ event(\"leaf\") }}"
        ));
        let node = format!("struct {n}: destruct {{ p: {ty} }} drop {{ {glue} }}");
        self.items.push(node);
        let of = |place: &str| bor.replace('@', place);
        let (z, y, peer) = (of("z"), of("y"), of("(*b)"));
        let neighbour = self.rng.below(3) == 0;
        let (caps, args, body) = if let Some(al) = al {
            let body = if neighbour {
                format!(
                    "let y = {l} {{ d: 1u8 }};\n    let t = tracked_arena[al]();\n    let m = alloc_ref(t, {n} {{ p: {z} }});\n    m.p = {y};\n    destroy t;\n    destroy y;"
                )
            } else {
                let make = format!("let m = alloc_ref(t, {n} {{ p: {z} }});");
                let peer_first = format!("let b = alloc_ref(t, {l} {{ d: 1u8 }});");
                let store = match self.rng.below(3) {
                    0 => format!("{make}\n    {peer_first}\n    m.p = {peer};"),
                    1 => format!(
                        "{make}\n    {peer_first}\n    let f = || -> Unit {{ m.p = {peer}; }};\n    f();"
                    ),
                    _ => format!("{peer_first}\n    let m = alloc_ref(t, {n} {{ p: {peer} }});"),
                };
                format!("let t = tracked_arena[al]();\n    {store}\n    destroy t;")
            };
            ("[al: Alloc]", format!("[{al}]"), body)
        } else if neighbour {
            self.items
                .push(format!("struct {s}: destruct {{ a: {l}, r: &u8 }}"));
            let body = format!(
                "let s = {s} {{ a: {l} {{ d: 1u8 }}, r: &z.d }};\n    s.r = &s.a.d;\n    destroy s;"
            );
            ("", String::new(), body)
        } else {
            self.items
                .push(format!("struct {s}: destruct {{ a: {l}, x: {n} }}"));
            let own = of("s.a");
            let body = format!(
                "let s = {s} {{ a: {l} {{ d: 1u8 }}, x: {n} {{ p: {z} }} }};\n    s.x.p = {own};\n    destroy s;"
            );
            ("", String::new(), body)
        };
        self.items.push(format!(
            "fn {name}{caps}() -> Int {{\n    let z = {l} {{ d: 7u8 }};\n    {body}\n    destroy z;\n    0\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 12810 and 12811: an abort's value carried across code on its path that moves
    /// the task: a `fallible` clause's `abort` value (its op performed here or by a helper, or the
    /// clause guarding its own `abort`) or a `raise` op's argument, across an `on_abort` block
    /// that installs its own executor or calls a helper that does, a canonical guard whose
    /// consumer does, or the `finally` of a `with` the abort crosses. An `on_abort` block may
    /// instead guard a callee's call of its callback parameter, whose closure takes the abort.
    /// The value is an `Rc` the program reads or destroys once the `with` has it: the base
    /// accepted every form, whose unchecked run fires the migration monitor. The neighbours, one
    /// draw in three: an `Int` for the value, or `LocalExecutor`, which does not move the task:
    /// accepted.
    fn abort_value_migrates(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [e, f, c, h, hx, tx, roll, hop, go, run, name] = [
            "AvE", "AvF", "AvC", "AvH", "AvHx", "AvTx", "av_roll", "av_hop", "av_go", "av_run",
            "av_hole",
        ]
        .map(|p| self.fresh(p));
        let neighbour = self.rng.below(3) == 0;
        let int = neighbour && self.chance(0.5);
        let exec = if neighbour && !int {
            "LocalExecutor"
        } else {
            "WorkStealing"
        };
        let wait = format!("with io = {exec} {{ io.readable() }}");
        let (ty, val, zero) = match int {
            true => ("Int", "7", "0"),
            false => ("Rc[_] Int", "rc[al](7)", "rc[al](0)"),
        };
        let read = match (int, self.chance(0.5)) {
            (true, _) => "r",
            (false, true) => "let v = *r;\n    destroy[al] r;\n    v",
            (false, false) => "destroy[al] r;\n    0",
        };
        let raise = self.chance(0.4);
        // 0: a guard installing the executor; 1: a guard calling a helper that does; 2: a
        // canonical guard; 3: a crossed `finally`; 4: the clause's own guard on its `abort`.
        let place = match (self.rng.below(5), raise) {
            (4, true) => 0,
            (p, _) => p,
        };
        let guard = match place {
            1 => {
                self.items.push(format!("fn {hop}() -> Unit {{ {wait} }}"));
                format!(" on_abort {{ {hop}() }}")
            }
            2 => {
                self.items.push(format!(
                    "#[on_abort = {roll}]\nstruct {tx}: linear {{}}\nfn {roll}(tx: {tx}) -> Unit {{ {wait}; discard tx }}"
                ));
                " on_abort tx".to_string()
            }
            3 => {
                self.items
                    .push(format!("effect {hx} {{ tail op nop() -> Unit; }}"));
                self.items.push(format!(
                    "handler {h} for {hx} {{ tail nop() {{ () }} finally {{ {wait} }} }}"
                ));
                String::new()
            }
            _ => format!(" on_abort {{ {wait}; }}"),
        };
        let own = if place == 4 { &guard[..] } else { "" };
        // The guard on a callee's call of its callback parameter, the closure taking the abort.
        let callback = matches!(place, 0 | 1) && self.chance(0.3);
        if callback {
            self.items.push(format!(
                "fn {run}(f: fn() -> Unit) -> Unit {{ f(){guard} }}"
            ));
        }
        let (with, abort) = if raise {
            self.items.push(format!(
                "handler {c} for Throw<{ty}> {{ raise throw(x: {ty}) {{ x }} }}"
            ));
            (c.clone(), format!("t.throw({val})"))
        } else {
            let fa = if int { "" } else { "[al: Alloc]" };
            self.items
                .push(format!("effect {e} {{ fallible op fail() -> Unit; }}"));
            self.items.push(format!(
                "handler {f}{fa} for {e} {{ fallible fail() {{ abort({val}){own} }} }}"
            ));
            let abort = if self.chance(0.3) {
                self.items
                    .push(format!("fn {go}[e: {e}]() -> Unit {{ e.fail() }}"));
                format!("{go}[t]()")
            } else {
                "t.fail()".to_string()
            };
            (format!("{f}{}", if int { "" } else { "[al]" }), abort)
        };
        let site = if place == 4 { "" } else { &guard[..] };
        let body = match place {
            2 => format!("let tx = {tx} {{}}; let n = {abort}{site}; discard tx; {zero}"),
            3 => format!("with hh = {h} {{ hh.nop(); {abort} }}; {zero}"),
            _ if callback => format!("{run}(|| -> Unit {{ {abort} }}); {zero}"),
            _ if raise => format!("{abort}{site}"),
            _ => format!("{abort}{site}; {zero}"),
        };
        let (caps, args) = match int {
            true => (String::new(), String::new()),
            false => ("[al: Alloc]".to_string(), format!("[{al}]")),
        };
        self.items.push(format!(
            "fn {name}{caps}() -> Int {{\n    let r = with t = {with} {{ {body} }};\n    {read}\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 12706: `mk[g: Alloc]() -> Box[_] dyn fn[x: Alloc]() -> Box[_] P`, called inside
    /// `with a2 { … }` with `a2.alloc`, types its result `x: Alloc[a2]`; calling that value with
    /// another arena's `alloc` or the root's allocates a box typed in `a2` elsewhere, which the
    /// base accepted: a call of a `dyn` value compared a capability with a region its type
    /// declares only for `heap` (R-Home clause 5). With another arena's, released before the box
    /// is read, region-liveness fires unchecked; region-identity fires at the closure's entry in
    /// both. The neighbours, one draw in three: `a2.alloc` itself, or an interposer serving
    /// `a2`'s region: accepted.
    fn dyn_call_cap_region(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let (p, mk, fwd) = (self.fresh("Pdc"), self.fresh("mkdc"), self.fresh("Fwddc"));
        let (a2, a3, d, b, s) = (
            self.fresh("adc"),
            self.fresh("odc"),
            self.fresh("ddc"),
            self.fresh("bdc"),
            self.fresh("sdc"),
        );
        self.items.push(format!("struct {p}: forget {{ x: Int }}"));
        // Fresh binders: a function may not name a value and a capability alike (W-Name).
        let (g, x) = (self.fresh("gdc"), self.fresh("xdc"));
        self.items.push(format!(
            "fn {mk}[{g}: Alloc]() -> Box[_] dyn fn[{x}: Alloc]() -> Box[_] {p} {{ dyn[{g}] fn[{x}: Alloc] || -> Box[_] {p} {{ new[{x}] {p} {{ x: 5 }} }} }}"
        ));
        let call = match self.rng.weighted(&[3, 1, 1, 1]) {
            0 => format!("with {a3} {{ {d}[{a3}.alloc]() }}"),
            1 => format!("{d}[{al}]()"),
            2 => format!("with {a2} {{ {d}[{a2}.alloc]() }}"),
            _ => {
                self.items.push(format!(
                    "handler {fwd}[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(m: Mem[_]) {{ up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
                ));
                format!("with {a2} {{ with {s} = {fwd}[{a2}.alloc] {{ {d}[{s}]() }} }}")
            }
        };
        let code = format!(
            "{{ let {a2} = arena[{al}](); let {a3} = arena[{al}](); let {d} = with {a2} {{ {mk}[{a2}.alloc]() }}; let {b} = {call}; destroy {a3}; let n = {b}.x; forget {b}; forget {d}; destroy {a2}; n }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Decision 13050: `co_kid<T: owned, K: canon(CoE<T>)>` lends out of an element of the
    /// `Buf<T>` it is handed through `K`'s op, whose result borrows its `&A` argument at `A = T`
    /// (declared `-> &{a} Int`, or undeclared `-> &Int`), then the caller pushes three, pops or
    /// clears before reading the result. `T` was closed (R-ShapeStable clause 12), so the call
    /// did not tie the result to the elements' shape: accepted at the base, `raw` unchecked.
    /// Now R-Escape (R-shape-canon-other-param, -undeclared). The neighbours read before the
    /// write, or the op lends its receiver alone (A-shape-canon-other-param-receiver): accepted.
    fn canon_other_param(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        let [tn, kz, e, h, kid, v, kv, r, m, p] = [
            "CoT", "CoK", "CoE", "CoH", "co_kid", "co_v", "co_kz", "co_r", "co_m", "co_p",
        ]
        .map(|s| self.fresh(s));
        let (ret, body, kret) = self.rng.pick(&[
            ("&{a} Int", "&a.k", "&{xs[i]} Int"),
            ("&Int", "&a.k", "&{kk, xs[i]} Int"),
            ("&{__self} Int", "&__self.z", "&{kk, xs[i]} Int"),
        ]);
        self.items.push(format!("struct {tn}: forget {{ k: Int }}"));
        self.items.push(format!("struct {kz}: forget {{ z: Int }}"));
        self.items.push(format!(
            "effect {e}<Self_, A> {{ tail op k_ref(__self: &Self_, a: &A) -> {ret}; }}"
        ));
        self.items.push(format!(
            "handler {h} for {e}<{kz}, {tn}> shared {{ tail k_ref(__self: &{kz}, a: &{tn}) {{ {body} }} }}"
        ));
        self.items.push(format!("canon {e}<{kz}, {tn}> = {h};"));
        self.items.push(format!(
            "fn {kid}<T: owned, K: canon({e}<T>)>(kk: &K, xs: &Buf<T>, i: usize) -> {kret} requires i < xs.len {{ with k = canon {e}<K, T> {{ k.k_ref(kk, buf_ref<T>(xs, i)) }} }}"
        ));
        let end = match self.rng.below(3) {
            0 => format!(
                "buf_push<{tn}>[{al}](&mut {v}, {tn} {{ k: 3 }}); buf_push<{tn}>[{al}](&mut {v}, {tn} {{ k: 4 }}); buf_push<{tn}>[{al}](&mut {v}, {tn} {{ k: 5 }});"
            ),
            1 => format!("let {p} = buf_pop<{tn}>(&mut {v}); destroy {p};"),
            _ => format!("buf_clear<{tn}>[{fr}](&mut {v});"),
        };
        let read = match self.chance(0.3) {
            true => format!("let {m} = *{r}; {end} {m}"),
            false => format!("{end} *{r}"),
        };
        let code = format!(
            "{{ let {v} = buf_with_capacity<{tn}>[{al}](1usize); buf_push<{tn}>[{al}](&mut {v}, {tn} {{ k: 1 }}); let {kv} = {kz} {{ z: 0 }}; let n = if 0usize < {v}.len {{ let {r} = {kid}<{tn}, {kz}>(&{kv}, &{v}, 0usize); {read} }} else {{ 0 }}; destroy[{fr}] {v}; n }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Decisions 12876, 12886: `val<r: region>(o: Pool[r; N], g: Gen[r] N)`, by value or
    /// borrowed, its brand `r` or `_`, given a pool `p` (or a new one) beside a handle into
    /// another pool `q`. The base paired no owner argument's brand with `r`, so `g` fixed it and
    /// the call was accepted; now the owner passed fixes it (R-Home clause 6) and the call is
    /// R-Home, `region-identity` firing at `g` unchecked where the owner is passed by value. The
    /// neighbour, one draw in three: the handle lies in the pool passed, borrowed: accepted.
    fn owner_arg_region(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(pn)) = (self.cap(CapK::Alloc), self.cap(CapK::Panic)) else {
            return;
        };
        let [nm, val, p, q, g] = ["Noa", "val_oa", "p_oa", "q_oa", "g_oa"].map(|s| self.fresh(s));
        self.items
            .push(format!("struct {nm}: forget copy {{ v: Int }}"));
        let (rp, b) = match self.rng.below(2) {
            0 => ("<r: region>", "r"),
            _ => ("", "_"),
        };
        let own = self.rng.below(3) == 0;
        // By value (0), a new pool by value (1), `&` (2) or `&mut` (3); the neighbour borrows.
        let pass = if own {
            2 + self.rng.below(2)
        } else {
            self.rng.below(4)
        };
        let amp = ["", "", "&", "&mut "][pass];
        let tail = if pass < 2 { "destroy o; " } else { "" };
        self.items.push(format!(
            "fn {val}{rp}[pn: Panic](o: {amp}Pool[{b}; {nm}], g: Gen[{b}] {nm}) -> Int {{ let v = gen_get[pn](g).v; {tail}v }}"
        ));
        let arg = match pass {
            0 => p.clone(),
            1 => format!("pool[{al}]()"),
            _ => format!("{amp}{p}"),
        };
        let home = if own { &p } else { &q };
        let after = if pass == 0 {
            String::new()
        } else {
            format!("destroy {p}; ")
        };
        let code = format!(
            "{{ let {p} = pool[{al}](); let {q} = pool[{al}](); let {g} = gen_new({home}, {nm} {{ v: 1 }}); let n = {val}[{pn}]({arg}, {g}); {after}destroy {q}; n }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Decision 13019 (the second review's H1): an unbranded pool, a struct's field, lent to
    /// `mk<r: region>(p: &mut Pool[r; N]) -> Gen[r] N` (or the brand `_`), the struct destroyed
    /// before the handle is read. Decision 13016's callee names the lent owner's region by the
    /// brand, which the call's W-Name test for a lent unbranded owner did not look for, so it
    /// was accepted and region-liveness fired; now W-Name at the lend. One draw in three the
    /// callee only allocates (`-> Int`), refused as R-home-owner-arg-buf-slot-allocator-write
    /// is, and one draw in three a named pool is lent, accepted.
    fn owner_brand_lent(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(pn)) = (self.cap(CapK::Alloc), self.cap(CapK::Panic)) else {
            return;
        };
        let [nm, w, mk, x, g] = ["Nbl", "Wbl", "mk_bl", "x_bl", "g_bl"].map(|s| self.fresh(s));
        self.items
            .push(format!("struct {nm}: forget copy {{ v: Int }}"));
        self.items
            .push(format!("struct {w}: destruct {{ p: Pool[{nm}] }}"));
        let (rp, b) = match self.rng.below(2) {
            0 => ("<r: region>", "r"),
            _ => ("", "_"),
        };
        let code = match self.rng.below(3) {
            0 => {
                self.items.push(format!(
                    "fn {mk}{rp}(p: &mut Pool[{b}; {nm}]) -> Int {{ let h = gen_new(*p, {nm} {{ v: 3 }}); 0 }}"
                ));
                format!(
                    "{{ let {x} = {w} {{ p: pool[{al}]() }}; let n = {mk}(&mut {x}.p); destroy {x}; n }}"
                )
            }
            k => {
                self.items.push(format!(
                    "fn {mk}{rp}(p: &mut Pool[{b}; {nm}]) -> Gen[{b}] {nm} {{ gen_new(*p, {nm} {{ v: 3 }}) }}"
                ));
                match k {
                    1 => format!(
                        "{{ let {x} = {w} {{ p: pool[{al}]() }}; let {g} = {mk}(&mut {x}.p); destroy {x}; gen_get[{pn}]({g}).v }}"
                    ),
                    _ => format!(
                        "{{ let {x} = pool[{al}](); let {g} = {mk}(&mut {x}); let n = gen_get[{pn}]({g}).v; destroy {x}; n }}"
                    ),
                }
            }
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Decision 13230: a `held` task holding a copy of a handle into a region its handing code
    /// binds nowhere (`trh<q: region>`), beside a write of the region's storage through another
    /// copy or a callee, the executor's `with` in the function or the caller's. The base's record
    /// held nothing for the region (`task_copy` named it by its binder alone), so every form was
    /// accepted and raced (data-race unchecked). The sloppy variant writes `y`'s node before the
    /// `with` ends (R-Spawn) or hands the task to the caller's executor, whose `with` the
    /// function cannot place inside `q` (R-Escape); the neighbours write the other region `z`'s
    /// node, or `y`'s after the `with`, or hand over a task capturing no handle: accepted.
    fn task_region_handle(&mut self, out: &mut Vec<String>) {
        let (Some(rx), Some(th), Some(al)) = (
            self.root_cap(CapK::Reactor),
            self.root_cap(CapK::Threads),
            self.root_cap(CapK::Alloc),
        ) else {
            return;
        };
        self.need("Workers1");
        self.need("Exec");
        self.need("N");
        let ill = self.chance(self.sloppy);
        let v = self.simple_int().code;
        let [f, wr, a, b, y, z] =
            ["trh", "trhw", "atrh", "btrh", "ytrh", "ztrh"].map(|s| self.fresh(s));
        let make = format!("let {a} = arena[{al}](); let {y} = alloc_ref({a}, N {{ x: {v} }});");
        let code = if self.rng.below(3) == 0 {
            let read = if ill { "let w = y.x; " } else { "" };
            self.items.push(format!(
                "fn {f}<q: region>[e: Exec](y: Ref[q] N) -> Unit {{ e.spawn(|| -> Unit {{ {read}event(\"task\") }}) }}"
            ));
            format!(
                "{{ {make} with ex = Workers1[{rx}, {th}](slots[{al}]()) {{ {f}[ex]({y}); ex.readable(1); {y}.x = 3; () }}; {y}.x }}"
            )
        } else {
            self.items.push(format!(
                "fn {wr}<r: region>(x: Ref[r] N) -> Unit {{ x.x = 2 }}"
            ));
            let after = !ill && self.rng.below(2) == 0;
            let target = if ill || after { "y" } else { "z" };
            let write = match self.rng.below(2) {
                0 => format!("{target}.x = 2;"),
                _ => format!("{wr}({target});"),
            };
            let (inside, later) = if after {
                (String::new(), write)
            } else {
                (write, String::new())
            };
            self.items.push(format!(
                "fn {f}<q: region, p: region>[al: Alloc, rx: Reactor, th: Threads](y: Ref[q] N, z: Ref[p] N) -> Int {{\n    with ex = Workers1[rx, th](slots[al]()) {{ ex.spawn(|| -> Unit {{ let w = y.x; event(\"task\") }}); ex.readable(1); {inside} () }};\n    {later}\n    y.x\n}}"
            ));
            format!(
                "{{ {make} let {b} = arena[{al}](); let {z} = alloc_ref({b}, N {{ x: {v} }}); {f}[{al}, {rx}, {th}]({y}, {z}) }}"
            )
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// Decision 7266: a function, a closure or a clause receives a borrow of a generic `N<T>`
    /// nested 2 to 24 deep, whose `M<T>` recurses to a borrow of `N<T>` through a box (mutant
    /// 20300's shape), an `Rc`, a `Ref`, an enum payload, a by-value holder, or a box of a third
    /// declaration's borrow (`M<T>` boxing `&W<T>`, `W<T>` holding `&N<T>`). Each level is an
    /// instance of its own, so what the unit receives holds a borrow position per level, each
    /// reaching those below: a walk making a stand-in per way down never ended past 30 levels.
    /// The value is built of `Leaf`s and read through; accepted, quiet
    /// (A-loan-received-recursive-generic-*).
    fn received_recursive_generic(&mut self, out: &mut Vec<String>) {
        let [m, w, n, unit, eff, hd, name] = [
            "Rgm",
            "Rgw",
            "Rgn",
            "rg_unit",
            "Rge",
            "RgeH",
            "received_recursive_generic",
        ]
        .map(|p| self.fresh(p));
        // `More`'s payload, and whether it names `home`, which homes `M` and `N` and takes an
        // `Alloc` to destroy the value.
        let k = self.rng.below(6);
        let homed = matches!(k, 0 | 1 | 2 | 5);
        let al = match homed {
            true => match self.cap(CapK::Alloc) {
                Some(al) => Some(al),
                None => return,
            },
            false => None,
        };
        let more = match k {
            0 => format!("Box[home] &{n}<T>[home]"),
            1 => format!("Rc[home] &{n}<T>[home]"),
            2 => format!("Ref[home] &{n}<T>[home]"),
            3 => format!("&{n}<T>"),
            4 => {
                self.items
                    .push(format!("struct {w}<T>: destruct {{ r: &{n}<T> }}"));
                format!("{w}<T>")
            }
            _ => {
                self.items
                    .push(format!("struct {w}<T>: destruct {{ n: &{n}<T> }}"));
                format!("Box[home] &{w}<T>[home]")
            }
        };
        let home = if homed { "[home]" } else { "" };
        self.items
            .push(format!("enum {m}<T>: destruct {{ Leaf, More({more}) }}"));
        self.items.push(format!(
            "struct {n}<T>: destruct {{ a: T, m: {m}<T>{home} }}"
        ));
        let sfx = if homed { "[_]" } else { "" };
        let depth = 2 + self.rng.below(23);
        // `N` nested `depth` deep, and a value of it whose every `m` is a `Leaf`.
        let (mut ty, mut v) = (String::from("Int"), String::from("2"));
        for _ in 0..depth {
            v = format!("{n}<{ty}> {{ a: {v}, m: Leaf<{ty}>() }}");
            ty = format!("{n}<{ty}>{sfx}");
        }
        let r = if self.rng.chance(0.5) { "&" } else { "&mut " };
        let body = match self.rng.below(2) {
            0 => "1",
            _ => "let y = &(*x).a; 1",
        };
        let call = match self.rng.below(3) {
            0 => {
                self.items
                    .push(format!("fn {unit}(x: {r}{ty}) -> Int {{ {body} }}"));
                format!("{unit}({r}v)")
            }
            1 => format!("{{ let g = |x: {r}{ty}| -> Int {{ {body} }}; g({r}v) }}"),
            _ => {
                self.items.push(format!(
                    "effect {eff} {{ tail op poke(x: {r}{ty}) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {hd} for {eff} {{ tail poke(x: {r}{ty}) {{ {body} }} }}"
                ));
                format!("with c = {hd} {{ c.poke({r}v) }}")
            }
        };
        let (caps, destroy, args) = match &al {
            Some(al) => ("[a: Alloc]", "destroy[a] v;", format!("[{al}]")),
            None => ("", "destroy v;", String::new()),
        };
        self.items.push(format!(
            "fn {name}{caps}() -> Int {{\n    let v = {v};\n    let u = {call};\n    {destroy}\n    u\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7250: a unit (a function, a closure handed to a callee, a clause) receives a
    /// shared borrow through which an `Rc` reaches `&mut n` (`&Rc S`, `& &Rc S`, `&mut &Rc S`,
    /// a by-value holder of `&Rc S`), and code it hands on or starts later writes through that
    /// `&mut`: a closure handed to a callee that calls it or to an op whose clause does, a
    /// closure called by name (the `Nursery` child runners are retired, decision 13271), each
    /// written directly or in a closure it makes and calls. The hole variant reads through the
    /// received value after
    /// (R-Loan clause 15 on the entry loan of clause 11; unchecked, frozen-referent;
    /// R-loan-received-handle-*). The neighbours: the code only reads through it, or writes
    /// through an `Rc` the unit makes (A-loan-received-handle-child-*).
    /// Decision 7715: that last neighbour's write through the `&mut` its own `Rc` holds is
    /// W-Type past the handle; its twin, one draw in two, holds an `Int` `v` in that `Rc`'s
    /// payload and writes it in place.
    fn received_handle_runner(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s2, sh, name, unit, eff, hd, run, runh, call0] = [
            "Rh",
            "RhH",
            "received_handle_runner",
            "rh_unit",
            "Rhe",
            "RheH",
            "Rhr",
            "RhrH",
            "rh_call",
        ]
        .map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s2}: forget {{ r: &mut Int }}"));
        // (received type, setup beyond `b`, argument, the place written through `X`)
        let (ty, setup, arg, place) = match self.rng.below(4) {
            0 => (format!("&Rc[_] {s2}"), "", "&b", "(*X).r"),
            1 => (format!("& &Rc[_] {s2}"), "let rb = &b;", "&rb", "(**X).r"),
            2 => (
                format!("&mut &Rc[_] {s2}"),
                "let rb = &b;",
                "&mut rb",
                "(**X).r",
            ),
            _ => {
                self.items
                    .push(format!("struct {sh}: forget {{ h: &Rc[home] {s2} }}"));
                (format!("{sh}[_]"), "", "", "(*X.h).r")
            }
        };
        let arg = match arg {
            "" => format!("{sh} {{ h: &b }}"),
            a => a.to_string(),
        };
        let variant = self.rng.below(3);
        // The runner: a callee, an op's clause, or a closure called by name.
        let child = self.rng.below(3);
        // The neighbours write and read directly, the last in a function: a closure nested in
        // a clause's closure, or an `Rc` a clause makes beside a received one, is refused for
        // reasons of its own (R-Escape, R-Spawn), at the base too.
        let nested = variant == 0 && self.chance(0.5);
        let kind = match variant {
            2 => 0,
            _ => self.rng.below(3),
        };
        // A unit naming `a` takes it: the `Rc` the last neighbour makes.
        let needs_a = variant == 2;
        let own = match variant == 2 && self.chance(0.5) {
            true => {
                let pv = self.fresh("RhV");
                self.items.push(format!("struct {pv}: forget {{ v: Int }}"));
                Some(pv)
            }
            false => None,
        };
        let body = |x: &str| {
            let sub = |s: &str| s.replace('X', x);
            let (made, written) = match (variant, &own) {
                (2, None) => (
                    format!("let k = 0; let c = rc[a]({s2} {{ r: &mut k }}); "),
                    "*c.r".to_string(),
                ),
                (2, Some(pv)) => (
                    format!("let c = rc[a]({pv} {{ v: 0 }}); "),
                    "c.v".to_string(),
                ),
                _ => (String::new(), format!("*{}", sub(place))),
            };
            let act = match variant {
                1 => format!("let z = {written};"),
                _ => format!("{written} = 5;"),
            };
            let act = match nested {
                true => format!("let qq = || -> Unit {{ {act} }}; qq();"),
                false => act,
            };
            let lam = format!("|| -> Unit {{ {act} }}");
            let runs = match child {
                0 => format!("{call0}({lam});"),
                1 => format!("with q = {runh}() {{ q.run({lam}) }};"),
                _ => format!("let g = {lam}; g();"),
            };
            let close = if variant == 2 { " destroy c;" } else { "" };
            format!("{made}{runs}{close} *{}", sub(place))
        };
        self.items
            .push(format!("fn {call0}(g: fn() -> Unit) -> Unit {{ g() }}"));
        self.items.push(format!(
            "effect {run} {{ tail op run(g: fn() -> Unit) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {runh} for {run} {{ tail run(g: fn() -> Unit) {{ g() }} }}"
        ));
        let caps = if needs_a { "[a: Alloc]" } else { "" };
        let supply = if needs_a { "[a]" } else { "" };
        let call = match kind {
            0 => {
                self.items.push(format!(
                    "fn {unit}{caps}(x: {ty}) -> Int {{ {} }}",
                    body("x")
                ));
                format!("{unit}{supply}({arg})")
            }
            1 => {
                self.items.push(format!(
                    "fn {unit}(g: fn({ty}) -> Int, x: {ty}) -> Int {{ g(x) }}"
                ));
                format!("{unit}(|x: {ty}| -> Int {{ {} }}, {arg})", body("x"))
            }
            _ => {
                self.items
                    .push(format!("effect {eff} {{ tail op poke(x: {ty}) -> Int; }}"));
                self.items.push(format!(
                    "handler {hd}{caps} for {eff} {{ tail poke(x: {ty}) {{ {} }} }}",
                    body("x")
                ));
                format!("with c = {hd}{supply} {{ c.poke({arg}) }}")
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    let b = rc[a]({s2} {{ r: &mut n }});\n    {setup}\n    let v = {call};\n    destroy b;\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 7263 and 7264: a unit receives a shared position through which an `Rc` reaches
    /// `&mut n` and writes through that `&mut`. A closure literal handed to a callee or a `dyn`
    /// literal its maker calls takes `x: &mut &Rc[_] S`, the caller reading through the
    /// borrow it handed after (the literal's exit reports the ended entry loan, R-Loan clause
    /// 11); or a clause copies the `&Rc[home] S` a by-value state field holds and reads the copy
    /// after the write. Unchecked, frozen-referent; R-loan-received-{closure,dyn}-param-exit,
    /// R-loan-received-state-field-copy. The neighbours only read through the parameter, take
    /// `& &Rc[_] S` and read nothing after, or read the copy, or an `Int` field, first
    /// (A-loan-received-*). The unit is a function over `a: Alloc`, so `rc[a]` is an
    /// `Rc[_]`, not the root's `Rc[heap]` the cases spell (which typed every variant W-Type).
    fn received_exit(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s2, sr, name, app, eff, hd] =
            ["Rx", "RxH", "received_exit", "rx_app", "Rxe", "RxeH"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s2}: forget {{ r: &mut Int }}"));
        let hole = self.chance(0.5);
        // The neighbour (`near`): 0 reads only (a literal) or reads an `Int` field first (a
        // clause); 1 writes through a shared parameter (a literal) or reads the copy first.
        let near = self.rng.below(2);
        let (mty, sty) = (format!("&mut &Rc[_] {s2}"), format!("& &Rc[_] {s2}"));
        let (ty, arg, act, after) = match (hole, near) {
            (true, _) => (&mty, "&mut rb", "*(**x).r = 5; 0", "*(*rb).r"),
            (false, 0) => (&mty, "&mut rb", "*(**x).r", "*(*rb).r"),
            (false, _) => (&sty, "&rb", "*(**x).r = 5; 0", "0"),
        };
        let body = match self.rng.below(3) {
            0 => {
                self.items.push(format!(
                    "fn {app}(g: fn({ty}) -> Int, x: {ty}) -> Int {{ g(x) }}"
                ));
                format!(
                    "let rb = &b;\n    let w = {app}(|x: {ty}| -> Int {{ {act} }}, {arg});\n    let u = {after};\n    let v = w +% u;"
                )
            }
            1 => format!(
                "let rb = &b;\n    let d = dyn[a] |x: {ty}| -> Int {{ {act} }};\n    let w = d({arg});\n    destroy[a] d;\n    let u = {after};\n    let v = w +% u;"
            ),
            _ => {
                self.items.push(format!(
                    "struct {sr}: forget {{ h: &Rc[home] {s2}, c: Int }}"
                ));
                self.items
                    .push(format!("effect {eff} {{ tail op poke() -> Int; }}"));
                let clause = match (hole, near) {
                    (true, _) => "let y = self.h.h; *(*self.h.h).r = 5; *(*y).r",
                    (false, 0) => "let k = self.h.c; *(*self.h.h).r = 5; k",
                    (false, _) => "let y = self.h.h; let z = *(*y).r; *(*self.h.h).r = 5; z",
                };
                self.items.push(format!(
                    "handler {hd}(mut h: {sr}[_]) for {eff} {{ tail poke() {{ {clause} }} }}"
                ));
                format!("let v = with c = {hd}({sr} {{ h: &b, c: 3 }}) {{ c.poke() }};")
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    let b = rc[a]({s2} {{ r: &mut n }});\n    {body}\n    destroy b;\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A write through the `&mut` an `Rc`'s or `alloc_ref` cell's payload holds, reached through
    /// a borrow of the local holding the handle (`w = &b`, `m = &mut b`, a clone made through
    /// `w`), under a live shared borrow of what it writes: `w` itself or `s = &n` (decision
    /// 6723). The hole variants use that borrow after the write (R-Loan; unchecked,
    /// frozen-referent); the neighbours use it before, or read through the holder after.
    /// Decision 7715: an `&mut` held in the payload is a shared borrow past the handle, so every
    /// one of those writes is W-Type; the twin, one draw in three, writes and reads the
    /// payload's own `v` in place instead, `s` borrowing it, which any copy of the handle may
    /// do (storage past a handle is never frozen, core.md §8.23).
    fn handle_holder_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s, name] = ["Hh", "handle_holder_write"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ r: &mut Int, v: Int }}"));
        let lit = format!("{s} {{ r: &mut n, v: 0 }}");
        let rc = self.chance(0.5);
        let (setup, close) = match rc {
            true => (format!("let b = rc[a]({lit});"), "destroy b;"),
            false => (
                format!("let ar = arena[a](); let b = alloc_ref(ar, {lit});"),
                "",
            ),
        };
        let body = match self.rng.below(if rc { 7 } else { 6 }) {
            0 => "let w = &b; *(*w).r = 5; t = *(*w).r;",
            1 => "let s = &n; let w = &b; *(*w).r = 5; t = *s;",
            2 => "let s = &n; let m = &mut b; *(*m).r = 5; t = *s;",
            3 => "let w = &b; t = *(*w).r; *(*w).r = 5;",
            4 => "let w = &b; *(*w).r = 5; t = *b.r;",
            5 => "let s = &n; t = *s; let w = &b; *(*w).r = 5;",
            _ => "let w = &b; let d = rc_clone(w); *d.r = 5; t = *(*w).r; destroy d;",
        };
        let body = match self.rng.below(3) {
            0 => (body.replace("*(*w).r", "(*w).v"))
                .replace("*(*m).r", "(*m).v")
                .replace("*d.r", "d.v")
                .replace("*b.r", "b.v")
                .replace("let s = &n;", "let s = &(*b).v;"),
            _ => body.to_string(),
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    let t = 0;\n    {setup}\n    {body}\n    {close}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 6724: the write through the `&mut n` an `Rc`'s or `alloc_ref` cell's payload
    /// holds, made by code handed `h`, a shared borrow of the holder: a callee, a callee's
    /// callee, a callback or a clause (`Rc` only) reading through `h` after it, or a caller
    /// reading through its argument `w` after `poke(w)` (R-Loan; unchecked, frozen-referent).
    /// The neighbours read before the write, or through the holder `b` itself after the call.
    /// Decision 7715: an `&mut` held in the payload is a shared borrow past the handle, so every
    /// such write is W-Type; the twin, one draw in three, holds an `Int` `v` in the payload
    /// instead and writes and reads it in place in the same forms (a payload holding an `&mut`
    /// beside `v` made `poke(w)` a writer of `w`'s loan, R-Loan, until decision 7770 deleted
    /// that: the caller form with one is accepted now, and quiet).
    fn handle_holder_callee(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s, wr, wr2, ap, poke, name, e, hd] = [
            "Hc",
            "hc_wr",
            "hc_wr2",
            "hc_apply",
            "hc_poke",
            "handle_holder_callee",
            "Hce",
            "HceH",
        ]
        .map(|n| self.fresh(n));
        let rc = self.chance(0.5);
        let pt = if rc {
            format!("&Rc[heap] {s}")
        } else {
            format!("&Ref[_] {s}")
        };
        let twin = self.rng.below(3) == 0;
        let (field, init) = match twin {
            true => ("v: Int", "v: 0"),
            false => ("r: &mut Int", "r: &mut n"),
        };
        self.items.push(format!("struct {s}: forget {{ {field} }}"));
        let lit = format!("{s} {{ {init} }}");
        let (setup, close) = match rc {
            true => (format!("let b = rc[a]({lit});"), "destroy b;"),
            false => (
                format!("let ar = arena[a](); let b = alloc_ref(ar, {lit});"),
                "",
            ),
        };
        let before = self.chance(0.5);
        let at = |x: &str| match twin {
            true => format!("(*{x}).v"),
            false => format!("*(*{x}).r"),
        };
        let ph = at("h");
        let wbody = match before {
            true => format!("let y = {ph}; {ph} = 5; y"),
            false => format!("{ph} = 5; {ph}"),
        };
        self.items
            .push(format!("fn {wr}(h: {pt}) -> Int {{ {wbody} }}"));
        self.items
            .push(format!("fn {poke}(h: {pt}) -> Unit {{ {ph} = 5 }}"));
        // A callback's or an op's `&Ref[_]` parameter fixes the cell's region at `heap` (R-Home,
        // W-Type), so the cell takes the callee and caller forms only.
        let form = match self.rng.below(if rc { 5 } else { 3 }) {
            2 if !rc => 3,
            k => k,
        };
        let body = match form {
            0 => format!("t = {wr}(&b);"),
            1 => {
                let read = if before {
                    format!("let y = {ph}; ")
                } else {
                    String::new()
                };
                let tail = if before { "y" } else { &ph };
                self.items.push(format!(
                    "fn {wr2}(h: {pt}) -> Int {{ {read}{poke}(h); {tail} }}"
                ));
                format!("t = {wr2}(&b);")
            }
            2 => {
                self.items.push(format!(
                    "fn {ap}(g: fn({pt}) -> Int, b: {pt}) -> Int {{ g(b) }}"
                ));
                format!("t = {ap}(|h: {pt}| -> Int {{ {wbody} }}, &b);")
            }
            3 => match before {
                true => {
                    let tb = if twin { "b.v" } else { "*b.r" };
                    format!("let w = &b; {poke}(w); t = {tb};")
                }
                false => format!("let w = &b; {poke}(w); t = {};", at("w")),
            },
            _ => {
                self.items
                    .push(format!("effect {e} {{ tail op poke(h: {pt}) -> Int; }}"));
                self.items.push(format!(
                    "handler {hd} for {e} {{ tail poke(h: {pt}) {{ {wbody} }} }}"
                ));
                format!("t = with c = {hd} {{ c.poke(&b) }};")
            }
        };
        // An op's `&Rc[heap]` parameter fixes the payload's region, so the `Rc` forms allocate
        // at `heap`.
        let ak = if rc { "Alloc[heap]" } else { "Alloc" };
        self.items.push(format!(
            "fn {name}[a: {ak}]() -> Int {{\n    let n = 0;\n    let t = 0;\n    {setup}\n    {body}\n    {close}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// A shared borrow of `n` (`w = &n`, or both fields of a generic `copy` struct) live across
    /// a call handing `&mut n` at a type parameter to code typed at the instantiation, which
    /// writes it (decision 6584): a callback, through one generic callee or two, an op of an
    /// effect naming the parameter, or a `dyn` box; or replacing an `Option`
    /// a payload borrow is into. The hole variant reads the borrow after the call (R-Loan;
    /// unchecked, frozen-referent or shape); the neighbours read it before, or hand `&mut n` to
    /// a callee that sees its parameter only opaquely (`take`).
    fn generic_mut_handed(&mut self, out: &mut Vec<String>) {
        let [ap, ap2, e, h, go, ad, tk, two] = [
            "gm_apply",
            "gm_apply2",
            "Gm",
            "GmH",
            "gm_go",
            "gm_dyn",
            "gm_take",
            "GmTwo",
        ]
        .map(|n| self.fresh(n));
        let caps = self.cap(CapK::Alloc).zip(self.cap(CapK::Free));
        self.items.push(format!(
            "fn {ap}<T>(x: T, f: fn(T) -> Int) -> Int {{ f(x) }}"
        ));
        let write = "|p: &mut Int| -> Int { *p = *p +% 1; *p }";
        let (head, call, tail) = match self.rng.below(if caps.is_some() { 6 } else { 5 }) {
            0 => ("", format!("{ap}<&mut Int>(&mut n, {write})"), ""),
            1 => {
                self.items.push(format!(
                    "fn {ap2}<U>(x: U, f: fn(U) -> Int) -> Int {{ {ap}<U>(x, f) }}"
                ));
                ("", format!("{ap2}<&mut Int>(&mut n, {write})"), "")
            }
            2 => {
                self.items
                    .push(format!("effect {e}<T> {{ tail op poke(x: T) -> Int; }}"));
                self.items.push(format!(
                    "handler {h} for {e}<&mut Int> {{ tail poke(x: &mut Int) {{ *x = *x +% 1; 0 }} }}"
                ));
                self.items.push(format!(
                    "fn {go}<T>[c: {e}<T>](x: T) -> Int {{ c.poke(x) }}"
                ));
                (
                    "",
                    format!("with c = {h} {{ {go}<&mut Int>[c](&mut n) }}"),
                    "",
                )
            }
            3 => {
                self.items
                    .push(format!("fn {tk}<T>(x: T) -> Int {{ destroy x; 0 }}"));
                ("", format!("{tk}<&mut Int>(&mut n)"), "")
            }
            4 => {
                // A payload borrow `w` into `Some`, which the callback replaces with `None`.
                let read = if self.chance(0.5) { "*w +% k" } else { "k" };
                let early = if read == "k" { "let t = *w; " } else { "" };
                let name = self.fresh("generic_mut_shape");
                self.items.push(format!(
                    "fn {name}() -> Int {{\n    let n = Some<Int>(5);\n    match &n {{\n        Some(w) => {{ {early}let k = {ap}<&mut Option<Int>>(&mut n, |p: &mut Option<Int>| -> Int {{ *p = None<Int>(); 0 }}); {read} }},\n        None => 0,\n    }}\n}}"
                ));
                let call = Val::int(format!("{name}()")).calling(true);
                self.let_val(out, Ty::Int, call, 0.0);
                return;
            }
            _ => {
                self.items.push(format!(
                    "fn {ad}<T>(x: T, g: &Box[_] dyn fn(T) -> Int) -> Int {{ g(x) }}"
                ));
                (
                    "let g = dyn[a] |p: &mut Int| -> Int { *p = *p +% 1; 0 };",
                    format!("{ad}<&mut Int>(&mut n, &g)"),
                    "destroy[fr] g;",
                )
            }
        };
        let (lend, read) = match self.chance(0.5) {
            true => ("let w = &n;".to_string(), "*w"),
            false => {
                self.items.push(format!(
                    "struct {two}<T: copy>: forget copy {{ a: T, b: T }}"
                ));
                (format!("let w = {two}<&Int> {{ a: &n, b: &n }};"), "*w.a")
            }
        };
        let body = match self.chance(0.5) {
            true => format!("{lend} let k = {call}; let t = {read};"),
            false => format!("{lend} let t = {read}; let k = {call};"),
        };
        let name = self.fresh("generic_mut_handed");
        let (params, args) = match (tail.is_empty(), caps) {
            (false, Some((al, fr))) => ("[a: Alloc, fr: Free]", format!("[{al}, {fr}]")),
            _ => ("", String::new()),
        };
        self.items.push(format!(
            "fn {name}{params}() -> Int {{\n    let n = 0;\n    {head}\n    {body}\n    {tail}\n    t +% k\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// The holder of an `&mut n` and how its exclusive loan is then used, for `shared_ends_mut`
    /// and `use_ends_reborrow`: (setup, the `&mut`'s expression, the use, teardown, whether it
    /// needs `a: Alloc`, whether it is the binder `m` of `match o`, which then wraps the rest).
    fn loan_holder_use(&mut self, captures: bool) -> (String, String, String, String, bool, bool) {
        let [s, set] = ["Lh", "lh_set"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ r: &mut Int }}"));
        let (setup, x, close, alloc, payload) = match self.rng.below(if captures { 5 } else { 4 }) {
            0 => ("let m = &mut n;".to_string(), "m", "", false, false),
            1 => (
                format!("let h = {s} {{ r: &mut n }};"),
                "h.r",
                "",
                false,
                false,
            ),
            2 => (
                "let o = Some<&mut Int>(&mut n);".to_string(),
                "m",
                "",
                false,
                true,
            ),
            3 => (
                format!("let b = rc[a]({s} {{ r: &mut n }});"),
                "(*b).r",
                "destroy b;",
                true,
                false,
            ),
            _ => {
                let setup = "let m = &mut n; let f = || -> Unit { *m = *m +% 1 };";
                return (
                    setup.to_string(),
                    "m".to_string(),
                    "f();".to_string(),
                    String::new(),
                    false,
                    false,
                );
            }
        };
        let used = match self.rng.below(5) {
            0 => format!("*{x} = *{x} +% 1;"),
            1 => {
                self.items
                    .push(format!("fn {set}(r: &mut Int) -> Unit {{ *r = *r +% 1 }}"));
                format!("{set}({x});")
            }
            2 => {
                self.items
                    .push(format!("fn {set}(r: &mut Int) -> Unit {{ *r = *r +% 1 }}"));
                format!("{set}({{ {x} }});")
            }
            3 => format!("let lk = {s} {{ r: {x} }}; *lk.r = 2;"),
            _ => format!("let lk = replace({x}, 5);"),
        };
        (
            setup,
            x.to_string(),
            used,
            close.to_string(),
            alloc,
            payload,
        )
    }

    /// R-Loan clause 14 (T1, decision 7180): a shared borrow `w = &n` taken while an `&mut n`
    /// is held in a local, a struct field, an enum payload binder, an `Rc` payload or a
    /// closure's capture, which is then used: written through directly, handed to a callee,
    /// moved into a block or a struct, stored through `replace`, or the closure called. The
    /// hole variant reads `w` after that use (R-Loan; unchecked, frozen-referent: the round's
    /// LoanAudit holes H1-H6, R-loan-shared-ends-mut-*); the neighbour takes `w` after the
    /// `&mut`'s last use (A-loan-shared-after-mut-*). Either takes `w` in straight-line code,
    /// in a `for` body or in a block (the hole variant re-points an outer `w` there), and a
    /// quarter of the draws hold a view instead (`shared_ends_view`; decision 7319).
    fn shared_ends_mut(&mut self, out: &mut Vec<String>) {
        if self.chance(0.25)
            && let (Some(al), Some(fr), Some(pn)) = (
                self.cap(CapK::Alloc),
                self.cap(CapK::Free),
                self.cap(CapK::Panic),
            )
        {
            return self.shared_ends_view(out, (al, fr, pn));
        }
        let al = self.cap(CapK::Alloc);
        let (setup, _, used, close, alloc, payload) = self.loan_holder_use(true);
        if alloc && al.is_none() {
            return;
        }
        let body = match (self.chance(0.5), self.rng.below(3)) {
            (true, 0) => format!("let w = &n; {used} t = *w; {close}"),
            (true, 1) => {
                format!("let w = &t; for i in 0usize..2usize {{ w = &n }}; {used} t = *w; {close}")
            }
            (true, _) => format!("let w = &t; {{ w = &n }}; {used} t = *w; {close}"),
            (false, 0) => format!("{used} {close} let w = &n; t = *w;"),
            (false, 1) => {
                format!("{used} {close} for i in 0usize..2usize {{ let w = &n; t = *w }};")
            }
            (false, _) => format!("{used} {close} {{ let w = &n; t = *w }};"),
        };
        let body = match payload {
            true => format!("match o {{ Some(m) => {{ {body} }}, None => () }};"),
            false => body,
        };
        let name = self.fresh("shared_ends_mut");
        let (params, args) = match (alloc, al) {
            (true, Some(al)) => ("[a: Alloc]", format!("[{al}]")),
            _ => ("", String::new()),
        };
        self.items.push(format!(
            "fn {name}{params}() -> Int {{\n    let n = 0;\n    let t = 0;\n    {setup}\n    {body}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// `shared_ends_mut` over a view `x = buf_slice_mut_checked(&mut v, 0, 1)`, whose loan is an
    /// element range's, which no loan site names: the shared borrow `&v` is taken (and read
    /// through) straight, in a `for` body or in a block. The hole variant writes through `x`
    /// after it (R-Loan; static only: no monitor sees a slot written under a shared borrow of
    /// the whole `Buf`); the neighbours write before it or never use `x` again, as
    /// `tests/native.rs`'s VIEWS, which a `for` body refused (R-Escape at the back edge) before
    /// decision 7319 (A-loan-shared-in-loop-ends-outer-mut).
    fn shared_ends_view(&mut self, out: &mut Vec<String>, (al, fr, pn): (String, String, String)) {
        let setup = "let v = buf_with_capacity<Int>[a](2usize); buf_push<Int>[a](&mut v, 1); \
                     let x = buf_slice_mut_checked<Int>[p](&mut v, 0usize, 1usize);";
        let used = "let lk = slice_replace_checked<Int>[p](&mut *x, 0usize, 5);";
        let read = |i: &str| format!("let e = buf_ref_checked<Int>[p](&v, {i}); t = t +% *e;");
        let shared = match self.rng.below(3) {
            0 => read("0usize"),
            1 => format!("for i in 0usize..v.len {{ {} }};", read("i")),
            _ => format!("{{ {} }};", read("0usize")),
        };
        let body = match self.rng.below(3) {
            0 => format!("{shared} {used}"),
            1 => format!("{used} {shared}"),
            _ => shared,
        };
        let name = self.fresh("shared_ends_view");
        self.items.push(format!(
            "fn {name}[a: Alloc, f: Free, p: Panic]() -> Int {{\n    let t = 0;\n    {setup}\n    {body}\n    destroy[f] v;\n    t\n}}"
        ));
        let call = Val::int(format!("{name}[{al}, {fr}, {pn}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Loan clause 14 (T3, decision 7180): a shared reborrow `w = &*x` through an `&mut n`
    /// held in a local, a struct field, an enum payload binder or an `Rc` payload, across a use
    /// of `x` itself: written through, handed to a callee, moved into a block or a struct, or
    /// stored through `replace`. The hole variant reads `w` after that use (R-Loan; unchecked,
    /// frozen-referent, but for the `Rc` payload, which no monitor sees: decision 7200;
    /// R-loan-use-ends-reborrow-*); the neighbour reads it before (A-loan-reborrow-read-before-*).
    fn use_ends_reborrow(&mut self, out: &mut Vec<String>) {
        let al = self.cap(CapK::Alloc);
        let (setup, x, used, close, alloc, payload) = self.loan_holder_use(false);
        if alloc && al.is_none() {
            return;
        }
        let body = match self.chance(0.5) {
            true => format!("let w = &*{x}; {used} t = *w; {close}"),
            false => format!("let w = &*{x}; t = *w; {used} {close}"),
        };
        let body = match payload {
            true => format!("match o {{ Some(m) => {{ {body} }}, None => () }};"),
            false => body,
        };
        let name = self.fresh("use_ends_reborrow");
        let (params, args) = match (alloc, al) {
            (true, Some(al)) => ("[a: Alloc]", format!("[{al}]")),
            _ => ("", String::new()),
        };
        self.items.push(format!(
            "fn {name}{params}() -> Int {{\n    let n = 0;\n    let t = 0;\n    {setup}\n    {body}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Loan clause 14 (T3) × clause 11 (decision 7198): a shared reborrow `w = &*m` of an
    /// `&mut` the function received, as a parameter or a by-value holder's field, across a use
    /// moving `m` on: into a struct, a block, a callee or a block operand, each then writing
    /// through it. The hole variant reads `w` after that use (R-Loan; unchecked,
    /// frozen-referent: spikes/r7100-loan/audit/received, R-loan-received-mut-moved-under-
    /// reborrow); the neighbour reads it before (A-loan-received-mut-moved-after-reborrow).
    fn received_mut_moved(&mut self, out: &mut Vec<String>) {
        let [s, set, name, go] =
            ["Rm", "rm_set", "received_mut_moved", "rm_go"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ m: &mut Int }}"));
        self.items
            .push(format!("fn {set}(r: &mut Int) -> Unit {{ *r = *r +% 1 }}"));
        let (param, m, arg) = match self.chance(0.5) {
            true => (
                "m: &mut Int".to_string(),
                "m".to_string(),
                "&mut n".to_string(),
            ),
            false => (
                format!("h: {s}"),
                "h.m".to_string(),
                format!("{s} {{ m: &mut n }}"),
            ),
        };
        let used = match self.rng.below(4) {
            0 => format!("let s = {s} {{ m: {m} }}; *s.m = 2;"),
            1 => format!("let k = {{ {m} }}; *k = 2;"),
            2 => format!("{set}({m});"),
            _ => format!("{set}({{ {m} }});"),
        };
        let body = match self.chance(0.5) {
            true => format!("let w = &*{m}; {used} let t = *w;"),
            false => format!("let w = &*{m}; let t = *w; {used}"),
        };
        self.items.push(format!(
            "fn {name}({param}) -> Int {{\n    {body}\n    t\n}}"
        ));
        self.items
            .push(format!("fn {go}() -> Int {{ let n = 0; {name}({arg}) }}"));
        let call = Val::int(format!("{go}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Loan clause 15 × W-Type clause 15 (decisions 7199, 7204): a reborrow `w = &*t.m`
    /// stored into `t.a` of the holder `t = S { a: &k, m }` of its `&mut`, received or a
    /// local's, then a write through `t.m`, directly or by a callee, and `*t.a` read after it
    /// (R-Loan; unchecked, frozen-referent: audit/received/h2-assign-into-holder,
    /// R-loan-received-mut-holder-write, R-loan-holder-reborrow-callee-write). The neighbour
    /// keeps the reborrow out of the holder and reads it before the write
    /// (A-loan-received-mut-holder-write-read-first; stored in `t`, Rust refuses it too, E0506).
    fn reborrow_into_holder(&mut self, out: &mut Vec<String>) {
        let [s, set, name, go] =
            ["Rh", "rh_set", "reborrow_into_holder", "rh_go"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s}: forget {{ a: &Int, m: &mut Int }}"));
        self.items
            .push(format!("fn {set}(r: &mut Int) -> Unit {{ *r = 5 }}"));
        let (param, head, arg) = match self.chance(0.5) {
            true => ("m: &mut Int", "", "&mut n"),
            false => ("n: Int", "let m = &mut n; ", "n"),
        };
        let write = match self.chance(0.5) {
            true => "*t.m = 5;".to_string(),
            false => format!("{set}(t.m);"),
        };
        let body = match self.chance(0.5) {
            true => format!("t.a = w; {write} let r = *t.a;"),
            false => format!("let r = *w; {write}"),
        };
        self.items.push(format!(
            "fn {name}({param}) -> Int {{\n    {head}let k = 1;\n    let t = {s} {{ a: &k, m: m }};\n    let w = &*t.m;\n    {body}\n    r\n}}"
        ));
        self.items
            .push(format!("fn {go}() -> Int {{ let n = 0; {name}({arg}) }}"));
        let call = Val::int(format!("{go}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// R-Loan clause 1 (decision 7203) [from Rust's drop check, RFC 1238/1327]: a value holding
    /// `&mut n`, in a local, a box, an `Rc` or a `Mutex`, released while a shared borrow of `n`
    /// taken after it lives, read after the release. A release uses the borrow only where its
    /// glue sees it: a `drop` body writing or reading through it, or one of a struct holding
    /// such a struct, is R-Loan at the release (unchecked, the writer fires frozen-referent:
    /// R-loan-release-glue-uses-borrow-*); a `forget` struct, a `destruct` one with no `drop`,
    /// or one whose only glue holds no borrow, is accepted and quiet
    /// (A-loan-release-sees-no-borrow-*).
    fn release_glue(&mut self, out: &mut Vec<String>) {
        let [ty, d, name] = ["Rg", "RgD", "release_glue"].map(|n| self.fresh(n));
        let (decl, val) = match self.rng.below(6) {
            0 => (
                format!("struct {ty}: destruct {{ r: &mut Int }} drop {{ *self.r = 7 }}"),
                format!("{ty} {{ r: &mut n }}"),
            ),
            1 => (
                format!("struct {ty}: destruct {{ r: &mut Int }} drop {{ let t = *self.r; () }}"),
                format!("{ty} {{ r: &mut n }}"),
            ),
            2 => {
                self.items.push(format!(
                    "struct {d}: destruct {{ r: &mut Int }} drop {{ *self.r = 7 }}"
                ));
                (
                    format!("struct {ty}: destruct {{ d: {d} }}"),
                    format!("{ty} {{ d: {d} {{ r: &mut n }} }}"),
                )
            }
            3 => (
                format!("struct {ty}: forget {{ r: &mut Int }}"),
                format!("{ty} {{ r: &mut n }}"),
            ),
            4 => (
                format!("struct {ty}: destruct {{ r: &mut Int }}"),
                format!("{ty} {{ r: &mut n }}"),
            ),
            _ => {
                self.items
                    .push(format!("struct {d}: destruct {{ k: Int }} drop {{ () }}"));
                (
                    format!("struct {ty}: destruct {{ r: &mut Int, d: {d} }}"),
                    format!("{ty} {{ r: &mut n, d: {d} {{ k: 1 }} }}"),
                )
            }
        };
        self.items.push(decl);
        let caps = self.cap(CapK::Alloc).zip(self.cap(CapK::Free));
        let (hold, release, params, args) = match (self.rng.below(4), &caps) {
            (0, Some((al, fr))) => (
                format!("new[a] {val}"),
                "destroy[fr] b;",
                "[a: Alloc, fr: Free]",
                format!("[{al}, {fr}]"),
            ),
            (1, Some((al, _))) => (
                format!("rc[a]({val})"),
                "destroy b;",
                "[a: Alloc]",
                format!("[{al}]"),
            ),
            (2, _) => (format!("mutex({val})"), "destroy b;", "", String::new()),
            _ => (val, "destroy b;", "", String::new()),
        };
        self.items.push(format!(
            "fn {name}{params}() -> Int {{\n    let n = 0;\n    let b = {hold};\n    let w = &n;\n    {release}\n    *w\n}}"
        ));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 7210–7211: a shared borrow of handle storage whose type reaches an `&mut n`
    /// made outside the handle (an `Rc`'s or `alloc_ref` cell's payload field or the payload
    /// whole, a call result lending one; a handler-state field in a clause, exclusive or
    /// `shared`, or a field of a struct there) live across a write through that `&mut`:
    /// directly, through a clone of the handle, or by a callee handed it. And decision 7359's:
    /// the handle held in the handler's state (an `Rc`, a `Ref` cell, or a `Box`, whose payload
    /// is state storage), `&*self.m` beside `&mut **self.m` in either order or a callee handed
    /// it. The hole variants read through the borrow after the write (R-Loan; unchecked,
    /// frozen-referent; R-loan-handle-field-borrow-*, R-loan-state-handle-*); the neighbours
    /// read before it, write the handle's own storage, or hold an `&mut` made past another
    /// handle (A-loan-handle-field-borrow-*, A-loan-state-handle-*).
    fn handle_field_borrow(&mut self, out: &mut Vec<String>) {
        let al = self.cap(CapK::Alloc);
        let [s, sa, inn, e, h, idr, pk, name] = [
            "Hf",
            "HfA",
            "HfIn",
            "Hfe",
            "HfH",
            "hf_idr",
            "hf_poke",
            "handle_field_borrow",
        ]
        .map(|n| self.fresh(n));
        let hole = self.chance(0.6);
        let Some(al) = al.filter(|_| self.chance(0.6)) else {
            // In a clause: `self.r`, or `self.s.r` through a struct field of the state.
            let shared = if self.chance(0.5) { " shared" } else { "" };
            let (field, arg, place, borrow, read) = match self.rng.below(4) {
                0 => {
                    self.items
                        .push(format!("struct {inn}: forget {{ r: &mut Int }}"));
                    let arg = format!("{inn} {{ r: &mut n }}");
                    let f = format!("mut s: {inn}");
                    (f, arg, "self.s.r", "let y = &self.s;", "*(*y).r")
                }
                1 => {
                    self.items
                        .push(format!("struct {inn}: forget {{ r: &mut Int }}"));
                    let arg = format!("{inn} {{ r: &mut n }}");
                    let f = format!("mut s: {inn}");
                    (f, arg, "self.s.r", "let y = &*self.s.r;", "*y")
                }
                _ => {
                    let f = "mut r: &mut Int".to_string();
                    (f, "&mut n".into(), "self.r", "let y = &self.r;", "**y")
                }
            };
            let body = match hole {
                true => format!("{borrow} *{place} = 5; {read}"),
                false => format!("{borrow} let v = {read}; *{place} = 5; v"),
            };
            self.items
                .push(format!("effect {e} {{ tail op poke() -> Int; }}"));
            self.items.push(format!(
                "handler {h}({field}) for {e}{shared} {{ tail poke() {{ {body} }} }}"
            ));
            self.items.push(format!(
                "fn {name}() -> Int {{\n    let n = 0;\n    with c = {h}({arg}) {{ c.poke() }}\n}}"
            ));
            let call = Val::int(format!("{name}()")).calling(true);
            self.let_val(out, Ty::Int, call, 0.0);
            return;
        };
        if self.chance(0.35) {
            self.state_handle_borrow(out, al, hole, [e, h, pk, name]);
            return;
        }
        let rc = self.chance(0.5);
        self.items
            .push(format!("struct {s}: forget {{ r: &mut Int, k: Int }}"));
        // A neighbour may hold an `&mut` made past another `Rc`, into its storage.
        let inside = rc && !hole && self.chance(0.3);
        let target = if inside {
            self.items.push(format!("struct {sa}: forget {{ a: Int }}"));
            "&mut (*q0).a"
        } else {
            "&mut n"
        };
        let lit = format!("{s} {{ r: {target}, k: 0 }}");
        let (setup, close) = match (rc, inside) {
            (true, true) => (
                format!("let q0 = rc[a]({sa} {{ a: 0 }}); let q = rc[a]({lit});"),
                "destroy q; destroy q0;",
            ),
            (true, false) => (format!("let q = rc[a]({lit});"), "destroy q;"),
            (false, _) => (
                format!("let ar = arena[a](); let q = alloc_ref(ar, {lit});"),
                "",
            ),
        };
        let (borrow, read) = match self.rng.below(3) {
            0 => ("let y = &*q;".to_string(), "*(*y).r"),
            1 => {
                self.items
                    .push(format!("fn {idr}(r: &&mut Int) -> &&mut Int {{ r }}"));
                (format!("let y = {idr}(&(*q).r);"), "**y")
            }
            _ => ("let y = &(*q).r;".to_string(), "**y"),
        };
        let pt = match rc {
            true => format!("&Rc[heap] {s}"),
            false => format!("&Ref[_] {s}"),
        };
        let write = match self.rng.below(3) {
            0 if rc => "let q2 = rc_clone(&q); *(*q2).r = 5; destroy q2;".to_string(),
            1 => {
                self.items
                    .push(format!("fn {pk}(b: {pt}) -> Unit {{ *(**b).r = 5 }}"));
                format!("{pk}(&q);")
            }
            _ => "*(*q).r = 5;".to_string(),
        };
        let body = match (hole, self.rng.below(2)) {
            (true, _) => format!("{borrow} {write} {read}"),
            (false, 0) => format!("{borrow} let v = {read}; {write} v"),
            (false, _) => format!("{borrow} (*q).k = 5; {read}"),
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    {setup}\n    let t = {{ {body} }};\n    {close}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// `handle_field_borrow`'s handle held in the handler's state (decision 7359): `mut m`
    /// holds an `Rc` or `Box` (with a `Free` to destroy it in `finally`) or a `Ref` cell whose
    /// payload is `&mut n`; the clause borrows the payload `p = &*self.m` and writes `n` through
    /// `&mut **self.m`, made before or after `p` or handed to a callee, then reads `**p` (the
    /// hole) or reads it first (the neighbour).
    fn state_handle_borrow(
        &mut self,
        out: &mut Vec<String>,
        al: String,
        hole: bool,
        n: [String; 4],
    ) {
        let [e, h, pk, name] = n;
        let want = self.rng.below(3);
        let fr = match want {
            1 => None,
            _ => self.cap(CapK::Free),
        };
        let kind = if fr.is_some() { want } else { 1 };
        let (ty, arg, setup) = match kind {
            0 => ("Rc[heap]", "rc[a](&mut n)", ""),
            1 => ("Ref[_]", "alloc_ref(ar, &mut n)", "let ar = arena[a](); "),
            _ => ("Box[heap]", "new[a] (&mut n)", ""),
        };
        let (hcaps, fin, fparams, fargs) = match (kind, fr) {
            (1, _) | (_, None) => (
                String::new(),
                "",
                "[a: Alloc]".to_string(),
                format!("[{al}]"),
            ),
            (_, Some(fr)) => (
                "[f: Free[heap]]".to_string(),
                " finally { let b = self.m; destroy[f] b }",
                "[a: Alloc, f: Free]".to_string(),
                format!("[{al}, {fr}]"),
            ),
        };
        let inst = if hcaps.is_empty() { "" } else { "[f]" };
        self.items
            .push(format!("fn {pk}(r: &mut Int) -> Unit {{ *r = 5 }}"));
        let body = match (hole, self.rng.below(3)) {
            (true, 0) => "let w = &mut **self.m; let p = &*self.m; *w = 5; **p".to_string(),
            (true, 1) => "let p = &*self.m; let w = &mut **self.m; *w = 5; **p".to_string(),
            (true, _) => format!("let p = &*self.m; {pk}(&mut **self.m); **p"),
            (false, 0) => "let p = &*self.m; let v = **p; let w = &mut **self.m; *w = 5; v".into(),
            (false, _) => format!("let p = &*self.m; let v = **p; {pk}(&mut **self.m); v"),
        };
        let shared = if self.chance(0.5) { " shared" } else { "" };
        self.items
            .push(format!("effect {e} {{ tail op poke() -> Int; }}"));
        self.items.push(format!(
            "handler {h}{hcaps}(mut m: {ty} &mut Int) for {e}{shared} {{ tail poke() {{ {body} }}{fin} }}"
        ));
        self.items.push(format!(
            "fn {name}{fparams}() -> Int {{\n    let n = 0;\n    {setup}with c = {h}{inst}({arg}) {{ c.poke() }}\n}}"
        ));
        let call = Val::int(format!("{name}{fargs}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7291 (hole, found by mutation): an allocator with a region of its own makes the
    /// bytes its `&mut` field points to (directly, or in a by-value struct field) storage of
    /// that region, so its instance holds a loan of them for its life; a clause uses that
    /// `&mut` as a value (copied into a local, out of the holder, into a block or a struct),
    /// hands it to a callee that only reads, or borrows the place shared, before or after
    /// making the storage, then may replace the bytes, and the region is used after. The hole
    /// variants use the `&mut` as a value and may replace the bytes (R-Loan at the use, and at
    /// the write; unchecked, borrow-liveness: R-loan-lent-ended-by-*); the neighbours, three
    /// draws in five, read through a callee or a shared borrow or do nothing, and replace
    /// nothing (a replacement is R-Loan whatever precedes it: the region holds the bytes)
    /// (A-loan-lent-*).
    fn lent_ended_use(&mut self, out: &mut Vec<String>) {
        let [h, hd, rd, name] = ["Lt", "LtH", "lt_read", "lent_ended_use"].map(|n| self.fresh(n));
        // The field, its constructor argument, the place lent, the `&mut` to it and the value a
        // use may take of the field (the holder itself, for a by-value struct field).
        let (field, arg, place, m, whole) = match self.chance(0.4) {
            true => {
                let r = self.fresh("LtR");
                self.items.push(format!(
                    "struct {r}: forget copy {{ m: &mut Array[4096] u8, n: Int }}"
                ));
                let arg = format!("{r} {{ m: &mut b, n: 0 }}");
                (
                    format!("mut r: {r}"),
                    arg,
                    "*self.r.m",
                    "self.r.m",
                    "self.r",
                )
            }
            false => (
                "mut buf: &mut Array[4096] u8".to_string(),
                "&mut b".to_string(),
                "*self.buf",
                "self.buf",
                "self.buf",
            ),
        };
        let hole = self.chance(0.4);
        let pick = match hole {
            true => self.rng.below(3),
            false => 3 + self.rng.below(3),
        };
        let used = match pick {
            0 => format!("let q = {whole};"),
            1 => format!("let q = {{ {m} }};"),
            2 => {
                self.items
                    .push(format!("struct {hd}: forget {{ m: &mut Array[4096] u8 }}"));
                format!("let q = {hd} {{ m: {m} }};")
            }
            3 => {
                self.items.push(format!(
                    "fn {rd}(b: &mut Array[4096] u8) -> usize {{ bytes_len(array_view(&*b)) }}"
                ));
                format!("let k = {rd}({m});")
            }
            4 => format!("let w = &{place}; let k = bytes_len(array_view(w));"),
            _ => String::new(),
        };
        let (before, after) = match self.chance(0.5) {
            true => (used, String::new()),
            false => (String::new(), used),
        };
        let write = match hole && self.chance(0.6) {
            true => format!("{place} = array_repeat(0u8, 4096);"),
            false => String::new(),
        };
        self.items.push(format!(
            "handler {h}({field}, mut used: usize) for Alloc {{\n    tail alloc(l: Layout) {{\n        let m = unsafe {{\n            {before}\n            mem_from_ptr(bump_alloc(bytes_storage(&mut {place}), &mut self.used, &l), l.size)\n        }};\n        {after}\n        {write}\n        m\n    }}\n    tail free(p: Mem[_]) {{ discard p }}\n    tail resize(p: &mut Mem[_], l: Layout) {{ () }}\n}}"
        ));
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let b: Array[4096] u8 = array_repeat(0u8, 4096);\n    with al = {h}({arg}, 0usize) {{\n        let a = arena[al]();\n        let r = alloc_ref(a, 5);\n        let r2 = alloc_ref(a, 6);\n        let v = *r +% *r2;\n        destroy a;\n        v\n    }}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7299: a function receives `&Rc[_] S` whose payload holds `&mut n` and moves that
    /// `&mut` value out of the payload (a copy, a block, a struct, a `match` binder, a callee's
    /// operand, a capture), in its body or in a closure it hands on or calls by name. The hole
    /// variant writes through the copy and reads through the parameter after (R-Loan; unchecked,
    /// frozen-referent; R-loan-received-handle-copy-*). The neighbours only read through the
    /// copy, or write through it in the body and read nothing through the parameter after
    /// (A-loan-received-handle-copy-*). The write, and the read, is spelled as one of the write
    /// forms of decision 7330 over an `&mut Int` (tests/matrices/handle-copy/routes.py
    /// `FORMS`): an assignment, `replace` on a reborrow or on the copy, a callee handed either,
    /// a nested block; a read, a reader handed either, `replace` on a copy of the value. Decision
    /// 7369: the holder is instead a handler's state field `x: &Rc[_] S`, declared `mut` or not,
    /// whose tail clause is the unit (R-loan-state-frozen-field-handle-*, the `fld-` rows).
    /// Decision 7374: that field handed to a writer (itself, a reborrow, a borrow of it or a
    /// copy) with `&*(*self.x).r` live, read after (R-loan-state-handed-writer*; the
    /// `fld-hand-` rows); the neighbours read it first or take none.
    /// Hole 7377: the function's own helper is handed `x` and hands the payload's `&mut` to the
    /// writer, the closure's write two calls down (R-loan-received-closure-handed-callee-callee-
    /// writer), or to the reader (A-loan-received-closure-handed-callee-callee-reader).
    /// Decision 7715: copying the payload's `&mut` out of storage past the handle, and writing
    /// through it there, is W-Type, so every form above is rejected at the copy or the write.
    /// The twin, one draw in three, reborrows it `&*` and reads through the reborrow, and the
    /// writing variants first write the payload's own `v` in place (in the unit's body only: a
    /// closure writing through `x` ends its entry loan, R-Loan).
    fn handle_copy_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s2, hd, name, unit, call0, wr, rd, eff, hop] = [
            "Hc",
            "HcH",
            "handle_copy_write",
            "hc_unit",
            "hc_run",
            "hc_set",
            "hc_get",
            "HcE",
            "hc_hop",
        ]
        .map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s2}: forget {{ r: &mut Int, v: Int }}"));
        self.items
            .push(format!("struct {hd}: forget {{ m: &mut Int }}"));
        let variant = self.rng.below(3);
        let state = self.chance(0.4);
        // A closure writing through the copy holds the entry loan its write ends, so its call
        // is R-Loan whatever follows: the unobserved write is a neighbour only in the body.
        let (runner, route) = match variant {
            _ if state => (0, self.rng.below(6)),
            2 => (0, self.rng.below(5)),
            _ => (self.rng.below(3), self.rng.below(7)),
        };
        let e = if state { "(*self.x).r" } else { "(*x).r" };
        let twin = self.rng.below(3) == 0;
        // The hop helper copies the `&mut` out of its parameter: the twin takes the other routes.
        let route = if twin && route == 6 { 0 } else { route };
        let form = self.rng.below(6);
        let thru = |q: &str| match (variant, form) {
            (1, 0 | 1) => format!("let t = *{q};"),
            (1, 2) => format!("let t = {rd}(&mut *{q});"),
            (1, 3) => format!("let c = *{q}; let o = replace(&mut c, 5);"),
            (1, _) => format!("let t = {rd}({q});"),
            (_, 1) => format!("let o = replace(&mut *{q}, 5);"),
            (_, 2) => format!("{wr}(&mut *{q});"),
            (_, 3) => format!("{{ *{q} = 5; }};"),
            (_, 4) => format!("{wr}({q});"),
            // `replace` takes an `&mut` local, not a field holding one.
            (_, 5) if !q.contains('.') => format!("let o = replace({q}, 5);"),
            _ => format!("*{q} = 5;"),
        };
        let moved = match route {
            0 => format!("let q = {e}; {}", thru("q")),
            1 => format!("let q = {{ {e} }}; {}", thru("q")),
            2 => format!("let h = {hd} {{ m: {e} }}; {}", thru("h.m")),
            3 => format!(
                "match Some<&mut Int>({e}) {{ Some(q) => {{ {} }}, None => () }};",
                thru("q")
            ),
            4 if variant == 1 => format!("let t = {rd}({e});"),
            4 => format!("{wr}({e});"),
            // Never under `state` (`below(6)`): `x` is the function's parameter; the helper
            // writes or reads by `variant`.
            6 => format!("let t = {hop}(x);"),
            _ => format!("let q = {e}; let k = || -> Unit {{ {} }}; k();", thru("q")),
        };
        let moved = match (twin, variant, runner) {
            (false, ..) => moved,
            (true, 1, _) | (true, _, 1 | 2) => format!("let q = &*{e}; let t = *q;"),
            (true, ..) => format!(
                "{} = 5; let q = &*{e}; let t = *q;",
                e.replace(").r", ").v")
            ),
        };
        let ran = match runner {
            0 => moved,
            1 => format!("{call0}(|| -> Unit {{ {moved} }});"),
            _ => format!("let g = || -> Unit {{ {moved} }}; g();"),
        };
        let tail = match variant {
            2 => "0",
            _ if state => "*(*self.x).r",
            _ => "*(*x).r",
        };
        self.items
            .push(format!("fn {call0}(g: fn() -> Unit) -> Unit {{ g() }}"));
        self.items
            .push(format!("fn {wr}(h: &mut Int) -> Unit {{ *h = 5 }}"));
        self.items
            .push(format!("fn {rd}(h: &mut Int) -> Int {{ *h }}"));
        // Decision 7374: the state field handed to a writer (itself, a reborrow, a borrow of it
        // or a copy) while a borrow of where its payload's `&mut` points is live, read after
        // (R-loan-state-handed-writer*); the neighbours read the borrow first or hold none.
        let (ran, tail) = match state && !twin && self.chance(0.3) {
            true => {
                let put = self.fresh("hc_put");
                let (pt, y, arg) = match self.rng.below(4) {
                    0 => ("&Rc[_]", "*y", "self.x"),
                    1 => ("&Rc[_]", "*y", "&*self.x"),
                    2 => ("& &Rc[_]", "**y", "&self.x"),
                    _ => ("&Rc[_]", "*y", "k"),
                };
                self.items
                    .push(format!("fn {put}(y: {pt} {s2}) -> Unit {{ *({y}).r = 5 }}"));
                let copy = if arg == "k" { "let k = self.x; " } else { "" };
                let give = format!("{copy}{put}({arg});");
                match variant {
                    0 => (format!("let s = &*(*self.x).r; {give}"), "*s"),
                    1 => (format!("let s = &*(*self.x).r; let t = *s; {give}"), "t"),
                    _ => (give, "0"),
                }
            }
            false => (ran, tail),
        };
        if route == 6 {
            let through = match variant {
                1 => format!("{rd}((*y).r)"),
                _ => format!("{wr}((*y).r); 0"),
            };
            self.items
                .push(format!("fn {hop}(y: &Rc[_] {s2}) -> Int {{ {through} }}"));
        }
        let call = match state {
            true => {
                let m = if self.chance(0.5) { "mut " } else { "" };
                self.items
                    .push(format!("effect {eff} {{ tail op poke() -> Int; }}"));
                self.items.push(format!(
                    "handler {unit}({m}x: &Rc[_] {s2}) for {eff} {{ tail poke() {{ {ran} {tail} }} }}"
                ));
                format!("with c = {unit}(&b) {{ c.poke() }}")
            }
            false => {
                self.items.push(format!(
                    "fn {unit}(x: &Rc[_] {s2}) -> Int {{ {ran} {tail} }}"
                ));
                format!("{unit}(&b)")
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    let b = rc[a]({s2} {{ r: &mut n, v: 0 }});\n    let v = {call};\n    destroy b;\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Hole 7690: a handler state's or drop glue's field that is itself the `&mut` (`m: &mut
    /// Int`, or `&mut &mut Int`) handed `&mut self.m` to a writer, directly or two calls down,
    /// while a shared borrow of where it points is live; the unit a tail clause with an
    /// exclusive or a `shared` receiver, `finally` or drop glue (the matrix
    /// tests/matrices/behind-self/). The hole variant reads the borrow after (R-Loan;
    /// unchecked, frozen-referent; R-loan-{state,finally,glue}-mut-field-writer*). The
    /// neighbours read it first, or hand the field to a reader (A-loan-state-mut-field-reader).
    fn self_mut_field_write(&mut self, out: &mut Vec<String>) {
        let [name, unit, eff, wr, rd, hop] = [
            "self_mut_field_write",
            "Smf",
            "SmfE",
            "smf_set",
            "smf_get",
            "smf_hop",
        ]
        .map(|n| self.fresh(n));
        let deep = self.chance(0.5);
        let (fty, d, init, arg) = match deep {
            true => ("&mut &mut Int", "***", "let p = &mut n; ", "&mut p"),
            false => ("&mut Int", "**", "", "&mut n"),
        };
        let e = &d[1..];
        self.items
            .push(format!("fn {wr}(m: &mut {fty}) -> Unit {{ {d}m = 5 }}"));
        self.items
            .push(format!("fn {rd}(m: &mut {fty}) -> Int {{ {d}m }}"));
        self.items
            .push(format!("fn {hop}(m: &mut {fty}) -> Unit {{ {wr}(m) }}"));
        let write = match self.chance(0.5) {
            true => format!("{wr}(&mut self.m);"),
            false => format!("{hop}(&mut self.m);"),
        };
        let body = match self.rng.below(3) {
            0 => format!("let s = &{e}self.m; {write} *s"),
            1 => format!("let s = &{e}self.m; let t = *s; {write} t"),
            _ => format!("let s = &{e}self.m; let t = {rd}(&mut self.m); *s -% t"),
        };
        let call = match self.rng.below(4) {
            u @ (0 | 1) => {
                let sh = if u == 1 { " shared" } else { "" };
                self.items
                    .push(format!("effect {eff} {{ tail op poke() -> Int; }}"));
                self.items.push(format!(
                    "handler {unit}(mut m: {fty}) for {eff}{sh} {{ tail poke() {{ {body} }} }}"
                ));
                format!("with c = {unit}({arg}) {{ c.poke() }}")
            }
            2 => {
                self.items
                    .push(format!("effect {eff} {{ tail op poke() -> Int; }}"));
                self.items.push(format!(
                    "handler {unit}(mut m: {fty}) for {eff} {{ tail poke() {{ 0 }} finally {{ let z = {{ {body} }}; }} }}"
                ));
                format!("with c = {unit}({arg}) {{ c.poke() }}")
            }
            _ => {
                self.items.push(format!(
                    "struct {unit}: destruct {{ m: {fty} }} drop {{ let z = {{ {body} }}; }}"
                ));
                format!("{{ let g = {unit} {{ m: {arg} }}; destroy g; 0 }}")
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let n = 0;\n    {init}let v = {call};\n    v\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Design decision 84, the state-lend kernel (docs/research/state-lend-kernel.md, HDHunt's
    /// family D3; the matrix tests/matrices/state-lend/): an op result reborrowing through a
    /// state field's `Box` (`&*self.h` with `h: Box[heap] Int`, a field no clause writes; one
    /// through an `&mut`, family D2, is R-HandOut clause 8's) borrows the instance's state. The
    /// hole variant reads it after the `with`, whose `finally` destroys the box, under a `shared`
    /// receiver too (R-Escape; unchecked, object-liveness), or after another clause `poke()` is
    /// entered, the result read in the body or returned from the `with` (R-Loan at `c.poke()`;
    /// R-Escape; unchecked, receiver-loan). The neighbours, two draws in five, read the result
    /// before `poke()`, or hold `&Int` state, whose result keeps the target's origins past the
    /// `with` and across `poke()`.
    fn state_lend_reborrow(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [name, e, h] = ["state_lend_reborrow", "Sl", "SlH"].map(|n| self.fresh(n));
        let twin = self.rng.below(5) < 2;
        let shared_state = twin && self.chance(0.5);
        // The state's type, the argument, the `finally` destroying an owned box and the
        // handler's and function's capabilities.
        let (fty, arg, finally, hc, ha) = match shared_state {
            true => ("&Int", "&n", "", "", ""),
            false => (
                "Box[heap] Int",
                "new[a] (1)",
                " finally { let z = self.h; destroy[a] z; }",
                "[a: Alloc[heap]]",
                "[a]",
            ),
        };
        let fin = self.chance(0.5);
        let shared = (fin || shared_state) && self.chance(0.3);
        let w = format!("with c = {h}{ha}({arg})");
        let body = match (fin, twin && !shared_state, self.chance(0.5)) {
            (true, false, _) => format!("let p = {w} {{ c.peek() }}; *p"),
            (true, true, _) => format!("{w} {{ let p = c.peek(); *p }}"),
            (false, false, false) => format!("{w} {{ let p = c.peek(); c.poke(); *p }}"),
            (false, false, true) => {
                format!("let p = {w} {{ let p = c.peek(); c.poke(); p }}; *p")
            }
            (false, true, _) => format!("{w} {{ let p = c.peek(); let u = *p; c.poke(); u }}"),
        };
        let sh = if shared { " shared" } else { "" };
        self.items.push(format!(
            "effect {e} {{ tail op peek() -> &Int; tail op poke() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}{hc}(h: {fty}) for {e}{sh} {{ tail peek() {{ &*self.h }} tail poke() {{ () }}{finally} }}"
        ));
        let init = if shared_state { "let n = 0;\n    " } else { "" };
        self.items.push(format!(
            "fn {name}{hc}() -> Int {{\n    {init}let v = {{ {body} }};\n    v\n}}"
        ));
        let call = match shared_state {
            true => format!("{name}()"),
            false => format!("{name}[{al}]()"),
        };
        self.let_val(out, Ty::Int, Val::int(call).calling(true), 0.0);
    }

    /// Decision 8050 (found by proof, decision 8012): in `finally[c]` the own capability stands
    /// for the instance itself, so its op result borrows `self`'s state (R-Loan clauses 3, 6):
    /// a result taken through `c` (`c.peek()`, a callee handed `c`, an inner instance `T[c]`),
    /// held bare, in a struct or in an `Option`, read after `finally` enters another clause of
    /// the instance (`c.bump()`, a callee handed `c`, a closure called by name) is R-Loan at
    /// the entry; unchecked, receiver-loan. `peek` lends `k`, which no clause writes: a result
    /// borrowing what a clause or `finally` writes is R-HandOut clause 8's, and a `finally`
    /// moving a field out is `finally_move_result`'s (decision 15421).
    /// The neighbours, two draws in five, read the result before the entry, or the receiver is
    /// `shared` (Mode).
    fn own_finally_result(&mut self, out: &mut Vec<String>) {
        let [name, e, h, k, t, g, b, kk] = [
            "own_finally_result",
            "Of",
            "OfH",
            "OfK",
            "OfT",
            "of_get",
            "of_bump",
            "of_k",
        ]
        .map(|n| self.fresh(n));
        let sh = if self.chance(0.2) { " shared" } else { "" };
        let enter = match self.rng.below(3) {
            0 => "c.bump();".to_string(),
            1 => {
                self.items
                    .push(format!("fn {b}[r: {e}]() -> Unit {{ r.bump() }}"));
                format!("{b}[c]();")
            }
            _ => format!("let {kk} = || -> Unit {{ c.bump() }}; {kk}();"),
        };
        let (take, read) = match self.rng.below(5) {
            0 => ("let p = c.peek();".to_string(), "*p"),
            1 => {
                self.items
                    .push(format!("fn {g}[r: {e}]() -> &Int {{ r.peek() }}"));
                (format!("let p = {g}[c]();"), "*p")
            }
            2 => {
                self.items.push(format!("struct {k}: forget {{ r: &Int }}"));
                (format!("let p = {k} {{ r: c.peek() }};"), "*p.r")
            }
            3 => (
                "let p = Some<&Int>(c.peek());".to_string(),
                "match p { Some(r) => *r, None => 0 }",
            ),
            _ => {
                self.items
                    .push(format!("effect {e}G {{ tail op go() -> &Int; }}"));
                self.items.push(format!(
                    "handler {t}[r: {e}](mut z: Int) for {e}G {{ tail go() {{ r.peek() }} }}"
                ));
                ("let p = t.go();".to_string(), "*p")
            }
        };
        let inner = take == "let p = t.go();";
        let steps = match self.rng.below(5) < 2 {
            true => format!("{take} let v = {read}; {enter}"),
            false => format!("{take} {enter} let v = {read};"),
        };
        let steps = match inner {
            true => format!("with t = {t}[c](0) {{ {steps} () }};"),
            false => steps,
        };
        self.items.push(format!(
            "effect {e} {{ tail op peek() -> &Int; tail op bump() -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {h}(k: Int, mut n: Int) for {e}{sh} {{ tail peek() {{ &self.k }} tail bump() {{ self.n = self.n +% 1 }} finally[c] {{ {steps} () }} }}"
        ));
        self.items.push(format!(
            "fn {name}() -> Int {{ with c = {h}(1, 0) {{ 0 }} }}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7716 (the handle-kernel hunt's HOLE-1): a `comptime` field loop hands
    /// `&mut y.[f]` to a canonical op while `y` is a shared borrow: of a local struct holding
    /// `&mut n` or an `Int`, of an `Rc`'s payload holding `&mut n` (`&*b`), or the variant
    /// view `comptime match &*x` of an enum holding `&mut n`. A shared borrow of what the op
    /// writes is read after the call (W-Type clause 15 at `&mut y.[f]`; unchecked,
    /// frozen-referent) or before it. The twin, one draw in three, takes `y: &mut T` (`comptime
    /// match &mut *x`), is handed `&mut x` of a local and reads through `x` after.
    fn field_loop_write(&mut self, out: &mut Vec<String>) {
        let twin = self.rng.below(3) == 0;
        let kind = self.rng.below(4);
        let al = match (kind, twin) {
            (2, false) => match self.cap(CapK::Alloc) {
                Some(al) => Some(al),
                None => return,
            },
            _ => None,
        };
        let [eff, pm, pi, s2, s, e2, va, vb, go, name] = [
            "Fl",
            "FlM",
            "FlI",
            "FlS2",
            "FlS",
            "FlE",
            "FlA",
            "FlB",
            "fl_go",
            "field_loop_write",
        ]
        .map(|n| self.fresh(n));
        self.items.push(format!(
            "effect {eff}<Self_> {{ tail op poke(p: &mut Self_) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {pm} for {eff}<&mut Int> {{ tail poke(p: &mut &mut Int) {{ **p = 5 }} }}"
        ));
        self.items.push(format!(
            "handler {pi} for {eff}<Int> {{ tail poke(p: &mut Int) {{ *p = *p +% 1 }} }}"
        ));
        self.items.push(format!("canon {eff}<&mut Int> = {pm};"));
        self.items.push(format!("canon {eff}<Int> = {pi};"));
        self.items
            .push(format!("struct {s2}: forget {{ r: &mut Int }}"));
        self.items.push(format!("struct {s}: forget {{ v: Int }}"));
        self.items
            .push(format!("enum {e2}: forget {{ {va}(&mut Int), {vb} }}"));
        let r = if twin { "&mut " } else { "&" };
        let poke = format!("with h = canon {eff}<f> {{ h.poke(&mut y.[f]) }};");
        self.items.push(match kind {
            3 => format!(
                "fn {go}<T: reflect({eff})>(x: {r}T) -> Unit {{ comptime match {r}*x {{ [v](y) => {{ comptime for f in v.fields() {{ {poke} }}; () }} }} }}"
            ),
            _ => format!(
                "fn {go}<T: reflect struct({eff})>(y: {r}T) -> Unit {{ comptime for f in fields<T>() {{ {poke} }}; }}"
            ),
        });
        // (setup, the call, the read of `s` and the teardown, as `(after, before)`).
        let after = self.chance(0.5);
        let order = |call: String, read: &str, close: &str| match after {
            true => format!("{call} let k = {read};{close} k"),
            false => format!("let k = {read}; {call}{close} k"),
        };
        let body = match (kind, twin) {
            (1, true) => format!("let x = {s} {{ v: 1 }}; {go}<{s}>(&mut x); x.v"),
            (1, false) => format!(
                "let x = {s} {{ v: 1 }}; let y = &x; let s = &x.v; {}",
                order(format!("{go}<{s}>(y);"), "*s", "")
            ),
            (3, true) => format!(
                "let n = 0; let x = {va}(&mut n); {go}<{e2}>(&mut x); match &x {{ {va}(r) => **r, {vb} => 0 }}"
            ),
            (3, false) => format!(
                "let n = 0; let z = 0; let x = {va}(&mut n); let s = match &x {{ {va}(r) => &**r, {vb} => &z }}; {}",
                order(format!("{go}<{e2}>(&x);"), "*s", "")
            ),
            (2, false) => format!(
                "let n = 0; let b = rc[a]({s2} {{ r: &mut n }}); let s = &*(*b).r; {}",
                order(format!("{go}<{s2}>(&*b);"), "*s", " destroy b;")
            ),
            (_, true) => {
                format!("let n = 0; let x = {s2} {{ r: &mut n }}; {go}<{s2}>(&mut x); *x.r")
            }
            (_, false) => format!(
                "let n = 0; let x = {s2} {{ r: &mut n }}; let y = &x; let s = &*x.r; {}",
                order(format!("{go}<{s2}>(y);"), "*s", "")
            ),
        };
        let (caps, args) = match &al {
            Some(al) => ("[a: Alloc]", format!("[{al}]")),
            None => ("", String::new()),
        };
        self.items
            .push(format!("fn {name}{caps}() -> Int {{\n    {body}\n}}"));
        let call = Val::int(format!("{name}{args}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 11010 (mutant 15039 of seed 1 on round r10927's merge): a variant view `match
    /// &x { [v](p) => … }` or `comptime match &x { [v](p) => … }` takes `x`'s shared loan, which
    /// `p` holds as a payload binder holds its `match`'s (R-Loan clause 14). Of an `&mut`
    /// parameter's referent, a struct local's field or a handler's state, of a `copy` enum or
    /// struct, written inside the field loop before `&p.[f]` (assigned whole, an enum; assigned,
    /// a field assigned or `replace`d, a struct, which holds no variant node): R-Loan; unchecked,
    /// frozen-referent (the base took no loan and accepted them). The twin, two draws in five,
    /// writes after the field loop, past the view's last use: accepted, quiet.
    fn variant_view_loan(&mut self, out: &mut Vec<String>) {
        let [name, ty, va, vb, w, eff, h, hv] = [
            "variant_view_loan",
            "VvT",
            "VvA",
            "VvB",
            "VvW",
            "VvG",
            "VvH",
            "vv_h",
        ]
        .map(|n| self.fresh(n));
        let twin = self.rng.below(5) < 2;
        let strukt = self.chance(0.5);
        let (init, val) = match strukt {
            true => {
                self.items
                    .push(format!("struct {ty}: forget copy {{ a: Int, b: Int }}"));
                (
                    format!("{ty} {{ a: 1, b: 7 }}"),
                    format!("{ty} {{ a: 3, b: 4 }}"),
                )
            }
            false => {
                self.items
                    .push(format!("enum {ty}: forget copy {{ {va}(Int), {vb}(Int) }}"));
                (format!("{vb}(7)"), format!("{va}(3)"))
            }
        };
        let route = self.rng.below(3);
        let place = ["*x", "w.e", "self.s"][route];
        let write = match (strukt, self.rng.below(3)) {
            (true, 1) => format!("({place}).b = 9;"),
            (true, 2) => format!("let o = replace(&mut {place}, {val});"),
            _ => format!("{place} = {val};"),
        };
        let (inner, after) = match twin {
            true => ("let r = &p.[f]; n = n +% 1".to_string(), write),
            false => (format!("{write} let r = &p.[f]; n = n +% 1"), String::new()),
        };
        let arm = format!("{{ comptime for f in v.fields() {{ {inner} }}; {after} }}");
        let view = match self.chance(0.5) {
            true => format!(
                "comptime for v in variants<{ty}>() {{ match &{place} {{ [v](p) => {arm}, _ => () }} }};"
            ),
            false => format!("comptime match &{place} {{ [v](p) => {arm}, }};"),
        };
        let call = match route {
            0 => {
                self.items.push(format!(
                    "fn {name}(x: &mut {ty}) -> Int {{\n    let n = 0; {view} n\n}}"
                ));
                format!("{{ let e = {init}; {name}(&mut e) }}")
            }
            1 => {
                self.items.push(format!("struct {w}: forget {{ e: {ty} }}"));
                self.items.push(format!(
                    "fn {name}() -> Int {{\n    let w = {w} {{ e: {init} }}; let n = 0; {view} n\n}}"
                ));
                format!("{name}()")
            }
            _ => {
                self.items
                    .push(format!("effect {eff} {{ tail op get() -> Int; }}"));
                self.items.push(format!(
                    "handler {h}(mut s: {ty}) for {eff} {{ tail get() {{ let n = 0; {view} n }} }}"
                ));
                format!("{{ with {hv} = {h}({init}) {{ {hv}.get() }} }}")
            }
        };
        self.let_val(out, Ty::Int, Val::int(call).calling(true), 0.0);
    }

    /// Decision 9730 (mutant 39987 of seed 1 on round r9200's merge): a field binder spelled like
    /// a type parameter in scope, the one it ranges over or the second one, captures the types
    /// written outside its body that name that parameter: a borrow of a field stored into the
    /// outer `&T` local (`assign`), the whole `*x` handed as the field (`annot`) or put in each
    /// field of a reflected literal `T { [T]: *x }` (`lit`), the other parameter's `u: &U` handed
    /// to the field's handler (`other`), or the field read correctly (`plain`, refused without a
    /// run that goes wrong). W-Name clause 5 at the binder; unchecked, all but `plain` end
    /// ill-formed (`.[g]` of an `Int`, or `+%` of a struct).
    fn field_binder_capture(&mut self, out: &mut Vec<String>) {
        let [eff, hi, hd, s, go, name] = [
            "Fbc",
            "FbcI",
            "FbcD",
            "FbcS",
            "fbc_go",
            "field_binder_capture",
        ]
        .map(|n| self.fresh(n));
        self.items.push(format!(
            "effect {eff}<Self_> {{ tail op val(x: &Self_) -> Int; }}"
        ));
        self.items.push(format!(
            "handler {hi} for {eff}<Int> {{ tail val(x: &Int) {{ *x +% 1 }} }}"
        ));
        self.items.push(format!(
            "handler {hd}<T: reflect struct({eff})> for {eff}<T> {{ tail val(x: &T) {{ let n = 0; comptime for g in fields<T>() {{ let k = with h = canon {eff}<g> {{ h.val(&x.[g]) }}; n = n +% k }}; n }} }}"
        ));
        self.items
            .push(format!("struct {s}: forget copy {{ a: Int, b: Int }}"));
        self.items.push(format!("canon {eff}<Int> = {hi};"));
        self.items.push(format!("canon {eff}<{s}> = {hd}<{s}>;"));
        let bound = format!("copy reflect struct({eff}) canon({eff})");
        let sum =
            |of: &str| format!("let k = with h = canon {eff}<T> {{ h.val({of}) }}; n = n +% k");
        let body = match self.rng.below(5) {
            0 => format!(
                "let y: &T = x; comptime for T in fields<T>() {{ y = &y.[T] }}; with h = canon {eff}<T> {{ h.val(y) }}"
            ),
            1 => format!(
                "let n = 0; comptime for T in fields<T>() {{ let z: &T = x; {} }}; n",
                sum("z")
            ),
            2 => format!("let w: T = T {{ [T]: *x }}; with h = canon {eff}<T> {{ h.val(&w) }}"),
            3 => format!(
                "let n = 0; comptime for U in fields<T>() {{ let k = with h = canon {eff}<U> {{ h.val(u) }}; n = n +% k }}; n"
            ),
            _ => format!(
                "let n = 0; comptime for T in fields<T>() {{ {} }}; n",
                sum("&x.[T]")
            ),
        };
        self.items.push(format!(
            "fn {go}<T: {bound}, U: {bound}>(x: &T, u: &U) -> Int {{ {body} }}"
        ));
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let v = {s} {{ a: 1, b: 2 }};\n    {go}<{s}, {s}>(&v, &v)\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7765 (decision 7750, W-Type clause 21): `OcP { b: Box[heap] OcN, v: Int }` in
    /// shared-reached storage, an `Rc`'s payload or a `shared` receiver's state, its box `b`
    /// replaced and the old one destroyed while `s = &….b.k` borrows into it, `*s` read after:
    /// directly, through a second copy (`rc_clone`), by a closure called by name, by a callee
    /// handed `&Rc`, or by the receiver's `swap` clause after its `peek` clause handed the
    /// borrow out (W-Type clause 21; unchecked, object-liveness: the matrix
    /// tests/matrices/owned-cell/). The twin, one draw in three, replaces the `Int` field `v`
    /// under `s = &….v`, or writes `b.k` in place, in the same forms (owning no storage, both
    /// stay in place).
    fn owned_cell_replace(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        let [n, p, e, h, wr, name] =
            ["OcN", "OcP", "OcE", "OcH", "oc_wr", "owned_cell_replace"].map(|n| self.fresh(n));
        let twin = match self.rng.below(3) {
            0 => Some(self.chance(0.5)),
            _ => None,
        };
        self.items.push(format!("struct {n}: forget {{ k: Int }}"));
        self.items
            .push(format!("struct {p}: forget {{ b: Box[heap] {n}, v: Int }}"));
        let bor = if twin == Some(true) { "v" } else { "b.k" };
        let write = |x: &str| match twin {
            None => {
                format!("let old = replace(&mut {x}.b, new[a] {n} {{ k: 2 }}); destroy[f] old;")
            }
            Some(true) => format!("let old = replace(&mut {x}.v, 2);"),
            Some(false) => format!("{x}.b.k = 5;"),
        };
        // Only the hole's write allocates and frees.
        let wcaps = if twin.is_none() {
            "[a: Alloc[heap], f: Free[heap]]"
        } else {
            ""
        };
        let wargs = if twin.is_none() { "[a, f]" } else { "" };
        let init = format!("{p} {{ b: new[a] {n} {{ k: 1 }}, v: 0 }}");
        let body = match self.rng.below(5) {
            4 => {
                let hcaps = if twin.is_none() {
                    "[a: Alloc[heap], f: Free[heap]]"
                } else {
                    "[f: Free[heap]]"
                };
                let hargs = if twin.is_none() { "[a, f]" } else { "[f]" };
                self.items.push(format!(
                    "effect {e} {{ tail op peek() -> &Int; tail op swap() -> Unit; }}"
                ));
                self.items.push(format!(
                    "handler {h}{hcaps}(mut q: {p}) for {e} shared {{ tail peek() {{ &self.q.{bor} }} tail swap() {{ {} }} finally {{ let q = self.q; destroy[f] q; }} }}",
                    write("self.q")
                ));
                format!("with h = {h}{hargs}({init}) {{ let s = h.peek(); h.swap(); *s }}")
            }
            form => {
                let (copy, w, close) = match form {
                    0 => (String::new(), write("(*x)"), ""),
                    1 => (
                        "let y = rc_clone(&x); ".to_string(),
                        write("(*y)"),
                        " destroy y;",
                    ),
                    2 => (
                        String::new(),
                        format!("let g = || -> Unit {{ {} }}; g();", write("(*x)")),
                        "",
                    ),
                    _ => {
                        self.items.push(format!(
                            "fn {wr}{wcaps}(h: &Rc[heap] {p}) -> Unit {{ {} }}",
                            write("(**h)")
                        ));
                        (String::new(), format!("{wr}{wargs}(&x);"), "")
                    }
                };
                format!(
                    "let x = rc[a]({init}); {copy}let s = &(*x).{bor}; {w} let r = *s;{close} destroy x; r"
                )
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc[heap], f: Free[heap]]() -> Int {{\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}[{al}, {fr}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7820 (design decision 85, R-Loan clause 24): `s = &(*H).k` borrows into the
    /// payload of an `Rc` or `Arc` held at `H` (a local, a struct field, a `Box` payload, the
    /// target of an `&mut` parameter, an exclusive receiver's state field in a clause), and `H`
    /// is replaced (`replace`, a callee handed `&mut H`, a closure called by name, one pass of a
    /// `loop`) and the old handle destroyed before `*s` is read: R-Loan at the read; unchecked,
    /// object-liveness (the matrix tests/matrices/rc-holder/). The twin, one draw in three,
    /// borrows through a clone kept beside the holder (`let d = rc_clone(&H); s = &(*d).k`),
    /// which no write of `H` ends: accepted, quiet.
    fn rc_holder_replace(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        let [n, st, e, h, tk, mt, name] = [
            "RhN",
            "RhS",
            "RhE",
            "RhH",
            "rh_take",
            "rh_mut",
            "rc_holder_replace",
        ]
        .map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        let kind = if self.chance(0.5) { "rc" } else { "arc" };
        let ht = format!("{}[heap] {n}", if kind == "rc" { "Rc" } else { "Arc" });
        let new = |v: u32| format!("{kind}[a]({n} {{ k: {v} }})");
        self.items.push(format!("struct {n}: forget {{ k: Int }}"));
        let write = match self.rng.below(4) {
            0 => "let old = replace(&mut @W, @NEW);".to_string(),
            1 => {
                self.items.push(format!(
                    "fn {tk}[a: Alloc[heap]](m: &mut {ht}) -> {ht} {{ replace(m, {}) }}",
                    new(7)
                ));
                format!("let old = {tk}[a](&mut @W);")
            }
            2 => format!("let g = || -> {ht} {{ replace(&mut @W, @NEW) }}; let old = g();"),
            _ => "let old = @NEW; let i = 0; loop { if i >= 1 { break } else { old = replace(&mut @W, old); i = i +% 1 } };".to_string(),
        };
        // The borrow, the write, the read, through holder `w`.
        let unit = |w: &str| {
            let wr = write.replace("@W", w).replace("@NEW", &new(7));
            match twin {
                false => format!("let s = &(*{w}).k; {wr} destroy[f] old; let r = *s;"),
                true => format!(
                    "let d = {kind}_clone(&{w}); let s = &(*d).k; {wr} destroy[f] old; let r = *s; destroy[f] d;"
                ),
            }
        };
        let body = match self.rng.below(5) {
            0 => format!("let c = {}; {} destroy[f] c; r", new(1), unit("c")),
            1 => {
                self.items
                    .push(format!("struct {st}: destruct {{ h: {ht}, g: Int }}"));
                let x = format!("let x = {st} {{ h: {}, g: 0 }};", new(1));
                format!("{x} {} destroy[f] x; r", unit("x.h"))
            }
            2 => format!(
                "let b = new[a] ({}); {} destroy[f] b; r",
                new(1),
                unit("*b")
            ),
            3 => {
                self.items.push(format!(
                    "fn {mt}[a: Alloc[heap], f: Free[heap]](m: &mut {ht}) -> Int {{ {} r }}",
                    unit("*m")
                ));
                format!(
                    "let c = {}; let r = {mt}[a, f](&mut c); destroy[f] c; r",
                    new(1)
                )
            }
            _ => {
                self.items
                    .push(format!("effect {e} {{ tail op go() -> Int; }}"));
                self.items.push(format!(
                    "handler {h}[a: Alloc[heap], f: Free[heap]](mut q: {ht}) for {e} {{ tail go() {{ {} r }} finally {{ let x = self.q; destroy[f] x; }} }}",
                    unit("self.q")
                ));
                format!("with h = {h}[a, f]({}) {{ h.go() }}", new(1))
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc[heap], f: Free[heap]]() -> Int {{\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}[{al}, {fr}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Design decision 86 (decision 7940, R-Loan clause 14): a copy `q` of an `&mut` `R` (a
    /// local's, a function's parameter, an exclusive handler's state field in a clause), made by
    /// a `let`, a struct literal's field, a `copy` struct copied, `id<&mut Int>` or a callee
    /// returning it in a struct, is observed through: borrowed `s = &*q`, or, one draw in two,
    /// `s = a.peek()` of a `shared` instance `a` built on `&*q` (decision 7810's route; its
    /// state holds `&Int`, an `&mut` there being R-HandOut clause 8's when lent); `R` is
    /// written (directly, by a callee, by a closure called by name, or by the clause of an
    /// outer instance built on `R` before the copy) and `*s` read after: R-Loan; unchecked,
    /// frozen-referent (the matrix tests/matrices/mut-copy/; the base accepted the op result
    /// on a parameter or state field and the outer instance's write). The twin, one draw in
    /// three, reads `*s` before the write: accepted, quiet, but under the outer instance, whose
    /// loan the copy of `R` ends while `y` lives (R-Loan; Rust refuses the same).
    fn mut_copy_reborrow(&mut self, out: &mut Vec<String>) {
        let [w, c, idf, wrap, set, e, h, f, pk, hs, ey, hy, name] = [
            "McW",
            "McC",
            "mc_id",
            "mc_wrap",
            "mc_set",
            "McE",
            "McH",
            "mc_f",
            "McPk",
            "McHS",
            "McY",
            "McHY",
            "mut_copy_reborrow",
        ]
        .map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        let src = self.rng.below(3);
        let r = if src == 2 { "self.r" } else { "r" };
        let copy = match self.rng.below(5) {
            0 => format!("let q = {r};"),
            1 => {
                self.items
                    .push(format!("struct {w}: forget {{ m: &mut Int }}"));
                format!("let k0 = {w} {{ m: {r} }}; let q = k0.m;")
            }
            2 => {
                self.items
                    .push(format!("struct {c}: forget copy {{ m: &mut Int }}"));
                format!("let k0 = {c} {{ m: {r} }}; let k1 = k0; let q = k1.m;")
            }
            3 => {
                self.items.push(format!("fn {idf}<U>(x: U) -> U {{ x }}"));
                format!("let q = {idf}<&mut Int>({r});")
            }
            _ => {
                self.items
                    .push(format!("struct {w}: forget {{ m: &mut Int }}"));
                self.items.push(format!(
                    "fn {wrap}(x: &mut Int) -> {w} {{ {w} {{ m: x }} }}"
                ));
                format!("let k0 = {wrap}({r}); let q = k0.m;")
            }
        };
        // A closure in a clause would name `self`: the state field's writer is direct, a call or
        // the outer instance.
        let kind = match (src, self.rng.below(4)) {
            (2, 2) => 3,
            (_, k) => k,
        };
        let write = match kind {
            0 => format!("*{r} = 5;"),
            1 => {
                self.items
                    .push(format!("fn {set}(x: &mut Int) -> Unit {{ *x = 5 }}"));
                format!("{set}({r});")
            }
            2 => format!("let g = || -> Unit {{ *{r} = 5 }}; g();"),
            _ => {
                self.items
                    .push(format!("effect {ey} {{ linear op wait() -> Unit; }}"));
                self.items.push(format!(
                    "handler {hy}(mut q: &mut Int) for {ey} {{ linear wait() cont k {{ \
                     *self.q = 5; resume k(()) }} }}"
                ));
                "y.wait();".to_string()
            }
        };
        let (open, close) = match self.rng.below(2) {
            0 => ("let s = &*q;".to_string(), ""),
            _ => {
                self.items
                    .push(format!("effect {pk} {{ tail op peek() -> &Int; }}"));
                self.items.push(format!(
                    "handler {hs}(h: &Int) for {pk} shared {{ tail peek() {{ &*self.h }} }}"
                ));
                (format!("with a = {hs}(&*q) {{ let s = a.peek();"), "}")
            }
        };
        let core = match twin {
            false => format!("{open} {write} let v = *s; v {close}"),
            true => format!("{open} let v = *s; {write} v {close}"),
        };
        let body = match kind {
            3 => format!("with y = {hy}({r}) {{ {copy} {core} }}"),
            _ => format!("{copy} {core}"),
        };
        let main = match src {
            0 => format!("let n = 1; let r = &mut n; {body}"),
            1 => {
                self.items
                    .push(format!("fn {f}(r: &mut Int) -> Int {{ {body} }}"));
                format!("let n = 1; {f}(&mut n)")
            }
            _ => {
                self.items
                    .push(format!("effect {e} {{ tail op run() -> Int; }}"));
                self.items.push(format!(
                    "handler {h}(mut r: &mut Int) for {e} {{ tail run() {{ {body} }} }}"
                ));
                format!("let n = 1; with q0 = {h}(&mut n) {{ q0.run() }}")
            }
        };
        self.items
            .push(format!("fn {name}() -> Int {{\n    {main}\n}}"));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 9080 (R-Loan clause 25): a handler's state holds an exclusive loan of `t0`, the
    /// place holding the `&mut` to `n` (`&mut t0` handed to the constructor, or in a struct made
    /// in the `with` or before it and moved in; `t0` a local `&mut` or a struct's field), the
    /// body borrows `n` through `t0` (`s = &*t0`), performs the op whose clause writes `n` through
    /// the state, and reads `*s`: R-Loan; unchecked, frozen-referent (the base kept `s`, taken
    /// through the `&mut` held in `t0`, as the state's own). The twin, one draw in three, reads
    /// `*s` before the perform: accepted, quiet.
    fn state_slot_loan(&mut self, out: &mut Vec<String>) {
        let [e, h, w, sv, name] =
            ["SsE", "SsH", "SsW", "SsS", "state_slot_loan"].map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        // `t0`'s form: `slot` is the place holding the `&mut`, `def` binds it.
        let (def, slot) = match self.rng.below(2) {
            0 => ("let t0 = &mut n;".to_string(), "t0"),
            _ => {
                self.items
                    .push(format!("struct {sv}: forget {{ r: &mut Int }}"));
                (format!("let t0 = {sv} {{ r: &mut n }};"), "t0.r")
            }
        };
        let (field, ty, inst, pre) = match self.rng.below(3) {
            0 => (
                "self.h",
                "&mut &mut Int".to_string(),
                format!("{h}(&mut {slot})"),
                String::new(),
            ),
            k => {
                self.items
                    .push(format!("struct {w}: forget {{ m: &mut &mut Int }}"));
                let lit = format!("{w} {{ m: &mut {slot} }}");
                match k {
                    1 => ("self.h.m", w.clone(), format!("{h}({lit})"), String::new()),
                    _ => (
                        "self.h.m",
                        w.clone(),
                        format!("{h}(t1)"),
                        format!("let t1 = {lit};"),
                    ),
                }
            }
        };
        self.items
            .push(format!("effect {e} {{ tail op wr() -> Unit; }}"));
        self.items.push(format!(
            "handler {h}(mut h: {ty}) for {e} {{ tail wr() {{ **{field} = 22; () }} }}"
        ));
        let core = match twin {
            false => "w.wr(); *s",
            true => "let v = *s; w.wr(); v",
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let n = 1; {def} {pre} with w = {inst} {{ let s = &*{slot}; {core} }}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 16892 (R-Loan clause 32): one value holds `&mut t0`, `t0` a place holding an
    /// `&mut` (a local's or a struct's field), beside a borrow taken through that `&mut`, and is
    /// handed to a function, bare or in another struct, that writes through the first and reads the
    /// second: R-Loan where the value is made, or the second is stored into it, by this code or
    /// by a callee handed the slot and the borrow in one struct (decision 16896); unchecked,
    /// frozen-referent. The twin, one draw in three, borrows through another `&mut`, or hands on
    /// the first alone and borrows after: accepted, quiet.
    fn value_holds_both(&mut self, out: &mut Vec<String>) {
        let [h, k, j, l, f, fill, name] = [
            "VbH",
            "VbK",
            "VbJ",
            "VbL",
            "vb_take",
            "vb_fill",
            "value_holds_both",
        ]
        .map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        self.items
            .push(format!("struct {h}: forget {{ a: &mut Int, b: &mut Int }}"));
        self.items.push(format!(
            "struct {k}: forget {{ z: &mut &mut Int, w: &Int }}"
        ));
        let (def, slot, other) = match self.rng.below(2) {
            0 => ("let t0 = &mut n; let t1 = &mut m;".to_string(), "t0", "t1"),
            _ => (
                format!("let t = {h} {{ a: &mut n, b: &mut m }};"),
                "t.a",
                "t.b",
            ),
        };
        let nested = self.rng.below(2) == 0;
        let (ty, at) = match nested {
            true => {
                self.items
                    .push(format!("struct {j}: forget {{ k: {k}, n: Int }}"));
                (&j, "v.k")
            }
            false => (&k, "v"),
        };
        self.items.push(format!(
            "fn {f}(v: {ty}) -> Int {{ **{at}.z = 22; *{at}.w }}"
        ));
        let hand = |v: String| match nested {
            true => format!("{f}({j} {{ k: {v}, n: 0 }})"),
            false => format!("{f}({v})"),
        };
        let through = if twin { other } else { slot };
        let main = match self.rng.below(4) {
            0 => hand(format!("{k} {{ z: &mut {slot}, w: &*{through} }}")),
            2 => {
                self.items
                    .push(format!("struct {l}: forget {{ o: &mut &Int, w: &Int }}"));
                self.items
                    .push(format!("fn {fill}(v: {l}) -> Unit {{ *v.o = v.w }}"));
                let v = hand("k0".to_string());
                format!(
                    "let k0 = {k} {{ z: &mut {slot}, w: &c }}; {fill}({l} {{ o: &mut k0.w, w: &*{through} }}); {v}"
                )
            }
            1 => {
                let v = hand(format!("{k} {{ z: z, w: &*{through} }}"));
                format!("let z = &mut {slot}; {v}")
            }
            _ if twin => format!(
                "let r = {}; let s = &*{slot}; r +% *s",
                hand(format!("{k} {{ z: &mut {slot}, w: &c }}"))
            ),
            _ => {
                let v = hand("k0".to_string());
                format!("let k0 = {k} {{ z: &mut {slot}, w: &c }}; k0.w = &*{slot}; {v}")
            }
        };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let n = 1; let m = 2; let c = 3; {def} {main}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 17040 (R-Footprint clause 11): under its lock, code writes through the `&mut` a
    /// mutex's payload holds, past a shared borrow taken through it that is read after: in the
    /// body, in a function it calls, in one lent the mutex, or in a callback a function runs
    /// unseen: R-Loan at the read; unchecked, frozen-referent. The twins, one draw
    /// in three, read there or write what the payload holds beside it: accepted, quiet.
    fn lock_writes_past(&mut self, out: &mut Vec<String>) {
        let Some(lk) = self.root_cap(CapK::Lock) else {
            return;
        };
        let [t, h, f, name] = ["LwT", "lw_h", "lw_f", "lock_writes_past"].map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        let does = match (twin, self.rng.below(2)) {
            (false, _) => "**(*t).z = 22",
            (true, 0) => "let k = **(*t).z; ()",
            (true, _) => "(*t).n = 3",
        };
        let body = format!("|t: &mut {t}| -> Unit {{ {does} }}");
        self.items
            .push(format!("struct {t}: forget {{ z: &mut &mut Int, n: Int }}"));
        // A callback not seen counts as a writer, so it has no twin.
        let (code, go) = match self.rng.below(if twin { 3 } else { 4 }) {
            0 => (None, format!("l.with_lock(&m, {body})")),
            1 => (
                Some(format!("fn {h}(t: &mut {t}) -> Unit {{ {does} }}")),
                format!("l.with_lock(&m, |t: &mut {t}| -> Unit {{ {h}(t) }})"),
            ),
            2 => (
                Some(format!(
                    "fn {f}[l: Lock](m: &Mutex[{t}]) -> Unit {{ l.with_lock(m, {body}) }}"
                )),
                format!("{f}[l](&m)"),
            ),
            _ => (
                Some(format!(
                    "fn {f}[l: Lock](m: &Mutex[{t}], g: fn(&mut {t}) -> Unit) -> Unit {{ l.with_lock(m, g) }}"
                )),
                format!("{f}[l](&m, {body})"),
            ),
        };
        self.items.extend(code);
        self.items.push(format!(
            "fn {name}[l: Lock]() -> Int {{ let x = 1; let w = &mut x; let m = mutex({t} {{ z: &mut w, n: 0 }}); let p = &*w; {go}; let v = *p; destroy m; v }}"
        ));
        let call = Val::int(format!("{name}[{lk}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 17043 (R-Store clause 18): under its lock, code stores a borrow of `n` that the
    /// payload holds in the caller's `r` that it also points to, where the payload is an `&mut` or
    /// the mutex an `Rc`'s, handed to a callee; then `n` is written and `r` read: R-Loan;
    /// unchecked, frozen-referent. The twin, one draw in three, only reads there: accepted, quiet.
    fn lock_stores_past(&mut self, out: &mut Vec<String>) {
        let (Some(lk), Some(al)) = (self.root_cap(CapK::Lock), self.root_cap(CapK::Alloc)) else {
            return;
        };
        let [g, f, name] = ["LsG", "ls_f", "lock_stores_past"].map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        self.items
            .push(format!("struct {g}: forget {{ a: &mut &Int, b: &Int }}"));
        let run = |t: &str, h: &str| {
            let does = match twin {
                true => format!("let k = *({h}).b; ()"),
                false => format!("*({h}).a = ({h}).b"),
            };
            format!("|h: &mut {t}| -> Unit {{ {does} }}")
        };
        let val = format!("{g} {{ a: &mut r, b: &n }}");
        let to_mut = format!("&mut {g}");
        // A callee that locks what it is handed counts as one that stores: no twin.
        let go = match self.rng.below(if twin { 2 } else { 4 }) {
            0 => format!(
                "let g = {val}; let k = mutex(&mut g); l.with_lock(&k, {}); destroy k",
                run(&to_mut, "**h")
            ),
            1 => format!(
                "let k = rc[al](mutex({val})); l.with_lock(&*k, {}); destroy[al] k",
                run(&g, "*h")
            ),
            2 => {
                self.items.push(format!(
                    "fn {f}[l: Lock](m: &Mutex[{g}]) -> Unit {{ l.with_lock(m, {}) }}",
                    run(&g, "*h")
                ));
                format!("let k = rc[al](mutex({val})); {f}[l](&*k); destroy[al] k")
            }
            _ => {
                self.items.push(format!(
                    "fn {f}[l: Lock](m: &Mutex[{to_mut}]) -> Unit {{ l.with_lock(m, {}) }}",
                    run(&to_mut, "**h")
                ));
                format!("let g = {val}; let k = rc[al](mutex(&mut g)); {f}[l](&*k); destroy[al] k")
            }
        };
        self.items.push(format!(
            "fn {name}[l: Lock, al: Alloc]() -> Int {{ let n = 1; let c = 3; let r = &c; {{ {go} }}; n = 22; *r }}"
        ));
        let call = Val::int(format!("{name}[{lk}, {al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 17072 (R-Footprint clause 12): a function lends the place that holds its `&mut`
    /// (the parameter, a name for it, an `&mut` read out of it, a name for that place lent once
    /// more) to one that writes through it, past a shared borrow its caller keeps: R-Loan;
    /// unchecked, frozen-referent. The twin, one draw in three, lends it to one that reads:
    /// accepted, quiet.
    fn lent_past_name(&mut self, out: &mut Vec<String>) {
        let [s, w, f, name] = ["LpS", "lp_w", "lp_f", "lent_past_name"].map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        let whole = self.rng.below(2) == 0;
        self.items
            .push(format!("struct {s}: forget {{ r: &mut Int, n: Int }}"));
        let (ty, at) = match whole {
            true => (format!("&mut {s}"), "*(**m).r"),
            false => ("&mut Int".to_string(), "**m"),
        };
        let does = match twin {
            true => format!("let k = {at}; ()"),
            false => format!("{at} = 22"),
        };
        self.items
            .push(format!("fn {w}(m: &mut {ty}) -> Unit {{ {does} }}"));
        let (first, held) = match (whole, self.rng.below(2)) {
            (true, 0) => ("", "x"),
            (true, _) => ("let q = x; ", "q"),
            (false, 0) => ("let q = (*x).r; ", "q"),
            (false, _) => ("let q = &mut *(*x).r; ", "q"),
        };
        let lend = match self.rng.below(3) {
            0 => format!("{w}(&mut {held})"),
            1 => format!("let m = &mut {held}; {w}(&mut *m)"),
            _ => format!("let g = || -> Unit {{ {w}(&mut {held}) }}; g()"),
        };
        self.items
            .push(format!("fn {f}(x: &mut {s}) -> Unit {{ {first}{lend} }}"));
        self.items.push(format!(
            "fn {name}() -> Int {{ let c = 3; let b = {s} {{ r: &mut c, n: 0 }}; let p = &*b.r; {f}(&mut b); *p }}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 17042 (R-Store clause 19): a generic callee hands back a value it moved or copied
    /// out of the storage it was lent, which holds what that held: `c` written while it is read is
    /// R-Loan; unchecked, frozen-referent. The twin, one draw in two, gives that storage, which the
    /// value borrows nothing of, another value: accepted, quiet.
    fn value_comes_out(&mut self, out: &mut Vec<String>) {
        let [f, name] = ["vo_f", "value_comes_out"].map(|n| self.fresh(n));
        let (def, go) = match self.rng.below(3) {
            0 => (
                "<T>(o: &mut T, v: T) -> T { replace(o, v) }",
                "(&mut r, &k)",
            ),
            1 => ("<T: copy>(o: &T) -> T { *o }", "(&r)"),
            _ => (
                "<T: copy>(o: &mut T, v: T) -> T { let w = *o; *o = v; w }",
                "(&mut r, &k)",
            ),
        };
        let then = ["c = 22", "r = &k"][self.rng.below(2)];
        self.items.push(format!("fn {f}{def}"));
        self.items.push(format!(
            "fn {name}() -> Int {{ let k = 1; let c = 3; let r = &c; let was = {f}<&Int>{go}; {then}; *was }}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Drop glue stores to a field it moved out before a loop, inside it (W-ExplicitDrop, decision
    /// 16982). The twins: glue that still has the field and destroys it first each time, a loop
    /// left at its first store, and a store after the loop.
    fn glue_refill_loop(&mut self, out: &mut Vec<String>) {
        let [s, q, name] = ["GrS", "GrQ", "glue_refill_loop"].map(|n| self.fresh(n));
        let new = format!("self.a = {s} {{ k: i }}");
        let gone = "let x = self.a; destroy x;";
        let body = match self.rng.below(6) {
            0 | 1 => format!("{gone} for i in 0..self.n {{ {new} }}"),
            2 => format!("{gone} for i in 0..self.n {{ if i < 5 {{ {new} }} else {{ () }} }}"),
            3 => format!("for i in 0..self.n {{ {gone} {new} }}"),
            4 => format!("{gone} for i in 0..self.n {{ {new}; break }}"),
            _ => format!("{gone} let i = 7; {new}"),
        };
        self.items.push(format!(
            "struct {s}: destruct {{ k: Int }} drop {{ event(\"s\") }}"
        ));
        self.items.push(format!(
            "struct {q}: destruct {{ a: {s}, n: Int }} drop {{ {body} }}"
        ));
        self.items.push(format!(
            "fn {name}() -> Int {{ let q = {q} {{ a: {s} {{ k: 0 }}, n: 2 }}; destroy q; 1 }}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 16975, 16976 and 16984 (R-Store clauses 4, 18): a callee stores a borrow of `n`
    /// in the caller's `r`: out of an element of a range it is handed, into an element of a range
    /// behind an `&mut`, out of one field of an array's element into what another points to, out of
    /// what one element leads to into what another does, or, handed a field by drop glue, past that
    /// field; then `n` is written
    /// and `r` read: R-Loan at the write, or R-Store in the glue; unchecked, frozen-referent. The
    /// twin, one draw in three, has a callee that only reads the same parts: accepted, quiet.
    fn callee_tells(&mut self, out: &mut Vec<String>) {
        let [p, d, f, name] = ["CtP", "CtD", "ct_f", "callee_tells"].map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        let (store, body) = match self.rng.below(5) {
            3 => {
                self.items
                    .push(format!("struct {p}: forget {{ o: &mut &Int, w: &Int }}"));
                let put = if twin {
                    "let k = *(*p).w; ()"
                } else {
                    "*(*p).o = (*p).w"
                };
                (
                    format!("fn {f}(p: &mut {p}) -> Unit {{ {put} }}"),
                    format!(
                        "let r = &c; {{ let a = [{p} {{ o: &mut r, w: &n }}]; {f}(array_mut(&mut a, 0usize)) }}; n = 22; *r"
                    ),
                )
            }
            4 => {
                let put = if twin {
                    "()"
                } else {
                    "**array_mut(&mut *v, 0usize) = k"
                };
                (
                    format!(
                        "fn {f}(v: &mut Array[2] &mut &Int) -> Unit {{ let k = **array_ref(&*v, 1usize); {put} }}"
                    ),
                    format!(
                        "let r = &c; let q = &n; {{ let a = [&mut r, &mut q]; {f}(&mut a) }}; n = 22; *r"
                    ),
                )
            }
            0 => {
                let put = if twin {
                    "let k = slice_get<&Int>(v, 0usize); ()"
                } else {
                    "*o = slice_get<&Int>(v, 0usize)"
                };
                (
                    format!(
                        "fn {f}(o: &mut &Int, v: &Slice &Int) -> Unit {{ if 0usize < v.len {{ {put} }} else {{ () }} }}"
                    ),
                    format!(
                        "let a = [&n, &n]; let r = &c; {f}(&mut r, slice_sub<&Int>(array_view(&a), 0usize, 1usize)); n = 22; *r"
                    ),
                )
            }
            1 => {
                let put = if twin {
                    "let k = *b; ()"
                } else {
                    "let k = slice_replace<&Int>(&mut **q, 0usize, b); ()"
                };
                (
                    format!(
                        "fn {f}(q: &mut &mut Slice &Int, b: &Int) -> Unit {{ if 0usize < (**q).len {{ {put} }} else {{ () }} }}"
                    ),
                    format!(
                        "let a = [&c, &c]; {{ let q = slice_sub_mut<&Int>(array_view_mut(&mut a), 0usize, 1usize); {f}(&mut q, &n) }}; n = 22; let e = array_ref(&a, 0usize); **e"
                    ),
                )
            }
            _ => {
                self.items
                    .push(format!("struct {p}: forget {{ o: &mut &Int, w: &Int }}"));
                self.items.push(format!(
                    "struct {d}: destruct {{ p: {p} }} drop {{ {f}(&mut self.p) }}"
                ));
                let put = if twin {
                    "let k = *(*p).w; ()"
                } else {
                    "*(*p).o = (*p).w"
                };
                (
                    format!("fn {f}(p: &mut {p}) -> Unit {{ {put} }}"),
                    format!(
                        "let r = &c; {{ let g = {d} {{ p: {p} {{ o: &mut r, w: &n }} }}; destroy g }}; n = 22; *r"
                    ),
                )
            }
        };
        self.items.push(store);
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let n = 1; let c = 3; {body}\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 9630 (R-Loan clause 27): a clause hands its state's `&mut` (`self.out`) and a
    /// capability of its row, whose instance writes (or reads) its own place `m`, to one call
    /// that reads through the `&mut`, runs the capability and writes back: accepted, quiet (the
    /// base read the row's instance as reaching `*self` and refused it). The twin, one draw in
    /// three, builds that instance over `n`, the place the `with` lends the state: R-Loan at the
    /// `with`, where the obligation is discharged; unchecked, `noalias`.
    fn delta_state_cap(&mut self, out: &mut Vec<String>) {
        let [e, s, b, g, both, name] =
            ["DsE", "DsS", "DsB", "DsG", "DsBoth", "delta_state_cap"].map(|n| self.fresh(n));
        let twin = self.rng.below(3) == 0;
        let (field, by, bump) = match self.rng.below(2) {
            0 => ("mut m: &mut Int", "&mut ", "*self.m = *self.m +% 1"),
            _ => ("m: &Int", "&", "let x = *self.m; ()"),
        };
        self.items
            .push(format!("effect {e} {{ tail op bump() -> Unit; }}"));
        self.items
            .push(format!("effect {s} {{ tail op put() -> Unit; }}"));
        self.items.push(format!(
            "handler {b}({field}) for {e} {{ tail bump() {{ {bump} }} }}"
        ));
        self.items.push(format!(
            "fn {both}[c: {e}](r: &mut Int) -> Unit {{ let x = *r; c.bump(); *r = x +% 1; () }}"
        ));
        self.items.push(format!(
            "handler {g}[c: {e}](mut out: &mut Int) for {s} {{ tail put() {{ {both}[c](self.out) }} }}"
        ));
        let place = if twin { "n" } else { "m" };
        self.items.push(format!(
            "fn {name}() -> Int {{\n    let n = 1; let m = 2; with h = {b}({by}{place}) {{ with w = {g}[h](&mut n) {{ w.put(); w.put() }} }}; n +% m\n}}"
        ));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Design decision 87 (R-SharedState clause 8; decision 8060, mutant 46744 of `just
    /// mutate-set`): a `shared` handler's `mut` field is a cell no clause borrows. Its op lends a
    /// borrow of the field (`&self.n`, `&self.s.a`, `array_ref(&self.v, 0usize)`, or `&mut
    /// self.n` reborrowed `&*`), which a function receiving the capability, or that function's
    /// callee, hands as `&Int` to `get` beside an arena whose backing's `alloc` or `free`
    /// performs the op writing the field; or the clause `run(x)` hands its own borrow beside the
    /// arena its op was given: R-SharedState; unchecked, `noalias` (the base accepted these by
    /// R-Loan's mode rule; the matrices tests/matrices/shared-state/ and noalias's `cell` rows).
    /// The neighbours, two draws in five, borrow a field not declared `mut` (frozen: the write
    /// is to another field) or hand a local copy of the field's value: accepted, quiet.
    fn shared_cell_borrow(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [name, e, h, tr, s, get, read, read2] = [
            "shared_cell_borrow",
            "ScE",
            "ScH",
            "ScTr",
            "ScS",
            "sc_get",
            "sc_read",
            "sc_read2",
        ]
        .map(|n| self.fresh(n));
        let twin = self.rng.below(5) < 2;
        let own = self.rng.below(3) == 0;
        // The state, its initial values, the op's result type, what the clause lends, how a
        // lent result `R` (or, under `own`, the clause's borrow) becomes `get`'s `&Int`, and the
        // write of the field read.
        let bump = "self.n = self.n +% 1".to_string();
        let (fields, init, rty, lend, arg, write) = match (twin, self.rng.below(4)) {
            (true, 0 | 1) => ("k: Int, mut n: Int", "1, 1", "&Int", "&self.k", "R", bump),
            (true, _) => ("mut n: Int", "1", "Int", "self.n", "&c", bump),
            (false, 0) => ("mut n: Int", "1", "&Int", "&self.n", "R", bump),
            (false, 1) => {
                self.items
                    .push(format!("struct {s}: forget copy {{ a: Int, b: Int }}"));
                let w = "self.s.a = self.s.a +% 1".to_string();
                (
                    "mut s: SC",
                    "SC { a: 1, b: 1 }",
                    "&Int",
                    "&self.s.a",
                    "R",
                    w,
                )
            }
            (false, 2) => {
                let w = "self.v = [array_get(&self.v, 0usize) +% 1, 0]".to_string();
                (
                    "mut v: Array[2] Int",
                    "[1, 1]",
                    "&Int",
                    "array_ref(&self.v, 0usize)",
                    "R",
                    w,
                )
            }
            (false, _) if own => ("mut n: Int", "1", "&Int", "&self.n", "R", bump),
            (false, _) => ("mut n: Int", "1", "&mut Int", "&mut self.n", "&*R", bump),
        };
        let (fields, init) = (fields.replace("SC", &s), init.replace("SC", &s));
        // `c` is the copy a by-value lend is read into.
        let hand = |r: &str| match arg {
            "&c" => format!("{{ let c = {r}; {get}(&c, x) }}"),
            "&*R" => format!("{{ let r = {r}; {get}(&*r, x) }}"),
            _ => format!("{get}({r}, x)"),
        };
        // The route: the arena's backing runs the write at `free` (`get` destroys it) or at
        // `alloc` (`get` allocates through it, the caller's arena still empty).
        let at_free = self.chance(0.5);
        let (route, fill) = match at_free {
            true => (
                "destroy x".to_string(),
                "with a { let b0 = rc[a.alloc](5); destroy b0 }; ",
            ),
            false => (
                "with x { let b1 = rc[x.alloc](5); destroy b1 }; destroy x".to_string(),
                "",
            ),
        };
        let (alloc, free) = match at_free {
            true => ("up.alloc(l)", "p.bump(); up.free(m)"),
            false => ("p.bump(); up.alloc(l)", "up.free(m)"),
        };
        let op = match own {
            true => "tail op run(x: Arena) -> Int;".to_string(),
            false => format!("tail op peek() -> {rty};"),
        };
        let clause = match own {
            true => format!("tail run(x: Arena) {{ {} }}", hand(lend)),
            false => format!("tail peek() {{ {lend} }}"),
        };
        self.items
            .push(format!("effect {e} {{ {op} tail op bump() -> Unit; }}"));
        self.items.push(format!(
            "handler {h}({fields}) for {e} shared {{ {clause} tail bump() {{ {write} }} }}"
        ));
        self.items.push(format!(
            "handler {tr}[up: Alloc, p: {e}] for Alloc region up {{ tail alloc(l: Layout) {{ {alloc} }} \
             tail free(m: Mem[_]) {{ {free} }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}"
        ));
        self.items.push(format!(
            "fn {get}(q: &Int, x: Arena) -> Int {{ let a0 = *q; {route}; let b0 = *q; a0 *% 100 +% b0 }}"
        ));
        let call = match (own, self.rng.below(2)) {
            (true, _) => "p.run(a)".to_string(),
            (false, 0) => {
                self.items.push(format!(
                    "fn {read}[p: {e}](x: Arena) -> Int {{ {} }}",
                    hand("p.peek()")
                ));
                format!("{read}[p](a)")
            }
            (false, _) => {
                self.items.push(format!(
                    "fn {read2}[p: {e}](x: Arena) -> Int {{ {} }}",
                    hand("p.peek()")
                ));
                self.items.push(format!(
                    "fn {read}[p: {e}](x: Arena) -> Int {{ {read2}[p](x) }}"
                ));
                format!("{read}[p](a)")
            }
        };
        self.items.push(format!(
            "fn {name}[al: Alloc]() -> Int {{\n    with p = {h}({init}) {{ with t = {tr}[al, p] {{ \
             let a = arena[t](); {fill}{call} }} }}\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 8266 (R-Spawn clause 15, R-Loan clause 11): an exclusive (`mut` field or not)
    /// or `shared` handler's clause, its `finally`, or a struct's `drop` body calls
    /// `g(a: &Rc[heap] Int, b: &Int)`, which writes the payload through `a` and reads `b` before
    /// and after, handed `&H` (or, outside `drop`, an `rc_clone` of it) beside `&(*H)`, in
    /// either order, the handle `H` held in `self`'s state as the field, in a struct field, in a
    /// `Box` or behind an `&`. R-Spawn; unchecked, `noalias`. The base gave `*self` no type, so
    /// the borrow reached no region and these were accepted.
    fn state_handle_payload(&mut self, out: &mut Vec<String>) {
        let Some((al, fr)) = self.cap(CapK::Alloc).zip(self.cap(CapK::Free)) else {
            return;
        };
        let [g, e, h, sn, dn, name] =
            ["sh_g", "ShE", "ShH", "ShS", "ShD", "state_handle_payload"].map(|n| self.fresh(n));
        let site = self.rng.below(5);
        let holder = self.rng.below(if site == 4 { 3 } else { 4 });
        let clone = site != 4 && self.rng.below(3) == 0;
        let swap = self.chance(0.5);
        let (a, b) = ("a: &Rc[heap] Int", "b: &Int");
        let params = if swap {
            format!("{b}, {a}")
        } else {
            format!("{a}, {b}")
        };
        self.items.push(format!(
            "fn {g}({params}) -> Int {{ let k = *b; let o = replace(&mut (*(*a)), 5); k *% 100 +% *b }}"
        ));
        let (ty, place, init) = match holder {
            0 => ("Rc[heap] Int".to_string(), "self.h", "rc[a](1)".to_string()),
            1 => {
                self.items
                    .push(format!("struct {sn}: destruct {{ f: Rc[heap] Int }}"));
                (sn.clone(), "self.h.f", format!("{sn} {{ f: rc[a](1) }}"))
            }
            2 => (
                "Box[heap] Rc[heap] Int".to_string(),
                "(*self.h)",
                "new[a] (rc[a](1))".to_string(),
            ),
            _ => ("&Rc[heap] Int".to_string(), "(*self.h)", "&v".to_string()),
        };
        let handle = if clone {
            "&y".to_string()
        } else {
            format!("&{place}")
        };
        let payload = format!("&(*{place})");
        let args = if swap {
            format!("{payload}, {handle}")
        } else {
            format!("{handle}, {payload}")
        };
        let call = match clone {
            false => format!("{g}({args})"),
            true => {
                format!("{{ let y = rc_clone(&{place}); let r = {g}({args}); destroy[f] y; r }}")
            }
        };
        let owned = holder != 3;
        let body = if site == 4 {
            self.items.push(format!(
                "struct {dn}: destruct {{ h: {ty} }} drop {{ let r = {call}; () }}"
            ));
            format!("let s = {dn} {{ h: {init} }}; destroy[f] s; 0")
        } else {
            let (clause, fin) = match site {
                3 => ("0".to_string(), format!("let r = {call};")),
                _ => (call, String::new()),
            };
            let release = if owned {
                "let x = self.h; destroy[f] x;"
            } else {
                ""
            };
            let caps = if owned || clone {
                "[f: Free[heap]]"
            } else {
                ""
            };
            let field = if site == 0 { "mut h" } else { "h" };
            let mode = if site == 2 { " shared" } else { "" };
            self.items
                .push(format!("effect {e} {{ tail op run() -> Int; }}"));
            self.items.push(format!(
                "handler {h}{caps}({field}: {ty}) for {e}{mode} {{ tail run() {{ {clause} }} finally {{ {fin} {release} }} }}"
            ));
            let inst = if caps.is_empty() {
                h.clone()
            } else {
                format!("{h}[f]")
            };
            let with = format!("with c = {inst}({init}) {{ c.run() }}");
            match owned {
                true => with,
                false => format!("let v = rc[a](1); let r = {with}; destroy[f] v; r"),
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc[heap], f: Free[heap]]() -> Int {{\n    {body}\n}}"
        ));
        let call = Val::int(format!("{name}[{al}, {fr}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 8290 (R-Migrate clause 5): an arena over an exclusive stateful `Alloc` instance
    /// made over the unit's, allocated in and handed by value one or two calls down to a
    /// function that keeps it in a handler's state (`with k = K(o)`, `K`'s clause `tail` or
    /// `once`, allocating in `self.o` or not, with no `finally` or one reading nothing), whose
    /// body moves the task: a callee suspending on the executor `mv`, `K`'s own `once` clause
    /// doing so (shielded: its continuation is held), a capability parameter's `strict` clause
    /// that `migrate()`s, which moves the continuation up to that handler's `with` (a pending
    /// child's start is retired with deferral, decision 13271); or `K`'s own `finally` waits on
    /// `mv`. `mv` is `main`'s executor passed in (the executor form, decision 13640: everything
    /// up to `main`'s `with` moves), or, where none is visible, a `WorkStealing` the unit
    /// installs around its body. The `with`'s exit releases the arena on the thread the task
    /// moved to; the base left the state out of the owners released past the point, so the
    /// callee held no parameter and the call was accepted. The unit is a function of its own
    /// over `al: Alloc` and the `Alloc` instance is always exclusive (no neighbour), so every
    /// draw is the hole; its weight is 90 because four in five of its draws land in programs
    /// refused elsewhere (decision 8294: at 30 a 6000-program sweep drew 10, none the base
    /// accepted; at 90, 39, 7 accepted by the base and firing `migration`).
    fn state_owner_thread(&mut self, out: &mut Vec<String>) {
        let Some(cap) = self.cap(CapK::Alloc) else {
            return;
        };
        self.need("N");
        let [bk, e, k, w, u, name] =
            ["Sk", "Es", "Ks", "sw", "su", "state_owner_thread"].map(|p| self.fresh(p));
        let al = "al";
        self.items.push(format!(
            "handler {bk}[up: Alloc](mut n: Int) for Alloc region up {{ tail alloc(l: Layout) {{ self.n = self.n +% 1; up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        let ctor = format!("{bk}[{al}](0)");
        self.items
            .push(format!("fn {w}[mv: Io]() -> Unit {{ mv.readable() }}"));
        let mig = [0, 1, 2, 4][self.rng.below(4)];
        let touch = if self.chance(0.5) {
            "let q = alloc_ref(self.o, N { x: 1 }); "
        } else {
            ""
        };
        let moves = if mig == 1 {
            format!("shield {{ {w}[mv]() }}; ")
        } else {
            String::new()
        };
        // A `tail` clause cannot suspend on a capability of its own (R-Conform).
        let once = mig == 1 || self.chance(0.5);
        let clause = if once {
            format!("once e() cont c {{ {touch}{moves}resume c(()) }}")
        } else {
            format!("tail e() {{ {touch}() }}")
        };
        let fin = if mig == 4 {
            format!(" finally {{ shield {{ {w}[mv]() }} }}")
        } else {
            self.rng.pick(&["", " finally { () }"]).to_string()
        };
        let (kcaps, kargs) = if matches!(mig, 1 | 4) {
            ("[mv: Io]", "[mv]")
        } else {
            ("", "")
        };
        let kind = if once { "once" } else { "tail" };
        self.items
            .push(format!("effect {e} {{ {kind} op e() -> Unit; }}"));
        self.items.push(format!(
            "handler {k}{kcaps}(o: Arena) for {e} {{ {clause}{fin} }}"
        ));
        let [b, o, h, hop, hh] = ["sb", "so", "sh", "Hop", "HopH"].map(|p| self.fresh(p));
        // The capability parameter the mover needs: its declaration, the name a relay passes
        // on, and the argument at the call.
        let (caps, inner, outer, body) = match mig {
            0 => (
                "[mv: Io]".to_string(),
                "[mv]",
                "[mv]".to_string(),
                format!("{w}[mv](); 1"),
            ),
            1 | 4 => (
                "[mv: Io]".to_string(),
                "[mv]",
                "[mv]".to_string(),
                "1".to_string(),
            ),
            _ => (
                format!("[h: {hop}]"),
                "[h]",
                format!("[{h}]"),
                "h.step(); 1".to_string(),
            ),
        };
        self.items.push(format!(
            "fn {u}{caps}(o: Arena) -> Int {{ with k = {k}{kargs}(o) {{ k.e(); {body} }} }}"
        ));
        let callee = if self.chance(0.5) {
            let u2 = self.fresh("su");
            self.items.push(format!(
                "fn {u2}{caps}(o: Arena) -> Int {{ {u}{inner}(o) }}"
            ));
            u2
        } else {
            u
        };
        let mut expr = format!(
            "with {b} = {ctor} {{ let {o} = arena[{b}](); let q = alloc_ref({o}, N {{ x: 1 }}); {callee}{outer}({o}) }}"
        );
        // `main`'s executor, passed in, or one the unit installs around its body.
        let mut args = cap;
        let mut sig = format!("{al}: Alloc");
        if mig == 2 {
            self.items
                .push(format!("effect {hop} {{ linear op step() -> Unit; }}"));
            self.items.push(format!(
                "handler {hh} for {hop} shared strict {{ linear step() cont c {{ migrate(); resume c(()) }} }}"
            ));
            expr = format!("with {h} = {hh} {{ {expr} }}");
        } else if let Some(mv) = self.cap(CapK::Mv) {
            args = format!("{args}, {mv}");
            sig.push_str(", mv: Io");
        } else {
            expr = format!("with mv = WorkStealing {{ {expr} }}");
        }
        self.items
            .push(format!("fn {name}[{sig}]() -> Int {{\n    {expr}\n}}"));
        let call = Val::int(format!("{name}[{args}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// What crosses a `strict` resume (decision 13651, R-Migrate clause 4): the value a
    /// `WorkStealing` body returns after suspending on it (the `with`'s value, or a `return`
    /// leaving the body of a function of its own), a `strict` clause's `resume` value (after a
    /// `migrate()` or not), or the payload of a `raise` op performed after the body suspended,
    /// carried out past the `with` to its handler. An `Rc` is refused; the neighbours carry an
    /// `Int`, do not suspend before the value leaves, or resume from a handler that is not
    /// `strict`.
    fn strict_crossing(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let shape = self.rng.below(4);
        let fr = match shape {
            3 if self.chance(0.6) => match self.cap(CapK::Free) {
                Some(fr) => Some(fr),
                None => return,
            },
            _ => None,
        };
        let rc = fr.is_some() || (shape != 3 && self.chance(0.6));
        let ty = if rc { "Rc[_] Int" } else { "Int" };
        let mk = |a: &str| match rc {
            true => format!("rc[{a}](1)"),
            false => "1".to_string(),
        };
        let read = |r: &str| match rc {
            true => format!("let v = *{r}; destroy {r}; v"),
            false => r.to_string(),
        };
        let susp = |io: &str, on: bool| match on {
            true => format!("{io}.readable(); "),
            false => String::new(),
        };
        let on = self.chance(0.75);
        let g = self.guard();
        let code = match shape {
            0 => {
                let (r, io) = (self.fresh("rx"), self.fresh("io"));
                format!(
                    "{{ let {r} = with {io} = WorkStealing {{ {}{} }}; {} }}",
                    susp(&io, on),
                    mk(&al),
                    read(&r)
                )
            }
            1 => {
                let f = self.fresh("xexit");
                self.items.push(format!(
                    "fn {f}[al: Alloc]() -> {ty} {{ with io = WorkStealing {{ {}return {} }} }}",
                    susp("io", on),
                    mk("al")
                ));
                let r = self.fresh("rx");
                format!("{{ let {r} = {f}[{al}](); {} }}", read(&r))
            }
            2 => {
                let (e, h, gn) = (self.fresh("Gx"), self.fresh("Gsx"), self.fresh("g"));
                let strict = if on { " strict" } else { "" };
                let mig = if self.chance(0.5) { "migrate(); " } else { "" };
                let (caps, args) = if rc {
                    ("[al: Alloc]", format!("[{al}]"))
                } else {
                    ("", String::new())
                };
                self.items
                    .push(format!("effect {e} {{ once op get() -> {ty}; }}"));
                self.items.push(format!(
                    "handler {h}{caps} for {e} shared{strict} {{ once get() cont k {{ {mig}resume k({}) }} }}",
                    mk("al")
                ));
                format!(
                    "with {gn} = {h}{args} {{ let r = {gn}.get(); {} }}",
                    read("r")
                )
            }
            _ => {
                let (e, h, t, io) = (
                    self.fresh("Tx"),
                    self.fresh("Tkx"),
                    self.fresh("t"),
                    self.fresh("io"),
                );
                let (caps, args, body) = match &fr {
                    Some(fr) => ("[fr: Free]", format!("[{fr}]"), read("x")),
                    None => ("", String::new(), "x".to_string()),
                };
                self.items
                    .push(format!("effect {e} {{ raise op t(x: {ty}) -> Int; }}"));
                self.items.push(format!(
                    "handler {h}{caps} for {e} {{ raise t(x: {ty}) {{ {body} }} }}"
                ));
                format!(
                    "with {t} = {h}{args} {{ with {io} = WorkStealing {{ {}{t}.t({}) }} }}",
                    susp(&io, on),
                    mk(&al)
                )
            }
        };
        self.let_val(out, Ty::Int, Val::int(format!("{code}{g}")), 0.0);
    }

    /// Decision 8080 (R-Loan clause 16, rust-lang/rust#164163; tests/matrices/reserved-source/):
    /// a call `f(OP, …)`, `f2(0, OP, …)`, a perform `e.set(OP, …)` or `replace(OP, …)` whose
    /// `&mut` operand `OP` is a local or parameter `m` (or `&mut *m` at a call), a shared borrow
    /// `&*m` taken before the site or stored to an outer local or struct field by the later
    /// operand, which then re-points `m` (plainly, under `if`, in a block, twice), the borrow
    /// read after the site. The site writes `m`'s old referent: R-Loan where the borrow is read;
    /// the base activated the reservation where `m` pointed at the site and accepted these.
    fn two_phase_repoint(&mut self, out: &mut Vec<String>) {
        let [name, f, f2, e, h, wr, g] = [
            "two_phase_repoint",
            "tp_f",
            "tp_f2",
            "TpE",
            "TpH",
            "TpWr",
            "tp_g",
        ]
        .map(|n| self.fresh(n));
        let site = self.rng.below(4);
        let op = match (site, self.rng.below(2)) {
            (0 | 1, 1) => "&mut *m",
            _ => "m",
        };
        let repoint = match self.rng.below(4) {
            0 => "m = &mut c;",
            1 => "if c == 2 { m = &mut c } else { m = &mut d };",
            2 => "{ let z = 0; m = &mut c; };",
            _ => "m = &mut d; m = &mut c;",
        };
        let (pre, take, read) = match self.rng.below(3) {
            0 => ("let w = &*m;".to_string(), "", "*w"),
            1 => ("let w = &k;".to_string(), "w = &*m;", "*w"),
            _ => {
                self.items
                    .push(format!("struct {wr}: forget {{ r: &Int }}"));
                // A field store keeps the old loan (a weak update): `sw` starts at `k`, which
                // nothing re-points `m` at, so only `&*m`'s loan of the old referent decides.
                (
                    format!("let sw = {wr} {{ r: &k }};"),
                    "sw.r = &*m;",
                    "*sw.r",
                )
            }
        };
        let later = format!("{{ {take} {repoint} 0 }}");
        let call = match site {
            0 => {
                self.items.push(format!(
                    "fn {f}(m: &mut Int, n: Int) -> Int {{ *m = 5; n }}"
                ));
                format!("{f}({op}, {later})")
            }
            1 => {
                self.items.push(format!(
                    "fn {f2}(n0: Int, m: &mut Int, n: Int) -> Int {{ *m = 5; n }}"
                ));
                format!("{f2}(0, {op}, {later})")
            }
            2 => {
                self.items.push(format!(
                    "effect {e} {{ tail op set(m: &mut Int, n: Int) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {h} for {e} {{ tail set(m: &mut Int, n: Int) {{ *m = 5; n }} }}"
                ));
                format!("with q = {h}() {{ q.set({op}, {later}) }}")
            }
            _ => format!("replace({op}, {later})"),
        };
        let body = format!("let c = 2; let d = 3; let k = 4; {pre} let r = {call}; r +% {read}");
        let main = match self.rng.below(2) {
            0 => format!("let b = 1; let m = &mut b; {body}"),
            _ => {
                self.items
                    .push(format!("fn {g}(m: &mut Int) -> Int {{ {body} }}"));
                format!("let b = 1; {g}(&mut b)")
            }
        };
        self.items
            .push(format!("fn {name}() -> Int {{\n    {main}\n}}"));
        let call = Val::int(format!("{name}()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decisions 7315 and 7317: a function's parameter or a drop glue's field `&C` reaches the
    /// `&mut` an `Rc[_] S`'s payload holds through a chain `C` of one to four steps, each
    /// `&`, `&mut` or a by-value struct field, the last the handle (the depth matrix
    /// spikes/r7100-loan/depth/). The hole variants reborrow the `&mut`, copy it out and write
    /// through the copy, then read the reborrow, or write through its place and read it after
    /// (R-Loan; unchecked, frozen-referent; R-loan-received-glue-deep-*,
    /// R-loan-received-shared-mut-handle). The neighbour only reads through the copy and the
    /// place after (A-loan-received-glue-deep-read, A-loan-received-shared-mut-handle-read).
    /// The unit is a function over `a: Alloc`, so `rc[a]` is `Rc[_]`: the handle is `Rc[home]`
    /// in the declared structs and `Rc[_]` in the function's parameter.
    /// Decision 7715: the copy out of the payload and the write through its `&mut` are W-Type
    /// past the handle, so every variant above is rejected there; the twin, one draw in three,
    /// writes the payload's own `v` in place and reads the `&mut` through a reborrow `&*`.
    fn received_deep_chain(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s2, name, unit] = ["Dc", "received_deep_chain", "dc_unit"].map(|n| self.fresh(n));
        self.items
            .push(format!("struct {s2}: forget {{ r: &mut Int, v: Int }}"));
        // The steps between the received `&` and the handle, outermost first: 0 `&`, 1 `&mut`,
        // 2 a by-value field of a struct of its own.
        let inner: Vec<usize> = (0..self.rng.below(4)).map(|_| self.rng.below(3)).collect();
        // Each suffix's type, innermost first; whether a value of it needs `destroy`.
        let mut ty = format!("Rc[home] {s2}");
        let mut owns = true;
        let mut tys = vec![(ty.clone(), owns)];
        let mut fields = vec![String::new(); inner.len()];
        for (i, &s) in inner.iter().enumerate().rev() {
            ty = match s {
                0 if ty.starts_with('&') => format!("& {ty}"),
                0 => format!("&{ty}"),
                1 => format!("&mut {ty}"),
                _ => {
                    let f = self.fresh("DcF");
                    let kind = if owns { "destruct" } else { "forget" };
                    self.items.push(format!("struct {f}: {kind} {{ f: {ty} }}"));
                    fields[i] = f.clone();
                    f
                }
            };
            owns = s == 2 && owns;
            tys.push((ty.clone(), owns));
        }
        let recv = match ty.starts_with('&') {
            true => format!("& {ty}"),
            false => format!("&{ty}"),
        };
        let glue = self.chance(0.5);
        let mut e = (if glue { "(*self.h)" } else { "(*x)" }).to_string();
        for &s in &inner {
            e = match s {
                2 => format!("{e}.f"),
                _ => format!("(*{e})"),
            };
        }
        let (e, v) = (format!("(*{e}).r"), format!("(*{e}).v"));
        let twin = self.rng.below(3) == 0;
        let body = match (twin, self.rng.below(3)) {
            (false, 0) => format!("let s = &*{e}; let q = {e}; *q = 5; *s"),
            (false, 1) => format!("*{e} = 5; *{e}"),
            (false, _) => format!("let q = {e}; let t = *q; *{e} +% t"),
            (true, 0) => format!("let s = &*{e}; {v} = 5; *s"),
            (true, 1) => format!("{v} = 5; {v}"),
            (true, _) => format!("let q = &*{e}; let t = *q; *{e} +% t"),
        };
        // main builds the value inside out (`v0` the handle) and borrows the outermost.
        let mut lets = vec![format!("let v0 = rc[a]({s2} {{ r: &mut n, v: 0 }});")];
        let mut kept = Vec::new();
        for (k, &s) in inner.iter().rev().enumerate() {
            let built = match s {
                0 => format!("&v{k}"),
                1 => format!("&mut v{k}"),
                _ => format!("{} {{ f: v{k} }}", fields[inner.len() - 1 - k]),
            };
            if s != 2 {
                kept.push(k);
            }
            lets.push(format!("let v{} = {built};", k + 1));
        }
        kept.push(inner.len());
        let destroys: String = (kept.iter().rev())
            .filter(|&&k| tys[k].1)
            .map(|k| format!(" destroy v{k};"))
            .collect();
        let top = inner.len();
        let call = match glue {
            true => {
                let g = self.fresh("DcG");
                self.items.push(format!(
                    "struct {g}: destruct {{ h: {recv} }} drop {{ let z = {{ {body} }}; }}"
                ));
                format!("{{ let sg = {g} {{ h: &v{top} }}; destroy sg; 0 }}")
            }
            false => {
                let recv = recv.replace("Rc[home]", "Rc[_]");
                self.items
                    .push(format!("fn {unit}(x: {recv}) -> Int {{ {body} }}"));
                format!("{unit}(&v{top})")
            }
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = 0;\n    {}\n    let v = {call};{destroys}\n    v\n}}",
            lets.join("\n    ")
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Hole 7379 (decision 7630): a closure handed on (a literal to a runner, or bound by `let`
    /// and then handed) given a borrow of an `Rc[_]` whose payload holds `&mut n`, held by a
    /// handler state field, a parameter or a local of the unit, copied or named straight, hands
    /// it to a callee writing through the payload's `&mut` (directly or one call down), or, over
    /// `&mut Array[8] u8` held locally, writes through a copy of that `&mut` with `store_le`; the
    /// unit reads through the holder after (R-Loan at the handing; unchecked, frozen-referent;
    /// R-loan-state-closure-handed-*, R-loan-local-closure-handed-store-copy). The neighbour,
    /// three draws in ten, only reads there (A-loan-state-closure-handed-callee-reader,
    /// A-loan-local-closure-handed-load-copy).
    /// Decision 7715: copying the payload's `&mut` out, and writing through it, are W-Type past
    /// the handle; the twin, one draw in three, holds the `Int` or the `Array[8] u8` in the payload
    /// itself and writes it in place (`(*y).v = 5`, `store_le(&mut (*k).v, …)`), under a
    /// clause's or a function's parameter only: a closure writing through a local `x = &b` ends
    /// that loan (R-Loan) whatever it writes.
    fn closure_record_write(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let [s2, name, unit, run, w1, w2, eff] = [
            "Cr",
            "closure_record_write",
            "cr_unit",
            "cr_run",
            "cr_w1",
            "cr_w2",
            "CrE",
        ]
        .map(|n| self.fresh(n));
        let reader = self.chance(0.3);
        let bytes = self.chance(0.25);
        let twin = self.rng.below(3) == 0;
        let holder = match (twin, bytes) {
            (true, _) => self.rng.below(2),
            (false, true) => 2,
            (false, false) => self.rng.below(3),
        };
        let hp = if holder == 0 { "self.x" } else { "x" };
        let (leave, k) = match self.chance(0.5) {
            true => ("let hh = ".to_string() + hp + "; ", "hh"),
            false => (String::new(), hp),
        };
        let (pay, init, body, tail) = match (bytes, twin) {
            (true, false) => {
                let st = match reader {
                    true => format!("let q = (*{k}).r; let t = load_le<u32>(array_view(&*q), 0);"),
                    false => format!("let q = (*{k}).r; store_le(array_view_mut(q), 0, 5u32);"),
                };
                let tail = format!("{{ let w = load_le<u32>(array_view(&*(*{hp}).r), 0); 0 }}");
                ("Array[8] u8", "array_repeat(0u8, 8)", st, tail)
            }
            (true, true) => {
                let st = match reader {
                    true => format!("let t = load_le<u32>(array_view(&(*{k}).v), 0);"),
                    false => format!("store_le(array_view_mut(&mut (*{k}).v), 0, 5u32);"),
                };
                let tail = format!("{{ let w = load_le<u32>(array_view(&(*{hp}).v), 0); 0 }}");
                ("Array[8] u8", "array_repeat(0u8, 8)", st, tail)
            }
            (false, _) => {
                let callee = if self.chance(0.5) { &w1 } else { &w2 };
                let st = format!("{callee}({k});");
                let tail = match twin {
                    true => format!("(*{hp}).v"),
                    false => format!("*(*{hp}).r"),
                };
                ("Int", "0", st, tail)
            }
        };
        let (field, lit) = match twin {
            true => (format!("v: {pay}"), "v: n"),
            false => (format!("r: &mut {pay}"), "r: &mut n"),
        };
        self.items
            .push(format!("struct {s2}: forget {{ {field} }}"));
        self.items
            .push(format!("fn {run}(g: fn() -> Unit) -> Unit {{ g() }}"));
        if !bytes {
            let w = match (reader, twin) {
                (true, false) => "let t = *(*y).r;",
                (false, false) => "*(*y).r = 5",
                (true, true) => "let t = (*y).v;",
                (false, true) => "(*y).v = 5",
            };
            self.items
                .push(format!("fn {w1}(y: &Rc[_] {s2}) -> Unit {{ {w} }}"));
            self.items
                .push(format!("fn {w2}(y: &Rc[_] {s2}) -> Unit {{ {w1}(y) }}"));
        }
        let ran = match self.chance(0.5) {
            true => format!("{run}(|| -> Unit {{ {body} }});"),
            false => format!("let g = || -> Unit {{ {body} }}; {run}(g);"),
        };
        let inner = format!("{leave}{ran} {tail}");
        let call = match holder {
            0 => {
                self.items
                    .push(format!("effect {eff} {{ tail op poke() -> Int; }}"));
                self.items.push(format!(
                    "handler {unit}(x: &Rc[_] {s2}) for {eff} {{ tail poke() {{ {inner} }} }}"
                ));
                format!("with c = {unit}(&b) {{ c.poke() }}")
            }
            1 => {
                self.items
                    .push(format!("fn {unit}(x: &Rc[_] {s2}) -> Int {{ {inner} }}"));
                format!("{unit}(&b)")
            }
            _ => format!("{{ let x = &b; {inner} }}"),
        };
        self.items.push(format!(
            "fn {name}[a: Alloc]() -> Int {{\n    let n = {init};\n    let b = rc[a]({s2} {{ {lit} }});\n    let v = {call};\n    destroy b;\n    v\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Decision 7610 (hole, found by mutation): a task that installs a handler over an `Alloc`
    /// `t` bound outside it enters `t` on its own thread. It installs a `TExec` over a table of
    /// `t` and hands it a task there, through a callee given the executor, in a closure it
    /// calls, or in the clause of a handler `Run[t]` it installs, which installs the executor
    /// over its `Δ_inst`: the inner task's frame is a chunk of `t`. The task is one of a `TExec`
    /// over the root's `Alloc` or over `t`. The hole variant: `t` exclusive with a field and a
    /// task that hands one on (R-Spawn; unchecked, migration;
    /// R-spawn-child-installs-nursery-*). The neighbours: `t` `shared` or stateless (portable),
    /// the installation with nothing handed to it (A-spawn-child-installs-nursery-*). The
    /// same-thread child is retired with same-thread children (decision 13271).
    fn child_installs_over(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let [h, t, g, e, r] = ["Ci", "ci_t", "ci_g", "Ce", "CiRun"].map(|p| self.fresh(p));
        let [k, n, c, w] = ["ci_k", "ci_n", "ci_c", "ci_w"].map(|p| self.fresh(p));
        let (fields, mode, args) = self.rng.pick(&[
            ("(tag: Int)", "", "(0)"),
            ("(tag: Int)", " shared", "(0)"),
            ("", "", ""),
        ]);
        self.items.push(format!(
            "handler {h}[up: Alloc]{fields} for Alloc region up{mode} {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        // A task the installation is handed (the `spawn_local` form is retired with
        // same-thread children, decision 13271), directly or by a callee given the executor.
        let spawn = match self.rng.below(3) {
            0 => format!("{k}.spawn(|| -> Unit {{ () }}); ()"),
            1 => {
                self.items.push(format!(
                    "fn {g}[s: Tasks]() -> Unit {{ s.spawn(|| -> Unit {{ () }}) }}"
                ));
                format!("{g}[{k}]()")
            }
            _ => "()".to_string(),
        };
        let install =
            |a: &str, th: &str| format!("with {k} = TExec[{th}](slots[{a}]()) {{ {spawn} }}");
        let body = match self.rng.below(3) {
            0 => install(&t, &th),
            1 => format!("let {c} = || -> Unit {{ {} }}; {c}()", install(&t, &th)),
            _ => {
                self.items
                    .push(format!("effect {e} {{ tail op go() -> Unit; }}"));
                self.items.push(format!(
                    "handler {r}[a: Alloc, th: Threads] for {e} {{ tail go() {{ {} }} }}",
                    install("a", "th")
                ));
                format!("with {w} = {r}[{t}, {th}] {{ {w}.go() }}")
            }
        };
        let on = if self.chance(0.6) { &al } else { &t };
        out.push(format!(
            "with {t} = {h}[{al}]{args} {{ with {n} = TExec[{th}](slots[{on}]()) {{ {n}.spawn(|| -> Unit {{ {body} }}); () }} }};"
        ));
    }

    /// Decision 7990 (R-Spawn clause 6, the identity set; hunt probes h29, h42, h43 of decision
    /// 7910): a child's tokens are what its code runs, the owner backings its allocations run
    /// included (`Eff::backs`). An arena or generational pool over an `Alloc` handler `t` bound
    /// outside the child, allocated in by the child directly, by a let-bound closure it calls,
    /// or by a callee handed `&a`; or only borrowed there (`let q = &a`), which runs no
    /// backing. The child is a task of a `TExec` over the root's `Alloc` (the same-thread child
    /// is retired with same-thread children, decision 13271). The hole variant: `t` exclusive
    /// with a field, a task that allocates (R-Spawn; unchecked, migration;
    /// R-spawn-child-*-over-excl). The neighbours: `t` `shared` or stateless, a task that only
    /// borrows the owner (A-spawn-child-captures-arena-over-excl).
    fn child_owner_backing(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let [h, s, f, t, a, n, c] =
            ["Cb", "Cbv", "cb_put", "cb_t", "cb_a", "cb_n", "cb_c"].map(|p| self.fresh(p));
        let (fields, mode, args) = self.rng.pick(&[
            ("(tag: Int)", "", "(0)"),
            ("(tag: Int)", " shared", "(0)"),
            ("", "", ""),
        ]);
        self.items.push(format!(
            "handler {h}[up: Alloc]{fields} for Alloc region up{mode} {{ tail alloc(l: Layout) {{ up.alloc(l) }} tail free(p: Mem[_]) {{ up.free(p) }} tail resize(p: &mut Mem[_], l: Layout) {{ up.resize(p, l) }} }}"
        ));
        self.items
            .push(format!("struct {s}: forget copy {{ x: Int }}"));
        let (make, alloc, end) = match self.rng.below(2) {
            0 => (
                format!("arena[{t}]()"),
                format!("let r = alloc_ref({a}, {s} {{ x: 1 }}); ()"),
                String::new(),
            ),
            _ => (
                format!("pool[{t}]()"),
                format!("let g = gen_new({a}, {s} {{ x: 1 }}); ()"),
                format!(" destroy {a};"),
            ),
        };
        let ty = if end.is_empty() { "Arena" } else { "Pool" };
        let (pre, child) = match self.rng.below(4) {
            0 => (String::new(), alloc),
            1 => (
                format!("let {c} = || -> Unit {{ {alloc} }};"),
                format!("{c}()"),
            ),
            2 => {
                let body = alloc.replace(&format!("({a},"), "(x,");
                self.items
                    .push(format!("fn {f}(x: &{ty}) -> Unit {{ {body} }}"));
                (String::new(), format!("{f}(&{a})"))
            }
            _ => (String::new(), format!("let q = &{a}; ()")),
        };
        out.push(format!(
            "with {t} = {h}[{al}]{args} {{ let {a} = {make}; {pre} with {n} = TExec[{th}](slots[{al}]()) {{ {n}.spawn(|| -> Unit {{ {child} }}); () }};{end} () }};"
        ));
    }

    /// Decision 7276's and 7283's type walks through declarations that reach one another: a
    /// cycle of one to three structs each holding an `Option` of a shared borrow of every other
    /// (spikes/r7100-index-walks `p05`), used as a parameter, a handler's state field, a closure
    /// capture or a value destroyed in a `within realtime` block, the hole variant reading
    /// `w = &c0` after `c0.x` is written (R-Loan; unchecked, frozen-referent). Or a cycle whose
    /// only `&mut` is reached through a `Ref` or `Rc` back edge to its first struct: a callee
    /// handed `w = &x1` writes `n` through the far `&mut` (decision 7283), under `p = &n` read
    /// after it (R-Loan; unchecked, frozen-referent) or before it, or inside a callee that
    /// borrows `n` through its parameter before handing it on. The form whose only enum is
    /// reached so (decision 7290), a pending `Nursery` child binding the payload through `o`
    /// which the parent re-points after the spawn, is retired with deferral (decision 13271).
    fn type_walk_cycle(&mut self, out: &mut Vec<String>) {
        let k = 1 + self.rng.below(3);
        let ds: Vec<String> = (0..k).map(|_| self.fresh("Tw")).collect();
        let name = self.fresh("type_walk_cycle");
        if self.chance(0.5) {
            for (i, d) in ds.iter().enumerate() {
                let fs: String = (ds.iter().enumerate())
                    .filter(|&(j, _)| j != i)
                    .map(|(_, e)| format!(", f{e}: Option<&{e}>"))
                    .collect();
                self.items
                    .push(format!("struct {d}: forget {{ x: Int{fs} }}"));
            }
            // c{k-1} first: each borrows the later ones.
            let mut lets = Vec::new();
            for (i, d) in ds.iter().enumerate().rev() {
                let fs: String = (ds.iter().enumerate())
                    .filter(|&(j, _)| j != i)
                    .map(|(j, e)| match j > i {
                        true => format!(", f{e}: Some<&{e}>(&c{j})"),
                        false => format!(", f{e}: None<&{e}>()"),
                    })
                    .collect();
                lets.push(format!("let c{i} = {d} {{ x: {i}{fs} }};"));
            }
            let d0 = &ds[0];
            let body = match self.rng.below(6) {
                0 => {
                    let rd = self.fresh("tw_read");
                    self.items
                        .push(format!("fn {rd}(c: &{d0}) -> Int {{ c.x }}"));
                    format!("t = {rd}(&c0);")
                }
                1 => {
                    self.need("Nop");
                    let h = self.fresh("HTw");
                    self.items.push(format!(
                        "handler {h}(c: &{d0}) for Nop {{ tail nop() {{ () }} }}"
                    ));
                    format!("with h = {h}(&c0) {{ h.nop() }}; t = c0.x;")
                }
                2 => "let f = || -> Int { c0.x }; t = f();".to_string(),
                3 => "t = c0.x; within realtime { destroy c0 };".to_string(),
                4 => "let w = &c0; c0.x = 5; t = (*w).x;".to_string(),
                _ => "let w = &c0; t = (*w).x; c0.x = 5;".to_string(),
            };
            self.items.push(format!(
                "fn {name}() -> Int {{\n    let t = 0;\n    {}\n    {body}\n    t\n}}",
                lets.join("\n    ")
            ));
            let call = Val::int(format!("{name}()")).calling(true);
            self.let_val(out, Ty::Int, call, 0.0);
            return;
        }
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        // D_i holds D_{i+1} by value; the last holds the back edge, D_pos the only `&mut`.
        let pos = self.rng.below(k);
        let rc = self.chance(0.5);
        let (kind, back, none, some) = match rc {
            true => (
                "destruct",
                "Rc[heap]",
                "None<Rc[heap] {d}>",
                "Some<Rc[heap] {d}>(x0)",
            ),
            false => (
                "forget",
                "Ref[home]",
                "None<Ref[ar] {d}>",
                "Some<Ref[ar] {d}>(x0)",
            ),
        };
        let d0 = &ds[0];
        for (i, d) in ds.iter().enumerate() {
            let next = match ds.get(i + 1) {
                Some(e) => format!("n: {e}"),
                None => format!("back: Option<{back} {d0}>"),
            };
            let m = match i == pos {
                false => String::new(),
                true => ", m: &mut Int".to_string(),
            };
            self.items
                .push(format!("struct {d}: {kind} {{ {next}{m}, v: Int }}"));
        }
        // `m` is the field D_pos holds, with its name.
        let lit = |back: &str, m: &str| {
            let mut s = String::new();
            for (i, d) in ds.iter().enumerate().rev() {
                let next = match i + 1 < k {
                    true => format!("n: {s}"),
                    false => format!("back: {back}"),
                };
                let m = if i == pos {
                    format!(", {m}")
                } else {
                    String::new()
                };
                s = format!("{d} {{ {next}{m}, v: 0 }}");
            }
            s
        };
        let to_back = ".n".repeat(k - 1);
        let to_m = format!("{}.m", ".n".repeat(pos));
        let wr = self.fresh("tw_wr");
        let write = format!("*(*q){to_m} = 5");
        self.items.push(format!(
            "fn {wr}(h: &{d0}) -> Int {{ match &(*h){to_back}.back {{ Some(q) => {{ {write}; 0 }}, None => 0 }} }}"
        ));
        let ak = if rc { "Alloc[heap]" } else { "Alloc" };
        let (far, near) = (
            lit(&none.replace("{d}", d0), "m: &mut n"),
            lit(&some.replace("{d}", d0), "m: &mut j"),
        );
        let setup = match rc {
            true => format!("let x0 = rc[a]({far});"),
            false => format!("let ar = arena[a](); let x0 = alloc_ref(ar, {far});"),
        };
        let body = match self.rng.below(3) {
            0 => format!("let p = &n; let o = {wr}(w); t = *p;"),
            1 => format!("let p = &n; t = *p; let o = {wr}(w);"),
            _ => {
                let rd = self.fresh("tw_rd");
                self.items.push(format!(
                    "fn {rd}(h: &{d0}) -> Int {{\n    let z = 0;\n    let p = match &(*h){to_back}.back {{ Some(q) => &*(*q){to_m}, None => &z }};\n    let o = {wr}(h);\n    *p\n}}"
                ));
                format!("t = {rd}(w);")
            }
        };
        let close = if rc { "destroy x1;" } else { "" };
        self.items.push(format!(
            "fn {name}[a: {ak}]() -> Int {{\n    let n = 0;\n    let j = 0;\n    let t = 0;\n    {setup}\n    let x1 = {near};\n    let w = &x1;\n    {body}\n    {close}\n    t\n}}"
        ));
        let call = Val::int(format!("{name}[{al}]()")).calling(true);
        self.let_val(out, Ty::Int, call, 0.0);
    }

    /// Generic structs, enums (`Option`, `Result`), functions, and `Ord<T>` effects/handlers;
    /// recursion through type arguments and nested instances of one generic type.
    fn generic_stmt(&mut self, out: &mut Vec<String>) {
        let v = self.simple_int().code;
        let ill = self.chance(self.sloppy);
        match self.rng.below(11) {
            0 => {
                // Prelude `Option<T>` and `Result<T, E>` with `Int` or `G`.
                if self.chance(0.5) {
                    let o = self.fresh("go");
                    let init = if self.chance(0.75) {
                        format!("Some<Int>({v})")
                    } else {
                        "None<Int>".to_string()
                    };
                    out.push(format!("let {o} = {init};"));
                    self.bind_int(
                        out,
                        "gor",
                        format!("match {o} {{ Some(n) => n +% 1, None => 0 }}"),
                    );
                } else {
                    let rs = self.fresh("gr");
                    let init = if self.chance(0.7) {
                        format!("Ok<Int, Str>({v})")
                    } else {
                        "Err<Int, Str>(\"e\")".to_string()
                    };
                    out.push(format!("let {rs} = {init};"));
                    self.bind_int(
                        out,
                        "grv",
                        format!("match {rs} {{ Ok(n) => n, Err(_) => 0 }}"),
                    );
                }
            }
            1 => {
                // Generic struct `Wrap<T>` and `Pair<A, B>`, plus `gen_id<T>`.
                self.need("Wrap");
                self.need("Pair");
                self.need("gen_id");
                let w = self.fresh("gw");
                let p = self.fresh("gp");
                out.push(format!("let {w} = Wrap<Int> {{ v: gen_id<Int>({v}) }};"));
                out.push(format!(
                    "let {p} = Pair<Int, Bool> {{ a: {w}.v, b: true }};"
                ));
                self.bind_int(out, "gwr", format!("{p}.a"));
            }
            2 => {
                // Generic `Ord<T>` effect with `IntOrd` handler and `gen_ord<Int>[o]`.
                self.need("IntOrd");
                self.need("gen_ord");
                let a = self.fresh("oa");
                let b = self.fresh("ob");
                let o = self.fresh("ord");
                let r = self.fresh("oc");
                out.push(format!("let {a} = {v};"));
                out.push(format!("let {b} = {v} +% 1;"));
                let g = self.guard();
                self.let_int(
                    out,
                    r,
                    format!("with {o} = IntOrd {{ gen_ord<Int>[{o}](&{a}, &{b}) }}{g}"),
                );
            }
            3 => {
                // Generic `drops {fs}` bound with `File` and `gen_kill<File>[fs]`.
                self.need("File");
                self.need("gen_kill");
                let h = self.fresh("HFs");
                self.items.push(format!(
                    "handler {h} for Fs {{ tail close(fd: Int) {{ event(\"close\") }} }}"
                ));
                let c = self.fresh("fs");
                let g = self.guard();
                if ill {
                    let fk = self.fresh("bad_kill");
                    self.items
                        .push(format!("fn {fk}<T>(x: T) -> Unit {{ destroy x }}"));
                    out.push(format!(
                        "with {c} = {h} {{ {fk}<File>(File {{ fd: {v} }}) }}{g};"
                    ));
                } else {
                    out.push(format!(
                        "with {c} = {h} {{ gen_kill<File>[{c}](File {{ fd: {v} }}) }}{g};"
                    ));
                }
            }
            4 => {
                // Generic homed struct `GBox<N>` in an arena.
                self.need("N");
                self.need("GBox");
                let Some((_, a, _)) = self.hole_arena(out) else {
                    return;
                };
                let gb = self.fresh("gb");
                out.push(format!(
                    "let {gb} = with {a} {{ GBox<N> {{ b: new[{a}.alloc] N {{ x: {v} }} }} }};"
                ));
                if !ill {
                    out.push(format!("destroy {gb};"));
                }
            }
            5 => {
                // Region parameters (`r_alloc<r: region>`, `r_free<r: region>`) and `heap` capabilities.
                self.need("N");
                if self.chance(0.6) {
                    self.need("r_alloc");
                    self.need("r_free");
                    let Some((_, a, _)) = self.hole_arena(out) else {
                        return;
                    };
                    let g = self.guard();
                    let b = self.fresh("rb");
                    let r = self.fresh("rv");
                    out.push(format!(
                        "let {b} = with {a} {{ r_alloc[{a}.alloc]({v}) }}{g};"
                    ));
                    let call = if ill {
                        let fk = self.fresh("bad_rfree");
                        self.items.push(format!(
                            "fn {fk}<r: region, q: region>[f: Free[q]](b: Box[r] N) -> Int {{ let v = b.x; destroy b; v }}"
                        ));
                        format!("{fk}[fr]({b})")
                    } else {
                        format!("r_free[{a}.free]({b})")
                    };
                    self.let_int(out, r, format!("{call}{g}"));
                } else {
                    let Some(al) = self.arena_alloc() else {
                        return;
                    };
                    self.need("heap_alloc");
                    self.need("heap_free");
                    let g = self.guard();
                    let b = self.fresh("hb");
                    let r = self.fresh("hv");
                    out.push(format!("let {b} = heap_alloc[{al}]({v}){g};"));
                    let call = if ill {
                        let fk = self.fresh("bad_hfree");
                        self.items.push(format!(
                            "fn {fk}[f: Free](b: Box[heap] N) -> Int {{ let v = b.x; destroy b; v }}"
                        ));
                        format!("{fk}[fr]({b})")
                    } else {
                        format!("heap_free[fr]({b})")
                    };
                    self.let_int(out, r, format!("{call}{g}"));
                }
            }
            6 => {
                // Declared signature origins (`-> &{a} Int`, right and wrong).
                let x = self.fresh("ox");
                let r = self.fresh("or");
                out.push(format!("let {x} = {v};"));
                let g = self.guard();
                let first = if ill {
                    let fl = self.fresh("bad_orig");
                    self.items
                        .push(format!("fn {fl}(a: &Int, b: &Int) -> &{{a}} Int {{ b }}"));
                    fl
                } else {
                    self.need("sig_first");
                    "sig_first".to_string()
                };
                self.let_int(
                    out,
                    r,
                    format!("{{ let y = {v} +% 1; *{first}(&{x}, &y) }}{g}"),
                );
            }
            7 => {
                // Region-polymorphic callback `for<r: region> fn[a: Alloc[r]](&L[r]) -> Int`. The
                // closure's binder may be spelled like an owner in scope: it is a new region,
                // so storing the argument where the owner's region is expected is W-Type.
                let Some(al) = self.arena_alloc() else {
                    return;
                };
                self.need("N");
                self.need("L");
                let fn_name = self.fresh("run_rpoly");
                self.items.push(format!(
                    "fn {fn_name}[al: Alloc](cb: for<r: region> fn[a: Alloc[r]](&L[r]) -> Int) -> Int {{ let s = arena[al](); with s {{ let l = L {{ to: alloc_ref(s, N {{ x: {v} }}) }}; cb[s.alloc](&l) }} }}"
                ));
                let shadowed = if self.chance(0.4) {
                    self.hole_arena(out).and_then(|(_, _, n)| n)
                } else {
                    None
                };
                let g = self.guard();
                let r = self.fresh("rpv");
                let Some(s) = shadowed else {
                    self.let_int(
                        out,
                        r,
                        format!(
                            "{fn_name}[{al}](for<r: region>[a: Alloc[r]] |l: &L[r]| -> Int {{ let b = new[a] N {{ x: l.to.x }}; let n = b.x; forget b; n }}){g}"
                        ),
                    );
                    return;
                };
                let o = self.fresh("rpo");
                out.push(format!(
                    "let {o} = Some<Ref[{s}] N>(alloc_ref({s}, N {{ x: {v} }}));"
                ));
                let body = if ill {
                    format!("{o} = Some<Ref[{s}] N>(l.to); 0")
                } else {
                    "let b = new[a] N { x: l.to.x }; let n = b.x; forget b; n".to_string()
                };
                out.push(format!(
                    "let {r} = {fn_name}[{al}](for<{s}: region>[a: Alloc[{s}]] |l: &L[{s}]| -> Int {{ {body} }}){g};"
                ));
                self.bind_int(
                    out,
                    "rpw",
                    format!("{r} +% match {o} {{ Some(p) => p.x, None => 0 }}"),
                );
            }
            8 => {
                // Nested instances beside a struct named like one (`Pair<One<Int>, Int>`,
                // `Pair<One_Int, Int>`), or a `!` payload bound in a dead arm and used at
                // another type (decisions 249–250).
                let r = self.fresh("nr");
                let init = if self.chance(0.5) {
                    self.need("Pair");
                    self.need("One");
                    self.need("One_Int");
                    let p = self.fresh("np");
                    let q = self.fresh("nq");
                    out.push(format!(
                        "let {p} = Pair<One<Int>, Int> {{ a: One<Int> {{ a: {v} }}, b: 2 }};"
                    ));
                    out.push(format!(
                        "let {q} = Pair<One_Int, Int> {{ a: One_Int {{ a: 10, b: 20, c: {v} }}, b: 40 }};"
                    ));
                    format!("{q}.a.c +% {q}.b +% {p}.a.a +% {p}.b")
                } else {
                    self.need("Dead");
                    let e = self.fresh("ne");
                    out.push(format!("let {e} = Here({v});"));
                    format!("match {e} {{ Gone(x) => {{ let s: Str = x; x.f }}, Here(n) => n }}")
                };
                self.let_int(out, r, init);
            }
            9 => {
                // `with` at a region-typed effect argument (`HRGet<a: region> for RGet<Ref[a] N>`),
                // also handed to `rg_take<q: region>[g: RGet<Ref[q] N>]`, whose call takes `q`
                // from the capability: the op result names the arena, so it must not outlive it;
                // or a default naming an earlier parameter (`Pick<A, B = A>` at `Pick<Int>`)
                // through a generic caller.
                let g = self.guard();
                let r = self.fresh("rgv");
                let init = if self.chance(0.6) {
                    let Some(al) = self.arena_alloc() else {
                        return;
                    };
                    self.need("HRGet");
                    self.need("rg_take");
                    let m = self.fresh("rg");
                    let Some((_, a, _)) = self.hole_arena(out) else {
                        return;
                    };
                    if ill {
                        let s = self.fresh("rgs");
                        format!(
                            "{{ let {s} = arena[{al}](); let q = with {m} = HRGet(alloc_ref({s}, N {{ x: {v} }})) {{ rg_take[{m}]() }}; destroy {s}; q.x }}"
                        )
                    } else {
                        format!(
                            "with {m} = HRGet(alloc_ref({a}, N {{ x: {v} }})) {{ {m}.get().x +% rg_take[{m}]().x }}"
                        )
                    }
                } else {
                    self.need("IntPick");
                    self.need("gen_pick");
                    let p = self.fresh("pk");
                    format!("with {p} = IntPick {{ gen_pick<Int>[{p}]({v}) }}")
                };
                self.let_int(out, r, format!("{init}{g}"));
            }
            _ => {
                // Generic `Option<G>` or `Option<Tok>` with structural kinds, or recursion
                // through type arguments, all picked by one draw.
                let k = self.rng.below(12);
                if k >= 9 {
                    self.generic_recursion(out, &v, ill, k - 9);
                } else if k.is_multiple_of(2) {
                    self.need("G");
                    let og = self.fresh("og");
                    out.push(format!("let {og} = Some<G>(G {{ n: {v} }});"));
                    if !ill {
                        out.push(format!("destroy {og};"));
                    }
                } else {
                    self.need("Tok");
                    let ot = self.fresh("ot");
                    out.push(format!("let {ot} = Some<Tok>(Tok {{ n: {v} }});"));
                    if ill {
                        out.push(format!("match {ot} {{ Some(_) => (), None => () }};"));
                    } else {
                        out.push(format!(
                            "match {ot} {{ Some(tk) => finish(tk), None => () }};"
                        ));
                    }
                }
            }
        }
    }

    /// A `T: copy` value captured by a task of a `TExec` the helper installs and handed twice
    /// to a callback, the helper writing region storage beside it after `yield_now()`
    /// (decision 254); sloppy variants instantiate `T` at writers. Called among the task
    /// executor statements, outside the native slice.
    pub(super) fn copy_spawn_stmt(&mut self, out: &mut Vec<String>) {
        let (Some(al), Some(th)) = (self.cap(CapK::Alloc), self.root_cap(CapK::Threads)) else {
            return;
        };
        self.need("TExec");
        let v = self.simple_int().code;
        let ill = self.chance(self.sloppy);
        let f = self.fresh("par_copy");
        self.items.push(format!(
            "fn {f}<T: copy portable, q: region>[th: Threads, al: Alloc](x: T, y: Ref[q] N, cb: fn(T, T) -> Int portable) -> Int {{ with n = TExec[th](slots[al]()) {{ n.yield_now(); n.spawn(|| -> Unit {{ let k = cb(x, x); () }}); y.x = 3; cb(x, x) }} }}"
        ));
        self.need("N");
        let (_, a, rn) = self.hole_arena(out).expect("an Alloc is visible");
        let h = self.fresh("ch");
        let x = self.fresh("cx");
        out.push(format!("let {x} = {v};"));
        out.push(format!("let {h} = alloc_ref({a}, N {{ x: {x} }});"));
        let n = format!("{th}, {al}");
        let call = match (ill, self.rng.below(3), rn) {
            (true, 1, Some(rn)) => format!(
                "{f}<Ref[{rn}] N>[{n}]({h}, {h}, |p: Ref[{rn}] N, q: Ref[{rn}] N| -> Int {{ p.x +% q.x }})"
            ),
            (true, ..) => format!(
                "{f}<&mut Int>[{n}](&mut {x}, {h}, |p: &mut Int, q: &mut Int| -> Int {{ *p = *q +% 1; *p }})"
            ),
            (false, 0, _) => {
                format!("{f}<&Int>[{n}](&{x}, {h}, |p: &Int, q: &Int| -> Int {{ *p +% *q }})")
            }
            (false, 1, _) => {
                format!("{f}<Int>[{n}]({x}, {h}, |p: Int, q: Int| -> Int {{ p +% q }})")
            }
            (false, ..) => format!(
                "{f}<f64>[{n}](nearest<Int, f64>({x}), {h}, |p: f64, q: f64| -> Int {{ from<i8, Int>(sat<f64, i8>(fadd(p, q))) }})"
            ),
        };
        let g = self.guard();
        self.bind_int(out, "cr", format!("{call}{g}"));
    }

    /// A struct holding itself through `Option`, `Mutex` or a generic field, inline (W-Type
    /// clause 5) or behind an `Rc`; a generic function calling itself at a larger (W-Type
    /// clause 13) or the same type argument; a nested instance `Cell1<Cell1<G>>` whose inner
    /// glue makes it need destruction (W-ExplicitDrop). `shape` picks the form; the statement
    /// count so far picks the container.
    fn generic_recursion(&mut self, out: &mut Vec<String>, v: &str, ill: bool, shape: usize) {
        let r = self.fresh("grec");
        match shape {
            0 => {
                let s = self.fresh("Rec");
                let inner = if ill { s.clone() } else { format!("Rc[_] {s}") };
                let none = format!("None<{inner}>()");
                let (ty, val) = match out.len() % 3 {
                    0 => (format!("Option<{inner}>"), none),
                    1 => {
                        self.need("GW");
                        let ty = format!("GW<Option<{inner}>>");
                        (ty.clone(), format!("{ty} {{ v: {none} }}"))
                    }
                    _ => (format!("Mutex[Option<{inner}>]"), format!("mutex({none})")),
                };
                self.items
                    .push(format!("struct {s}: forget {{ x: Int, next: {ty} }}"));
                let t = self.fresh("gt");
                out.push(format!("let {t} = {s} {{ x: {v}, next: {val} }};"));
                out.push(format!("let {r} = {t}.x;"));
            }
            1 => {
                let f = self.fresh("polyrec");
                let (targ, arg) = if ill {
                    ("Option<T>", "Some<T>(x)")
                } else {
                    ("T", "x")
                };
                self.items.push(format!(
                    "fn {f}<T: copy>(n: Int, x: T) -> Int {{ if n <= 0 {{ 0 }} else {{ 1 +% {f}<{targ}>(n -% 1, {arg}) }} }}"
                ));
                out.push(format!("let {r} = {f}<Int>(2, {v});"));
            }
            _ => {
                self.need("G");
                self.need("Cell1");
                let w = self.fresh("gn");
                out.push(format!(
                    "let {w} = Cell1<Cell1<G>> {{ v: Cell1<G> {{ v: G {{ n: {v} }} }} }};"
                ));
                out.push(format!("let {r} = {w}.v.v.n;"));
                if !ill {
                    out.push(format!("destroy {w};"));
                }
            }
        }
        self.declare(r, Ty::Int, Deps::new());
    }

    /// Fixed-width integers, conversions (`from`, `try_from`, `wrap`, `sat`), wrapping/saturating/
    /// checked arithmetic, and trapping built-ins (`add[p]`, `sub[p]`, `mul[p]`, `div[p]`, `rem[p]`,
    /// `unwrap<T>[p]`, `expect<T>[p]`) under catching and fatal `Panic` handlers (WP2b); byte
    /// windows (`word_stmt`) and overlapping raw moves (`raw_move_stmt`).
    fn fixed_int_stmt(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(self.sloppy);
        match self.rng.below(9) {
            7 => self.word_stmt(out),
            8 => self.raw_move_stmt(out),
            0 => {
                // Wrapping (`+%`, `-%`, `*%`) and saturating arithmetic, plus `from`/`wrap`/`sat`.
                let a = self.fresh("fa");
                let b = self.fresh("fb");
                let c = self.fresh("fc");
                let lit = self.rng.pick(&["0", "1", "42", "200", "255"]);
                out.push(format!("let {a}: u8 = {lit};"));
                out.push(format!("let {b} = saturating_add({a}, 10u8);"));
                if ill && self.chance(0.5) {
                    // R-IntLit or R-Convert or R-PanicSite:
                    match self.rng.below(3) {
                        0 => out.push(format!("let {c}: u8 = 300;")),
                        1 => out.push(format!("let {c} = from<u32, u8>(500u32);")),
                        _ => out.push(format!("let {c} = {a} +% {b};")),
                    }
                } else {
                    out.push(format!(
                        "let {c}: u32 = (from<u8, u32>({a}) +% from<u8, u32>({b})) *% 3 -% 1;"
                    ));
                    let d = self.fresh("fd");
                    out.push(format!(
                        "let {d} = wrap<u32, u8>({c}) +% sat<u32, u8>({c});"
                    ));
                }
            }
            1 => {
                // `checked_*` and `try_from` returning `Option<T>`.
                let x = self.fresh("cx");
                let y = self.fresh("cy");
                let lit = self.rng.pick(&["10u16", "250u16", "300u16"]);
                let op = self.rng.pick(&[
                    "checked_add",
                    "checked_sub",
                    "checked_mul",
                    "checked_div",
                    "checked_rem",
                ]);
                let rhs = self.rng.pick(&["0u16", "2u16", "100u16"]);
                out.push(format!("let {x} = {op}({lit}, {rhs});"));
                out.push(format!(
                    "let {y}: u8 = match {x} {{ Some(v) => match try_from<u16, u8>(v) {{ Some(b) => b, None => sat<u16, u8>(v) }}, None => 0 }};"
                ));
            }
            2 | 3 => {
                // Trapping built-ins under a catching `raise` `Panic` handler.
                let h = self.fresh("CatchP");
                let p = self.fresh("p");
                self.catch_panic(&h, "caught", "0u8");
                let op = self.rng.pick(&["add", "sub", "mul", "div", "rem"]);
                let (lhs, rhs) = match op {
                    "div" | "rem" => self.rng.pick(&[("10u8", "0u8"), ("20u8", "3u8")]),
                    "sub" => self.rng.pick(&[("2u8", "5u8"), ("10u8", "3u8")]),
                    _ => self.rng.pick(&[("250u8", "20u8"), ("10u8", "20u8")]),
                };
                let g = self.guard();
                let r = self.fresh("tr");
                if ill && self.chance(0.5) {
                    // Missing capability `[p]` -> R-PanicSite.
                    out.push(format!("let {r} = {op}({lhs}, {rhs});"));
                } else {
                    out.push(format!(
                        "let {r} = with {p} = {h} {{ {op}[{p}]({lhs}, {rhs}) }}{g};"
                    ));
                }
            }
            4 => {
                // `unwrap<T>[p]` and `expect<T>[p]` under catching or fatal `Panic`.
                let h = self.fresh("CatchU");
                let p = self.fresh("pu");
                self.catch_panic(&h, "unwrap_none", "0u32");
                let opt = if self.chance(0.6) {
                    "Some<u32>(7u32)"
                } else {
                    "None<u32>"
                };
                let call = if self.chance(0.5) {
                    format!("unwrap<u32>[{p}]({opt})")
                } else {
                    format!("expect<u32>[{p}]({opt}, \"missing\")")
                };
                let g = self.guard();
                let r = self.fresh("ur");
                out.push(format!("let {r} = with {p} = {h} {{ {call} }}{g};"));
            }
            5 => {
                // Bitwise built-ins, shifts (trapping under root `pn: Panic`, or proved on literal amounts),
                // Int `div`/`rem`, and Int conversions (`from` lossless, `try_from` as `Option`, `wrap`, `sat`).
                let x = self.fresh("bx");
                match self.rng.below(4) {
                    0 => {
                        let op = self.rng.pick(&["bit_and", "bit_or", "bit_xor"]);
                        let (a, b) = self.rng.pick(&[("240u8", "60u8"), ("255u8", "15u8")]);
                        out.push(format!("let {x} = {op}({a}, {b});"));
                        let y = self.fresh("bn");
                        out.push(format!("let {y} = bit_not({a});"));
                    }
                    1 => {
                        let Some(pn) = self.cap(CapK::Panic) else {
                            return;
                        };
                        let op = self.rng.pick(&["shl", "shr"]);
                        let (a, n) =
                            self.rng
                                .pick(&[("1u8", "3u8"), ("200u8", "2u8"), ("200u8", "9u8")]);
                        let g = self.guard();
                        out.push(format!("let {x} = {op}[{pn}]({a}, {n}){g};"));
                    }
                    2 => {
                        let op = self.rng.pick(&["shl_proved", "shr_proved"]);
                        out.push(format!("let {x} = {op}(1u8, 3u8);"));
                    }
                    _ => {
                        let Some(pn) = self.cap(CapK::Panic) else {
                            return;
                        };
                        let op = self.rng.pick(&["div", "rem"]);
                        out.push(format!("let {x} = {op}[{pn}](10, 3);"));
                        let y = self.fresh("cv");
                        out.push(format!(
                            "let {y}: u8 = match try_from<Int, u8>(300) {{ Some(b) => b, None => sat<Int, u8>(300) }};"
                        ));
                        let z = self.fresh("cw");
                        out.push(format!("let {z}: u8 = wrap<Int, u8>(from<u8, Int>(7u8));"));
                    }
                }
            }
            _ => {
                if self.chance(0.5) {
                    return self.pool_stmt(out);
                }
                // Trapping built-in under `PanicIsFatal` or root `pn: Panic` (terminal: no A edge).
                let Some(pn) = self.cap(CapK::Panic) else {
                    return;
                };
                let op = self.rng.pick(&["add", "sub", "mul", "div", "rem"]);
                let (lhs, rhs) = if self.chance(0.75) {
                    ("10i32", "2i32")
                } else {
                    ("10i32", "0i32")
                };
                let g = self.guard();
                let r = self.fresh("fr");
                out.push(format!("let {r} = {op}[{pn}]({lhs}, {rhs}){g};"));
            }
        }
    }

    /// A literal of the fixed-width integer type `t` (`WORDS`): random bits under its width,
    /// a signed one now and then negative (`0iN -% k`).
    fn word_lit(&mut self, t: &str, bytes: usize) -> String {
        let mut x: u64 = 0;
        for _ in 0..4 {
            x = (x << 16) | self.rng.below(1 << 16) as u64;
        }
        let bits = 8 * bytes as u32;
        let x = if bits == 64 {
            x
        } else {
            x & ((1u64 << bits) - 1)
        };
        if t.starts_with('i') {
            let pos = x >> 1;
            if self.chance(0.4) {
                format!("(0{t} -% {}{t})", pos.max(1))
            } else {
                format!("{pos}{t}")
            }
        } else {
            format!("{x}{t}")
        }
    }

    /// Byte windows (decision 3899): a `Array[n] u8` with some bytes set, `store_be`/`store_le` of
    /// a fixed-width literal at a constant offset (`T` written or inferred from the operand),
    /// then `load_be`/`load_le` read back at constant offsets in the proved form, through a
    /// `slice` view, at a runtime offset under a guard (`at <= len - size`, proved) or through
    /// `[p]` with a catching `Panic` (which an out-of-range offset raises), and
    /// `str_load_be`/`str_load_le` of a `Str` local the same two ways; each read weighted into
    /// an `Int`. The sloppy neighbours: a constant window past the end (R-EntryFact), `Int` as
    /// `T` or a store through a shared view (W-Type).
    fn word_stmt(&mut self, out: &mut Vec<String>) {
        let ill = self.chance(self.sloppy);
        let n = self.rng.pick(&[8usize, 10, 12, 16]);
        let b = self.fresh("wb");
        out.push(format!("let {b}: Array[{n}] u8 = array_repeat(0u8, {n});"));
        let base = self.rng.below(256);
        for j in 0..n {
            if self.chance(0.6) {
                out.push(format!(
                    "byte_set(array_view_mut(&mut {b}), {j}, {}u8);",
                    (base + 37 * j + 1) % 256
                ));
            }
        }
        let ord = |g: &mut Self| g.rng.pick(&["be", "le"]);
        for _ in 0..self.rng.below(3) {
            let (t, s) = self.rng.pick(&WORDS);
            let at = self.rng.below(n - s + 1);
            let v = self.word_lit(t, s);
            let o = ord(self);
            let targ = if self.chance(0.5) {
                format!("<{t}>")
            } else {
                String::new()
            };
            out.push(format!(
                "store_{o}{targ}(array_view_mut(&mut {b}), {at}, {v});"
            ));
        }
        let mut sum = Vec::new();
        let mut weight = 1u64;
        let mut push = |sum: &mut Vec<String>, t: &str, e: String| {
            sum.push(format!("wrap<{t}, Int>({e}) *% {weight}"));
            weight = weight * 7 + 2;
        };
        for _ in 0..1 + self.rng.below(3) {
            let (t, s) = self.rng.pick(&WORDS);
            let at = self.rng.below(n - s + 1);
            let o = ord(self);
            push(
                &mut sum,
                t,
                format!("load_{o}<{t}>(array_view(&{b}), {at})"),
            );
        }
        if self.chance(0.3)
            && let Some(pn) = self.cap(CapK::Panic)
            && self.obligations().is_empty()
        {
            // A view of a constant range: within it, the `[p]` form cannot trap.
            let (t, s) = self.rng.pick(&WORDS);
            let lo = self.rng.below(n - s + 1);
            let o = ord(self);
            push(
                &mut sum,
                t,
                format!("load_{o}<{t}>[{pn}](slice(array_view(&{b}), {lo}, {n}), 0)"),
            );
        }
        let x = self.simple_int().code;
        let at = self.fresh("wat");
        out.push(format!("let {at} = wrap<Int, usize>({x});"));
        if self.chance(0.5) {
            let (t, s) = self.rng.pick(&WORDS);
            let o = ord(self);
            push(
                &mut sum,
                t,
                format!(
                    "if {s}usize <= bytes_len(array_view(&{b})) {{ if {at} <= sub_proved(bytes_len(array_view(&{b})), {s}usize) {{ load_{o}<{t}>(array_view(&{b}), {at}) }} else {{ 0{t} }} }} else {{ 0{t} }}"
                ),
            );
        } else {
            let (t, _) = self.rng.pick(&WORDS);
            let o = ord(self);
            let (h, p) = (self.fresh("CatchW"), self.fresh("pw"));
            self.catch_panic(&h, "window", &format!("3{t}"));
            let g = self.guard();
            let r = self.fresh("wr");
            out.push(format!(
                "let {r} = with {p} = {h} {{ load_{o}<{t}>[{p}](array_view(&{b}), {at}) }}{g};"
            ));
            push(&mut sum, t, r);
        }
        if self.chance(0.5) {
            let len = 2 + self.rng.below(9);
            let text: String = (0..len)
                .map(|_| char::from(b'A' + self.rng.below(26) as u8))
                .collect();
            let s = self.fresh("ws");
            out.push(format!("let {s} = \"{text}\";"));
            let (t, w) = self.rng.pick(&WORDS);
            let o = ord(self);
            let x = self.simple_int().code;
            // A local, so the guard's fact names it (R-EntryFact clause 1).
            let k = self.fresh("wsat");
            out.push(format!("let {k} = wrap<Int, usize>({x});"));
            if self.chance(0.5) {
                push(
                    &mut sum,
                    t,
                    format!(
                        "if {w}usize <= str_len({s}) {{ if {k} <= sub_proved(str_len({s}), {w}usize) {{ str_load_{o}<{t}>({s}, {k}) }} else {{ 0{t} }} }} else {{ 0{t} }}"
                    ),
                );
            } else {
                let (h, p) = (self.fresh("CatchS"), self.fresh("ps"));
                self.catch_panic(&h, "str window", &format!("5{t}"));
                let g = self.guard();
                let r = self.fresh("wr");
                let at = self.rng.below(len);
                out.push(format!(
                    "let {r} = with {p} = {h} {{ str_load_{o}<{t}>[{p}]({s}, {at}) }}{g};"
                ));
                push(&mut sum, t, r);
            }
        }
        if ill {
            let bad = self.fresh("bad");
            match self.rng.below(3) {
                0 => {
                    let (t, s) = self.rng.pick(&WORDS[2..]);
                    let at = n - s + 1 + self.rng.below(s - 1);
                    out.push(format!("let {bad} = load_{}<{t}>(&{b}, {at});", ord(self)));
                }
                1 => out.push(format!("let {bad} = load_{}<Int>(&{b}, 0);", ord(self))),
                _ => out.push(format!("store_{}(&{b}, 0, 5u16);", ord(self))),
            }
        }
        self.bind_int(out, "wv", sum.join(" +% "));
    }

    /// `ptr_move` (decision 3900) in a helper over raw slots of the root heap (or a fresh
    /// pool): `n` slots of `Int` or of a `forget` struct written, one or two overlapping moves
    /// up or down (for the struct, the source slots the move left uninitialised written again),
    /// then every slot read back weighted by its index. The sloppy neighbours call `ptr_move`
    /// outside `unsafe`, or read a moved-out struct slot there (R-UnsafeScope; raw unchecked).
    fn raw_move_stmt(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.cap(CapK::Alloc) else {
            return;
        };
        let ill = self.chance(self.sloppy);
        let n = 3 + self.rng.below(4);
        let copy = self.chance(0.6);
        let (f, st) = (self.fresh("pmv"), self.fresh("PmS"));
        let ty = if copy {
            "Int".to_string()
        } else {
            self.items.push(format!("struct {st}: forget {{ v: Int }}"));
            st.clone()
        };
        let mk = |v: &str| match copy {
            true => v.to_string(),
            false => format!("{st} {{ v: {v} }}"),
        };
        let rd = |p: &str| match copy {
            true => format!("ptr_read({p})"),
            false => format!("ptr_read({p}).v"),
        };
        let slot = |j: usize| format!("ptr_offset(b, {j}usize)");
        let mut body = Vec::new();
        for j in 0..n {
            body.push(format!(
                "ptr_write({}, {});",
                slot(j),
                mk(&format!("k +% {}", j * 3 + 1))
            ));
        }
        // Which slots hold a value: all for `Int`.
        let mut init = vec![true; n];
        let moves = if copy { 1 + self.rng.below(2) } else { 1 };
        for _ in 0..moves {
            let len = 1 + self.rng.below(n - 1);
            let s = self.rng.below(n - len + 1);
            // Overlapping mostly: the destination one or two slots up or down.
            let t = if self.chance(0.8) {
                let d = 1 + self.rng.below(2);
                let up = self.chance(0.5);
                if up && s + d + len <= n {
                    s + d
                } else if s >= d {
                    s - d
                } else {
                    (s + d).min(n - len)
                }
            } else {
                self.rng.below(n - len + 1)
            };
            body.push(format!("ptr_move({}, {}, {len}usize);", slot(s), slot(t)));
            if !copy {
                for (j, held) in init.iter_mut().enumerate().skip(s).take(len) {
                    if !(t..t + len).contains(&j) {
                        *held = false;
                    }
                }
            }
        }
        let vacated: Vec<usize> = (0..n).filter(|&j| !init[j]).collect();
        let bad_read = ill && !vacated.is_empty() && self.chance(0.5);
        let bad_move = ill && !bad_read;
        let mut tail = Vec::new();
        // The sloppy read takes a moved-out slot, left so.
        let unread = if bad_read {
            let j = vacated[self.rng.below(vacated.len())];
            tail.push(format!("let z = {};", rd(&slot(j))));
            Some(j)
        } else {
            None
        };
        for &j in vacated.iter().filter(|&&j| Some(j) != unread) {
            body.push(format!(
                "ptr_write({}, {});",
                slot(j),
                mk(&format!("k +% {}", 50 + j))
            ));
        }
        if bad_move {
            tail.push(format!("ptr_move({}, {}, 1usize);", slot(0), slot(1)));
        }
        let reads: Vec<String> = (0..n)
            .map(|j| format!("{} *% {}", rd(&slot(j)), 10u64.pow(j as u32)))
            .collect();
        self.items.push(format!(
            "fn {f}[c: Alloc](k: Int) -> Int {{\n    \
             let b = alloc_raw<{ty}>[c]({n}usize);\n    \
             unsafe {{ {} }};\n    \
             {}\n    \
             let r = unsafe {{ {} }};\n    \
             unsafe {{ free_raw[c](b, {n}usize) }};\n    \
             r\n}}",
            body.join(" "),
            tail.join(" "),
            reads.join(" +% ")
        ));
        let v = self.simple_int().code;
        let call = if self.chance(0.3) {
            let pf = self.fresh("pmpool");
            self.items.push(format!(
                "fn {pf}[al: Alloc](k: Int) -> Int {{ let pl = pool[al](); let r = with pl {{ {f}[pl.alloc](k) }}; destroy pl; r }}"
            ));
            format!("{pf}[{al}]({v})")
        } else {
            format!("{f}[{al}]({v})")
        };
        let g = self.guard();
        self.bind_int(out, "pm", format!("{call}{g}"));
    }

    /// Pool regions (`pool[alloc]()`, `Gen[r] T`, `gen_new`, `gen_get[pa]`, `gen_set[pa]`,
    /// `gen_free[pa]`, `gen_live`), including stale handles, foreign handles, and homed links (WP5b).
    fn pool_stmt(&mut self, out: &mut Vec<String>) {
        let Some(al) = self.arena_alloc() else {
            return;
        };
        let v = self.simple_int().code;
        let ill = self.chance(self.sloppy);
        match self.rng.below(6) {
            0 | 1 => {
                // Random sequence of `gen_new`, `gen_get`, `gen_set`, `gen_free`, `gen_live`
                // under a catching `Panic` handler (including stale-handle reads/frees).
                self.need("P");
                self.need("Fixed");
                let h = self.fresh("CatchGen");
                let fn_name = self.fresh("pool_ops");
                let pa = self.fresh("pa");
                let pl = self.fresh("pl");
                let g1 = self.fresh("g");
                let g2 = self.fresh("g");
                let r = self.fresh("pr");
                let gd = self.guard();
                self.catch_panic(&h, "stale", "P { x: 0 }");
                if ill && self.chance(0.5) {
                    // Missing `[pa]` capability on a stale handle (R-GenCheck, generation monitor)
                    // or `gen_new` on an arena.
                    let Some(pn) = self.cap(CapK::Panic) else {
                        return;
                    };
                    out.push(format!("let {pl} = pool[{al}]();"));
                    out.push(format!("let {g1} = gen_new({pl}, P {{ x: {v} }});"));
                    out.push(format!("let {g2} = gen_new({pl}, P {{ x: {v} +% 1 }});"));
                    match self.rng.below(4) {
                        0 => out.push(format!(
                            "let _ = gen_free[{pn}]({pl}, {g1}); let {r} = gen_get({g1}).x;"
                        )),
                        1 => out.push(format!(
                            "let _ = gen_free[{pn}]({pl}, {g1}); let {r} = gen_set({g1}, P {{ x: 9 }}).x;"
                        )),
                        2 => out.push(format!(
                            "let _ = gen_free[{pn}]({pl}, {g1}); let {r} = gen_free({pl}, {g1}).x;"
                        )),
                        _ => {
                            let (_, a, _) = self.hole_arena(out).expect("an Alloc is visible");
                            out.push(format!("let {r} = gen_new({a}, P {{ x: 1 }});"));
                        }
                    }
                    out.push(format!("destroy {pl};"));
                } else {
                    let stale_op = match self.rng.below(3) {
                        0 => format!("gen_get[{pa}]({g1})"),
                        1 => format!("gen_set[{pa}]({g1}, P {{ x: 9 }})"),
                        _ => format!("gen_free[{pa}]({pl}, {g1})"),
                    };
                    self.items.push(format!(
                        "fn {fn_name}(x: Int) -> Int {{ with al = Fixed(array_repeat(0u8, 65536), 0usize) {{ let {pl} = pool[al](); let {g1} = gen_new({pl}, P {{ x: x }}); let {g2} = gen_new({pl}, P {{ x: x +% 1 }}); let v = with {pa} = {h} {{ let old = gen_set[{pa}]({g1}, P {{ x: x +% 2 }}); let freed = gen_free[{pa}]({pl}, {g1}); let g3 = gen_new({pl}, P {{ x: old.x +% freed.x }}); let s = if gen_live({pl}, {g1}) {{ gen_get[{pa}]({g1}) }} else {{ {stale_op} }}; let cur = gen_get[{pa}]({g2}); s.x +% cur.x +% gen_get[{pa}](g3).x }}; destroy {pl}; v }} }}"
                    ));
                    self.let_int(out, r, format!("{fn_name}({v}){gd}"));
                }
            }
            2 => {
                // Pool holding `destruct` values (`G` or `File`), some freed early and some
                // destroyed by `destroy pl` in reverse allocation order.
                self.need("G");
                self.need("Fixed");
                let Some(pn) = self.cap(CapK::Panic) else {
                    return;
                };
                let pl = self.fresh("pl");
                let g1 = self.fresh("g");
                let g2 = self.fresh("g");
                let gd = self.guard();
                if ill {
                    out.push(format!("let {pl} = pool[{al}]();"));
                    out.push(format!("let {g1} = gen_new({pl}, G {{ n: {v} }});"));
                    out.push(format!("let {g2} = gen_new({pl}, G {{ n: {v} +% 1 }});"));
                    out.push(format!("let v1 = gen_free[{pn}]({pl}, {g1}){gd};"));
                    out.push("destroy v1;".into());
                } else {
                    let fn_name = self.fresh("pool_destruct");
                    self.items.push(format!(
                        "fn {fn_name}[pn: Panic](x: Int) -> Unit {{ with al = Fixed(array_repeat(0u8, 65536), 0usize) {{ let {pl} = pool[al](); let {g1} = gen_new({pl}, G {{ n: x }}); let {g2} = gen_new({pl}, G {{ n: x +% 1 }}); let v1 = gen_free[pn]({pl}, {g1}); destroy v1; let old = gen_set[pn]({g2}, G {{ n: x +% 2 }}); destroy old; destroy {pl} }} }}"
                    ));
                    out.push(format!("{fn_name}[{pn}]({v}){gd};"));
                }
            }
            3 => {
                // Foreign handle passed to another pool (`gen_free` or `gen_live`).
                self.need("P");
                self.need("Fixed");
                let Some(pn) = self.cap(CapK::Panic) else {
                    return;
                };
                let p1 = self.fresh("pl");
                let p2 = self.fresh("pl");
                let g1 = self.fresh("g");
                let g2 = self.fresh("g");
                if ill {
                    out.push(format!("let {p1} = pool[{al}]();"));
                    out.push(format!("let {p2} = pool[{al}]();"));
                    out.push(format!("let {g1} = gen_new({p1}, P {{ x: {v} }});"));
                    out.push(format!("let {g2} = gen_new({p2}, P {{ x: {v} +% 1 }});"));
                    if self.chance(0.5) {
                        out.push(format!("let _ = gen_free[{pn}]({p2}, {g1});"));
                    } else {
                        out.push(format!("let _ = gen_live({p2}, {g1});"));
                    }
                    out.push(format!("destroy {p2};"));
                    out.push(format!("destroy {p1};"));
                } else {
                    let fn_name = self.fresh("pool_pair");
                    let r = self.fresh("plv");
                    let gd = self.guard();
                    self.items.push(format!(
                        "fn {fn_name}[pn: Panic](x: Int) -> Int {{ with al = Fixed(array_repeat(0u8, 65536), 0usize) {{ let {p1} = pool[al](); let {p2} = pool[al](); let {g1} = gen_new({p1}, P {{ x: x }}); let {g2} = gen_new({p2}, P {{ x: x +% 1 }}); let v = if gen_live({p1}, {g1}) {{ if gen_live({p2}, {g2}) {{ gen_get[pn]({g1}).x +% gen_get[pn]({g2}).x }} else {{ 0 }} }} else {{ 0 }}; destroy {p2}; destroy {p1}; v }} }}"
                    ));
                    self.let_int(out, r, format!("{fn_name}[{pn}]({v}){gd}"));
                }
            }
            4 => {
                // Homed struct with `Option<Gen[home] Node>` link in a pool.
                self.need("Fixed");
                let nd = self.fresh("PNode");
                let fn_name = self.fresh("pool_list");
                self.items.push(format!(
                    "struct {nd}: forget copy {{ val: Int, next: Option<Gen[home] {nd}> }}"
                ));
                let Some(pn) = self.cap(CapK::Panic) else {
                    return;
                };
                let pl = self.fresh("pl");
                let a = self.fresh("ga");
                let b = self.fresh("gb");
                let r = self.fresh("lnv");
                let gd = self.guard();
                self.items.push(format!(
                    "fn {fn_name}[pn: Panic](x: Int) -> Int {{ with al = Fixed(array_repeat(0u8, 65536), 0usize) {{ let {pl} = pool[al](); let {a} = gen_new({pl}, {nd} {{ val: x, next: None<Gen[{pl}] {nd}> }}); let {b} = gen_new({pl}, {nd} {{ val: x +% 1, next: Some<Gen[{pl}] {nd}>({a}) }}); let v = match gen_get[pn]({b}).next {{ Some(nx) => gen_get[pn](nx).val, None => 0 }}; destroy {pl}; v }} }}"
                ));
                self.let_int(out, r, format!("{fn_name}[{pn}]({v}){gd}"));
            }
            _ => {
                // Sloppy: escaping a `Gen` handle past its pool's scope, or peer `get` in drop glue.
                self.need("P");
                self.need("Fixed");
                let Some(pn) = self.cap(CapK::Panic) else {
                    return;
                };
                if ill && self.chance(0.5) {
                    let g = self.fresh("gesc");
                    out.push(format!(
                        "let {g} = {{ let pl = pool[{al}](); let h = gen_new(pl, P {{ x: {v} }}); destroy pl; h }};"
                    ));
                    out.push(format!("let _ = gen_get[{pn}]({g});"));
                } else {
                    let fn_name = self.fresh("pool_get");
                    let pl = self.fresh("pl");
                    let g = self.fresh("gh");
                    let r = self.fresh("gv");
                    let gd = self.guard();
                    self.items.push(format!(
                        "fn {fn_name}[pn: Panic](x: Int) -> Int {{ with al = Fixed(array_repeat(0u8, 65536), 0usize) {{ let {pl} = pool[al](); let {g} = gen_new({pl}, P {{ x: x }}); let v = gen_get[pn]({g}).x; destroy {pl}; v }} }}"
                    ));
                    self.let_int(out, r, format!("{fn_name}[{pn}]({v}){gd}"));
                }
            }
        }
    }

    // ------------------------------------------------------------ consts

    /// A `const` of type `k`: an existing one, or a new item whose initialiser nests up to
    /// `depth` levels of other `const`s, helper calls, facts and byte array.
    fn const_of(&mut self, k: KTy, depth: u32) -> usize {
        let have: Vec<usize> = (0..self.consts.len())
            .filter(|&i| self.consts[i].ty == k)
            .collect();
        if !have.is_empty() && (depth == 0 || self.consts.len() >= MAX_CONSTS || self.chance(0.5)) {
            return have[self.rng.below(have.len())];
        }
        self.new_const(k, depth)
    }

    /// A `const` of type `k`: its name, and what the generator knows of its value.
    pub(super) fn const_ref(&mut self, k: KTy, depth: u32) -> (String, i128, bool) {
        let i = self.const_of(k, depth);
        let c = &self.consts[i];
        (c.name.clone(), c.val, c.flag)
    }

    /// Declares a new `const` of type `k`.
    fn new_const(&mut self, k: KTy, depth: u32) -> usize {
        let (ty, init, val, flag) = self.const_init(k, depth);
        let name = self.fresh("CK");
        let vis = if self.chance(0.15) { "pub " } else { "" };
        self.items
            .push(format!("{vis}const {name}: {ty} = {init};"));
        self.consts.push(Const {
            name,
            ty: k,
            val,
            flag,
        });
        self.consts.len() - 1
    }

    /// A `const` initialiser of type `k`: the type as written, the initialiser, and its value
    /// (`Const::val`, `Const::flag`).
    fn const_init(&mut self, k: KTy, depth: u32) -> (String, String, i128, bool) {
        let sub = depth.saturating_sub(1);
        match k {
            KTy::Int | KTy::U8 | KTy::U32 | KTy::Usize => {
                let (init, v) = self.kint_init(k, depth);
                (kint(k).0.to_string(), init, v, false)
            }
            KTy::Bool => {
                let (init, v) = self.kbool_init(depth);
                ("Bool".into(), init, v, false)
            }
            KTy::Str => {
                let (init, v) = match (depth, self.rng.below(3)) {
                    (0, _) | (_, 0) => {
                        let n = 1 + self.rng.below(4);
                        (format!("\"{}\"", "k".repeat(n)), n as i128)
                    }
                    (_, 1) => {
                        let (n, v, _) = self.const_ref(KTy::Str, sub);
                        (n, v)
                    }
                    _ => {
                        let (b, bv, _) = self.const_ref(KTy::Bool, sub);
                        let v = if bv != 0 { 2 } else { 1 };
                        (format!("if {b} {{ \"ab\" }} else {{ \"c\" }}"), v)
                    }
                };
                ("Str".into(), init, v, false)
            }
            KTy::KS => {
                self.need("KS");
                let (a, av) = self.kint_init(KTy::U8, sub);
                let (f, fv) = self.kbool_init(sub);
                if depth > 0 && self.chance(0.4) {
                    // Built by a helper the compile-time root runs.
                    let h = self.fresh("kh");
                    self.items.push(format!(
                        "fn {h}[p: Panic](x: u8, y: Bool) -> KS {{ KS {{ a: add[p](x, 1u8), f: y }} }}"
                    ));
                    let init = format!("{h}[Panic]({a}, {f})");
                    return ("KS".into(), init, av + 1, fv != 0);
                }
                ("KS".into(), format!("KS {{ a: {a}, f: {f} }}"), av, fv != 0)
            }
            KTy::KE => {
                self.need("KE");
                let (init, v) = match (depth, self.rng.below(3)) {
                    (_, 0) => ("KZero".to_string(), -1),
                    (0, _) | (_, 1) => {
                        let (p, v) = self.kint_init(KTy::U32, sub);
                        (format!("KOne({p})"), v)
                    }
                    _ => {
                        let (b, bv, _) = self.const_ref(KTy::Bool, sub);
                        let v = if bv != 0 { -1 } else { 1 };
                        (format!("if {b} {{ KZero }} else {{ KOne(1u32) }}"), v)
                    }
                };
                ("KE".into(), init, v, false)
            }
            KTy::OptU8 => {
                if self.chance(0.25) {
                    return ("Option<u8>".into(), "None<u8>".into(), -1, false);
                }
                let (a, v) = self.kint_init(KTy::U8, sub);
                ("Option<u8>".into(), format!("Some<u8>({a})"), v, false)
            }
            KTy::Bytes => {
                let (len, n) = if depth > 0 && self.chance(0.7) {
                    let (c, v, _) = self.const_ref(KTy::Usize, sub);
                    (c, v)
                } else {
                    let n = 1 + self.rng.below(8);
                    (n.to_string(), n as i128)
                };
                let init = if self.chance(0.5) {
                    format!("array_repeat(0u8, {len})")
                } else {
                    format!(
                        "{{ let b: Array[{len}] u8 = array_repeat(0u8, {len}); let ok = byte_put(array_view_mut(&mut b), 0usize, 5u8); b }}"
                    )
                };
                (format!("Array[{len}] u8"), init, n, false)
            }
            KTy::F32 | KTy::F64 => {
                let f = if k == KTy::F32 { Fl::F32 } else { Fl::F64 };
                let init = self.kfloat_init(f, depth);
                (f.name().into(), init, 0, false)
            }
            KTy::FP => {
                self.need("FP");
                let x = self.kfloat_init(Fl::F64, sub);
                let y = self.kfloat_init(Fl::F32, sub);
                ("FP".into(), format!("FP {{ x: {x}, y: {y} }}"), 0, false)
            }
            KTy::ArrInt => {
                if depth > 0 && self.chance(0.2) {
                    let (c, v, _) = self.const_ref(KTy::ArrInt, sub);
                    return (format!("Array[{v}] Int"), c, v, false);
                }
                let (len, n) = self.karr_len(depth);
                let init = if depth > 0 && self.chance(0.3) {
                    // Filled by a loop the compile-time root runs (W-Const clause 1).
                    let (x, _) = self.kint_init(KTy::Int, sub);
                    let (a, i, e) = (self.fresh("ka"), self.fresh("ki"), self.fresh("ke"));
                    format!(
                        "{{ let {a} = array_repeat(0, {len}); for {i} in 0usize..{len} {{ let {e} = array_mut(&mut {a}, {i}); *{e} = wrap<usize, Int>({i}) +% {x} }}; {a} }}"
                    )
                } else {
                    let xs: Vec<String> = (0..n).map(|_| self.kint_init(KTy::Int, sub).0).collect();
                    format!("[{}]", xs.join(", "))
                };
                (format!("Array[{len}] Int"), init, n as i128, false)
            }
            KTy::ArrKS => {
                self.need("KS");
                let (len, n) = self.karr_len(depth);
                let xs: Vec<String> = (0..n)
                    .map(|_| {
                        if depth > 0 && self.chance(0.4) {
                            self.const_ref(KTy::KS, sub).0
                        } else {
                            let (a, _) = self.kint_init(KTy::U8, sub);
                            let (f, _) = self.kbool_init(sub);
                            format!("KS {{ a: {a}, f: {f} }}")
                        }
                    })
                    .collect();
                (
                    format!("Array[{len}] KS"),
                    format!("[{}]", xs.join(", ")),
                    n as i128,
                    false,
                )
            }
            KTy::View => {
                let (init, v) = self.kview_init(depth);
                ("&Slice u8".into(), init, v, false)
            }
            KTy::KV => {
                self.need("KV");
                let (name, v) = self.kview_init(sub);
                let (id, _) = self.kint_init(KTy::Int, sub);
                (
                    "KV".into(),
                    format!("KV {{ name: {name}, id: {id} }}"),
                    v,
                    false,
                )
            }
        }
    }

    /// An array length as written (a literal, or a `usize` `const` at `depth > 0`) and its value.
    fn karr_len(&mut self, depth: u32) -> (String, usize) {
        if depth > 0 && self.chance(0.4) {
            let (c, v, _) = self.const_ref(KTy::Usize, depth - 1);
            return (c, v as usize);
        }
        let n = 1 + self.rng.below(5);
        (n.to_string(), n)
    }

    /// A `&Slice u8` initialiser and its length, at least 1: a byte string, `str_bytes` of a `Str`
    /// literal or `const`, another view `const`, or a choice between two byte strings.
    fn kview_init(&mut self, depth: u32) -> (String, i128) {
        let sub = depth.saturating_sub(1);
        match if depth == 0 { 0 } else { self.rng.below(5) } {
            0 => {
                let n = 1 + self.rng.below(5);
                (format!("b\"{}\"", "v".repeat(n)), n as i128)
            }
            1 => {
                let (s, v, _) = self.const_ref(KTy::Str, sub);
                (format!("str_bytes({s})"), v)
            }
            2 => {
                let n = 1 + self.rng.below(4);
                (format!("str_bytes(\"{}\")", "w".repeat(n)), n as i128)
            }
            3 => {
                let (c, v, _) = self.const_ref(KTy::View, sub);
                (c, v)
            }
            _ => {
                let (b, bv, _) = self.const_ref(KTy::Bool, sub);
                let v = if bv != 0 { 2 } else { 1 };
                (format!("if {b} {{ b\"ab\" }} else {{ b\"c\" }}"), v)
            }
        }
    }

    /// An integer literal of type `k` in its range (`kint`), suffixed or not: an unsuffixed
    /// literal takes the type its position fixes.
    fn kint_lit(&mut self, k: KTy) -> (String, i128) {
        let (_, suf, lo, _) = kint(k);
        let n = lo + self.rng.below(if k == KTy::Usize { 8 } else { 20 }) as i128;
        let suf = if self.chance(0.5) { suf } else { "" };
        (format!("{n}{suf}"), n)
    }

    /// An initialiser of integer type `k` whose value stays in `k`'s range (`kint`).
    fn kint_init(&mut self, k: KTy, depth: u32) -> (String, i128) {
        let (_, _, lo, hi) = kint(k);
        for _ in 0..4 {
            let form = if depth == 0 { 0 } else { self.rng.below(12) };
            if let Some((init, v)) = self.kint_form(k, depth, form)
                && (lo..=hi).contains(&v)
            {
                return (init, v);
            }
        }
        self.kint_lit(k)
    }

    /// Form `form` of `kint_init` (`depth > 0` unless `form` is 0); `None` where it does not
    /// apply to `k`.
    fn kint_form(&mut self, k: KTy, depth: u32, form: usize) -> Option<(String, i128)> {
        let (t, suf, _, hi) = kint(k);
        let sub = depth.saturating_sub(1);
        let sized = matches!(k, KTy::Usize | KTy::Int);
        Some(match form {
            0 => self.kint_lit(k),
            1 => {
                let (n, v, _) = self.const_ref(k, sub);
                (n, v)
            }
            2 => {
                let (n, v, _) = self.const_ref(k, sub);
                let a = 1 + self.rng.below(3) as i128;
                if self.chance(0.5) {
                    (format!("{n} +% {a}{suf}"), v + a)
                } else {
                    (format!("{a}{suf} +% {n}"), v + a)
                }
            }
            3 => {
                // A helper the compile-time root runs, trapping through its `Panic`; the sloppy
                // one divides by zero (R-Comptime).
                let (x, v) = self.kint_init(k, sub);
                let h = self.fresh("kh");
                let a = 1 + self.rng.below(3) as i128;
                if v + a > hi {
                    return None;
                }
                let (op, rhs) = if self.chance(self.sloppy) {
                    ("div", 0)
                } else {
                    ("add", a)
                };
                let vis = if self.chance(0.2) { "pub " } else { "" };
                self.items.push(format!(
                    "{vis}fn {h}[p: Panic](x: {t}) -> {t} {{ {op}[p](x, {rhs}{suf}) }}"
                ));
                (format!("{h}[Panic]({x})"), v + a)
            }
            4 if k == KTy::Int => {
                // A helper allocating from the compile-time region `ct`.
                self.need("N");
                let (x, v) = self.kint_init(k, sub);
                let h = self.fresh("kh");
                let a = 1 + self.rng.below(3) as i128;
                if v + a > hi {
                    return None;
                }
                if self.chance(0.5) {
                    self.items.push(format!(
                        "fn {h}[al: Alloc, fr: Free](v: Int) -> Int {{ let b = new[al] N {{ x: v }}; let r = b.x +% {a}; destroy b; r }}"
                    ));
                    (format!("{h}[Alloc, Free]({x})"), v + a)
                } else {
                    self.items.push(format!(
                        "fn {h}[al: Alloc](v: Int) -> Int {{ let s = arena[al](); let q = alloc_ref(s, N {{ x: v }}); q.x +% {a} }}"
                    ));
                    (format!("{h}[Alloc]({x})"), v + a)
                }
            }
            5 if sized => {
                // A loop bounded by a `usize` `const`: `i < N` proves each `add_proved`.
                let (n, v, _) = self.const_ref(KTy::Usize, sub);
                let tail = if k == KTy::Usize {
                    "s"
                } else {
                    "wrap<usize, Int>(s)"
                };
                (
                    format!(
                        "{{ let i = 0usize; let s = 0usize; loop {{ if i < {n} {{ s = s +% 1usize; i = add_proved(i, 1usize) }} else {{ break }} }}; {tail} }}"
                    ),
                    v,
                )
            }
            6 if sized => {
                // A buffer whose length is a `usize` `const`.
                let (n, v, _) = self.const_ref(KTy::Usize, sub);
                let len = if k == KTy::Usize {
                    "bytes_len(array_view(&b))"
                } else {
                    "wrap<usize, Int>(bytes_len(array_view(&b)))"
                };
                (
                    format!("{{ let b: Array[{n}] u8 = array_repeat(0u8, {n}); {len} }}"),
                    v,
                )
            }
            7 if matches!(k, KTy::Int | KTy::U32) => {
                let (n, v, _) = self.const_ref(KTy::U8, sub);
                (format!("from<u8, {t}>({n})"), v)
            }
            8 => {
                let (b, bv, _) = self.const_ref(KTy::Bool, sub);
                let (x, vx) = self.kint_init(k, sub);
                let (y, vy) = self.kint_init(k, sub);
                let v = if bv != 0 { vx } else { vy };
                (format!("if {b} {{ {x} }} else {{ {y} }}"), v)
            }
            9 if k == KTy::U8 => {
                let (n, v, _) = self.const_ref(KTy::KS, sub);
                (format!("{n}.a"), v)
            }
            10 if matches!(k, KTy::U8 | KTy::U32) => {
                // A bit built-in (decision 3882), its value computed as `BitsOp::apply` does.
                let (x, v) = self.kint_init(k, sub);
                let (b, w) = if k == KTy::U8 {
                    (8, u32::from(v as u8))
                } else {
                    (32, v as u32)
                };
                let rotl =
                    |r: u32| (w << r | w.checked_shr(b - r).unwrap_or(0)) & (u32::MAX >> (32 - b));
                match self.rng.below(6) {
                    0 => (format!("count_ones({x})"), i128::from(w.count_ones())),
                    1 => (
                        format!("leading_zeros({x})"),
                        i128::from(w.leading_zeros() - (32 - b)),
                    ),
                    2 => (
                        format!("trailing_zeros({x})"),
                        i128::from(w.trailing_zeros().min(b)),
                    ),
                    3 => {
                        let s = if b == 8 { w } else { w.swap_bytes() };
                        (format!("swap_bytes({x})"), i128::from(s))
                    }
                    4 => {
                        let r = self.rng.below(b as usize) as u32;
                        (format!("rotate_left({x}, {r}{suf})"), i128::from(rotl(r)))
                    }
                    _ => {
                        let r = self.rng.below(b as usize) as u32;
                        (
                            format!("rotate_right({x}, {r}{suf})"),
                            i128::from(rotl((b - r) % b)),
                        )
                    }
                }
            }
            11 => {
                // Both operands evaluated, one kept (decision 3884).
                let (c, bv, _) = self.const_ref(KTy::Bool, sub);
                let (x, vx) = self.kint_init(k, sub);
                let (y, vy) = self.kint_init(k, sub);
                let v = if bv != 0 { vx } else { vy };
                (format!("select_unpredictable({c}, {x}, {y})"), v)
            }
            _ => return None,
        })
    }

    /// A `Bool` initialiser and its value (0 or 1).
    fn kbool_init(&mut self, depth: u32) -> (String, i128) {
        let sub = depth.saturating_sub(1);
        match if depth == 0 { 0 } else { self.rng.below(4) } {
            0 => {
                let b = self.chance(0.5);
                (b.to_string(), i128::from(b))
            }
            1 => {
                let (n, v, _) = self.const_ref(KTy::Bool, sub);
                (n, v)
            }
            2 => {
                // A `const` name before `<` is a use, not type arguments.
                let k = self.rng.pick(&[KTy::Int, KTy::U8, KTy::Usize]);
                let (n, v, _) = self.const_ref(k, sub);
                let (m, w) = self.kint_lit(k);
                let (op, r) = match self.rng.below(3) {
                    0 => ("<", v < w),
                    1 => ("==", v == w),
                    _ => (">=", v >= w),
                };
                (format!("{n} {op} {m}"), i128::from(r))
            }
            _ => {
                let (n, _, f) = self.const_ref(KTy::KS, sub);
                (format!("{n}.f"), i128::from(f))
            }
        }
    }

    /// An `Int` read of a `const` of a random frozen type (declared if none exists).
    pub(super) fn const_int(&mut self) -> Val {
        let k = self.rng.pick(&[
            KTy::Int,
            KTy::Int,
            KTy::U8,
            KTy::U32,
            KTy::Usize,
            KTy::Bool,
            KTy::Str,
            KTy::KS,
            KTy::KE,
            KTy::OptU8,
            KTy::F32,
            KTy::F64,
            KTy::FP,
            KTy::ArrInt,
            KTy::View,
        ]);
        let (n, len, _) = self.const_ref(k, 2);
        let code = match k {
            KTy::Int => n,
            KTy::U8 => format!("from<u8, Int>({n})"),
            KTy::U32 => format!("from<u32, Int>({n})"),
            KTy::Usize => format!("wrap<usize, Int>({n})"),
            KTy::Bool => format!("if {n} {{ 1 }} else {{ 0 }}"),
            KTy::Str => format!("wrap<usize, Int>(str_len({n}))"),
            KTy::KS => format!("from<u8, Int>({n}.a)"),
            KTy::KE => {
                let v = self.fresh("kv");
                format!("match {n} {{ KZero => 0, KOne({v}) => from<u32, Int>({v}) }}")
            }
            KTy::OptU8 => {
                let v = self.fresh("kv");
                format!("match {n} {{ Some({v}) => from<u8, Int>({v}), None => 0 }}")
            }
            KTy::F32 => format!("from<i8, Int>(sat<f32, i8>({n}))"),
            KTy::F64 => format!("from<i8, Int>(sat<f64, i8>({n}))"),
            KTy::FP => format!("from<i8, Int>(sat<f64, i8>({n}.x))"),
            KTy::ArrInt => {
                let (t, j) = (self.fresh("kt"), self.rng.below(len as usize));
                format!("{{ let {t} = {n}; array_get(&{t}, {j}usize) }}")
            }
            KTy::View => format!("wrap<usize, Int>(bytes_len({n}))"),
            KTy::Bytes | KTy::ArrKS | KTy::KV => unreachable!("const_int never picks {k:?}"),
        };
        Val::int(code)
    }

    /// `const` items in use (systems.md §12.3–12.4): a byte array buffer whose length is a
    /// `usize` `const` filled by a loop the `const` bounds, frozen struct, byte array and array
    /// values, views read by `byte_at` that their constant length proves (R-OverflowFact
    /// clause 2), and `const`s as fact terms. Sloppy: the rejections of `const_ill`.
    pub(super) fn const_stmt(&mut self, out: &mut Vec<String>) {
        if self.chance(self.sloppy) {
            return self.const_ill(out);
        }
        match self.rng.below(11) {
            0..=2 => self.const_bytes_loop(out),
            3 => {
                // A frozen struct: a fresh copy per use, read field by field.
                let (n, _, _) = self.const_ref(KTy::KS, 2);
                let k = self.fresh("kk");
                out.push(format!("let {k} = {n};"));
                let v = format!("from<u8, Int>({k}.a) +% if {k}.f {{ 1 }} else {{ 0 }}");
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
            4 => {
                // A frozen byte array value, copied into a local and read without a trap.
                let (n, _, _) = self.const_ref(KTy::Bytes, 2);
                let (k, w) = (self.fresh("kb"), self.fresh("kv"));
                out.push(format!("let {k} = {n};"));
                let v = format!(
                    "wrap<usize, Int>(bytes_len(array_view(&{k}))) +% match byte_get(array_view(&{k}), 0usize) {{ Some({w}) => from<u8, Int>({w}), None => 0 }}"
                );
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
            5 => {
                // `i <= N` proves `N - i` does not underflow: a `const` as a fact term.
                let (n, _, _) = self.const_ref(KTy::Usize, 2);
                let i = self.rng.below(10);
                let v = format!(
                    "wrap<usize, Int>(if {i}usize <= {n} {{ sub_proved({n}, {i}usize) }} else {{ 0usize }})"
                );
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
            6 => {
                // `x < N` proves `x + 1` does not overflow, for an `Int`.
                let (n, _, _) = self.const_ref(KTy::Int, 2);
                let x = self.simple_int().code;
                let v = format!("if {x} < {n} {{ add_proved({x}, 1) }} else {{ {x} }}");
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
            7 => self.const_array_use(out),
            8 => {
                // A view: `byte_at` below its constant length needs no proof beyond it.
                let (n, len, _) = self.const_ref(KTy::View, 2);
                let j = self.rng.below(len as usize);
                let k = self.rng.below(len as usize + 2);
                let w = self.fresh("kv");
                let v = format!(
                    "from<u8, Int>(byte_at({n}, {j}usize)) +% wrap<usize, Int>(bytes_len({n})) +% match byte_get({n}, {k}usize) {{ Some({w}) => from<u8, Int>({w}), None => 0 }}"
                );
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
            9 => {
                // A view held in a struct `const`, read through the copy's field.
                let (n, _, _) = self.const_ref(KTy::KV, 2);
                let (k, w) = (self.fresh("kk"), self.fresh("kv"));
                out.push(format!("let {k} = {n};"));
                let v = format!(
                    "{k}.id +% wrap<usize, Int>(bytes_len({k}.name)) +% match byte_get({k}.name, 0usize) {{ Some({w}) => from<u8, Int>({w}), None => 0 }}"
                );
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
            _ => {
                let v = self.const_int();
                self.let_val(out, Ty::Int, v, 0.2);
            }
        }
    }

    /// A `const` array copied into a local: summed by a loop over its length, or an element
    /// of a struct array borrowed, after a write to the copy that leaves the `const` as it was.
    fn const_array_use(&mut self, out: &mut Vec<String>) {
        if self.chance(0.6) {
            let (n, len, _) = self.const_ref(KTy::ArrInt, 2);
            let (t, s, i) = (self.fresh("kt"), self.fresh("ks"), self.fresh("ki"));
            out.push(format!("let {t} = {n};"));
            if self.chance(0.5) {
                let e = self.fresh("ke");
                out.push(format!("let {e} = array_mut(&mut {t}, 0usize);"));
                out.push(format!("*{e} = 7;"));
            }
            out.push(format!("let {s} = 0;"));
            out.push(format!(
                "for {i} in 0usize..{len}usize {{ {s} = {s} +% array_get(&{t}, {i}) }};"
            ));
            let u = self.fresh("ku");
            let v = format!("{s} +% {{ let {u} = {n}; array_get(&{u}, 0usize) }}");
            self.let_val(out, Ty::Int, Val::int(v), 0.2);
        } else {
            let (n, len, _) = self.const_ref(KTy::ArrKS, 2);
            let (t, r) = (self.fresh("kt"), self.fresh("kr"));
            let j = self.rng.below(len as usize);
            out.push(format!("let {t} = {n};"));
            out.push(format!("let {r} = array_ref(&{t}, {j}usize);"));
            let v = format!("from<u8, Int>({r}.a) +% if {r}.f {{ 1 }} else {{ 0 }}");
            self.let_val(out, Ty::Int, Val::int(v), 0.2);
        }
    }

    /// A `Array[N] u8` buffer, `N` a `usize` `const`, filled by a loop whose test `i < N` proves
    /// each `add_proved(i, 1usize)` (R-OverflowFact): through `byte_set[pn]` with the root's
    /// `Panic` (terminal) when nothing is owed, else through `byte_put`, which cannot trap.
    fn const_bytes_loop(&mut self, out: &mut Vec<String>) {
        let (n, _, _) = self.const_ref(KTy::Usize, 2);
        let (b, i, s) = (self.fresh("kb"), self.fresh("ki"), self.fresh("ks"));
        out.push(format!("let {b}: Array[{n}] u8 = array_repeat(0u8, {n});"));
        out.push(format!("let {i} = 0usize;"));
        out.push(format!("let {s} = 0;"));
        let pn = if self.obligations().is_empty() {
            self.cap(CapK::Panic)
        } else {
            None
        };
        let write = match pn {
            Some(pn) => {
                format!("byte_set[{pn}](array_view_mut(&mut {b}), {i}, 7u8); {s} = {s} +% 1")
            }
            None => format!(
                "if byte_put(array_view_mut(&mut {b}), {i}, 7u8) {{ {s} = {s} +% 1 }} else {{ () }}"
            ),
        };
        out.push(format!(
            "loop {{ if {i} < {n} {{ {write}; {i} = add_proved({i}, 1usize) }} else {{ break }} }};"
        ));
        let w = self.fresh("kv");
        let v = format!(
            "{s} +% match byte_get(array_view(&{b}), 0usize) {{ Some({w}) => from<u8, Int>({w}), None => 0 }}"
        );
        self.let_val(out, Ty::Int, Val::int(v), 0.2);
    }

    /// An ill-formed `const` program: a local named like a `const` (W-Name), a length that is
    /// no `usize` `const`, a type reaching storage, an initialiser reaching a length that names
    /// it (W-Const clauses 3, 1, 2), an initialiser naming an effect the compile-time root lacks
    /// (R-Bound) or trapping (R-Comptime), an out-of-range literal (R-IntLit), an array of
    /// boxes and an exclusive view (W-Const clause 6), and a view read at its constant length
    /// (R-EntryFact).
    fn const_ill(&mut self, out: &mut Vec<String>) {
        match self.rng.below(10) {
            0 => {
                let (n, _, _) = self.const_ref(KTy::Int, 1);
                out.push(format!("let {n} = 1;"));
            }
            1 => {
                let (n, _, _) = self.const_ref(KTy::U32, 1);
                let b = self.fresh("kb");
                out.push(format!("let {b}: Array[{n}] u8 = array_repeat(0u8, {n});"));
            }
            2 => {
                self.need("build");
                let c = self.fresh("CK");
                self.items
                    .push(format!("const {c}: Box[_] N = build[Alloc](1);"));
            }
            3 => {
                let (h, c) = (self.fresh("kh"), self.fresh("CK"));
                self.items.push(format!(
                    "fn {h}() -> usize {{ let b: Array[{c}] u8 = array_repeat(0u8, {c}); bytes_len(array_view(&b)) }}"
                ));
                self.items.push(format!("const {c}: usize = {h}();"));
            }
            4 => {
                self.need("parse");
                let c = self.fresh("CK");
                self.items
                    .push(format!("const {c}: Int = parse[Throw](3);"));
            }
            5 => {
                let (h, c) = (self.fresh("kh"), self.fresh("CK"));
                self.items.push(format!(
                    "fn {h}[p: Panic](x: u8) -> u8 {{ sub[p](x, 9u8) }}"
                ));
                self.items.push(format!("const {c}: u8 = {h}[Panic](3u8);"));
            }
            6 => {
                let c = self.fresh("CK");
                self.items.push(format!("const {c}: u8 = 300;"));
            }
            7 => {
                self.need("build");
                let c = self.fresh("CK");
                self.items
                    .push(format!("const {c}: Array[1] Box[_] N = [build[Alloc](1)];"));
            }
            8 => {
                let c = self.fresh("CK");
                self.items
                    .push(format!("const {c}: &mut Slice u8 = b\"ab\";"));
            }
            _ => {
                let (n, len, _) = self.const_ref(KTy::View, 1);
                let v = format!("from<u8, Int>(byte_at({n}, {len}usize))");
                self.let_val(out, Ty::Int, Val::int(v), 0.2);
            }
        }
    }
}

/// An integer `const` type: as written, its literal suffix, and the range its values keep to.
/// A `usize` is a byte array length and a loop bound, so it stays small; the others leave room for
/// the additions of `kint_form`.
fn kint(k: KTy) -> (&'static str, &'static str, i128, i128) {
    match k {
        KTy::Int => ("Int", "", 0, 1000),
        KTy::U8 => ("u8", "u8", 0, 200),
        KTy::U32 => ("u32", "u32", 0, 1000),
        KTy::Usize => ("usize", "usize", 1, 8),
        KTy::Bool
        | KTy::Str
        | KTy::KS
        | KTy::KE
        | KTy::OptU8
        | KTy::Bytes
        | KTy::F32
        | KTy::F64
        | KTy::FP
        | KTy::ArrInt
        | KTy::ArrKS
        | KTy::View
        | KTy::KV => {
            unreachable!("{k:?} is no integer type")
        }
    }
}

/// The queue type the continuation-owner shapes park `once` continuations in.
const QUEUE: &str = "Queue[Unit, once]";

/// A `finally` resuming the continuation parked in `self.q`, then dropping the queue.
const RESUME_PARKED: &str = "let k = pop(self.q); resume k(()); drop_empty(self.q)";

/// `RESUME_PARKED` for a queue in an `SQ` field `self.s`.
const RESUME_PARKED_SQ: &str = "let k = pop(self.s.q); resume k(()); let s = self.s; destroy s";

/// The fixed-width integer types of the byte windows (decision 3899) and their sizes; the
/// first two are one byte.
const WORDS: [(&str, usize); 8] = [
    ("u8", 1),
    ("i8", 1),
    ("u16", 2),
    ("i16", 2),
    ("u32", 4),
    ("i32", 4),
    ("u64", 8),
    ("i64", 8),
];

/// The memory orderings of the atomic built-ins.
const ORDERINGS: [&str; 5] = ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"];

/// Effect `eff` with one `tail` op `read() -> Int`.
fn read_effect(eff: &str) -> String {
    format!("effect {eff} {{ tail op read() -> Int; }}")
}

/// What the tasks of one `exec_tasks` executor may use.
struct TaskCtx {
    ex: String,
    /// An `AtomicInt` local declared before the executor's `with`.
    a: String,
    /// A shared token's op call (`h.ping()`, `l.log()`).
    tok: Option<String>,
    /// A non-copy `N` local declared before the `with` (accepted).
    outer_n: Option<String>,
    /// A copy local of the `with` body (captured by value, accepted).
    copy_local: Option<String>,
    /// A non-copy local of the `with` body (R-Held via R-Escape).
    body_local: Option<String>,
    /// Two workers: fewer statements per task, no nested tasks (path count).
    short: bool,
    /// A `Mig` capability declared outside the executor's `with`: its `hop` clause suspends on
    /// `main`'s executor, which moves every frame up to `main`'s `with` (decision 13640).
    mig: Option<String>,
}

impl<S: Source> Gen<S> {
    /// Decision 14631 (R-Spawn clause 15): one parameter `x: Rht<A, B>` hands a function both
    /// the handle into region `q` it writes after its executor's task starts and the value the
    /// task reads, at a part whose type does not name `q`: a handle into region `r`
    /// (`<r: region, q: region>`) or a type parameter `V` read through a `portable` reader,
    /// called directly or through a generic forwarder `rhm` (accepted: it hands its own `type V`
    /// or `r`). The base exempted a parameter whose type names `q`, so every form was accepted
    /// and the sloppy one raced (data-race unchecked): it hands `y` at both parts, or a view of
    /// `y`'s node as `V`. The neighbours hand `z`, in arena `b`: accepted.
    fn region_handing(&mut self, out: &mut Vec<String>) {
        let (Some(rx), Some(th), Some(al)) = (
            self.root_cap(CapK::Reactor),
            self.root_cap(CapK::Threads),
            self.root_cap(CapK::Alloc),
        ) else {
            return;
        };
        self.need("Workers1");
        self.need("Exec");
        self.need("N");
        let ill = self.chance(self.sloppy);
        let v = self.simple_int().code;
        let [two, f, mid, a, b, y, z] =
            ["Rht", "rhf", "rhm", "arh", "brh", "yrh", "zrh"].map(|s| self.fresh(s));
        self.items
            .push(format!("struct {two}<A, B>: forget copy {{ a: A, b: B }}"));
        let (other, oa) = if ill { (&y, &a) } else { (&z, &b) };
        let caps = "[al: Alloc, rx: Reactor, th: Threads]";
        let (params, xty, extra, read, targs, arg) = if self.rng.below(2) == 0 {
            (
                "<r: region, q: region>".to_string(),
                format!("{two}<Ref[r] N, Ref[q] N>"),
                String::new(),
                "c.x".to_string(),
                String::new(),
                format!("{two}<Ref[{a}] N, Ref[{oa}] N> {{ a: {y}, b: {other} }}"),
            )
        } else {
            (
                "<q: region, V: forget copy portable>".to_string(),
                format!("{two}<Ref[q] N, V>"),
                ", g: fn(V) -> Int portable".to_string(),
                "g(c)".to_string(),
                "<&N>".to_string(),
                format!(
                    "{two}<Ref[{a}] N, &N> {{ a: {y}, b: &*{other} }}, |s: &N| -> Int {{ (*s).x }}"
                ),
            )
        };
        // The pair form's `x.a` is the read part, the view form's `x.b`.
        let (rd, wr, wv, targ) = if extra.is_empty() {
            ("a", "b", "x", "")
        } else {
            ("b", "a", "x, g", "<V>")
        };
        self.items.push(format!(
            "fn {f}{params}{caps}(x: {xty}{extra}) -> Int {{\n    let c = x.{rd};\n    let h = x.{wr};\n    with ex = Workers1[rx, th](slots[al]()) {{ ex.spawn(|| -> Unit {{ let w = {read}; event(\"task\") }}); ex.readable(1); h.x = 2; () }};\n    h.x\n}}"
        ));
        let callee = if self.rng.below(2) == 0 {
            self.items.push(format!(
                "fn {mid}{params}{caps}(x: {xty}{extra}) -> Int {{ {f}{targ}[al, rx, th]({wv}) }}"
            ));
            mid
        } else {
            f
        };
        let make = format!(
            "let {a} = arena[{al}](); let {y} = alloc_ref({a}, N {{ x: {v} }}); let {b} = arena[{al}](); let {z} = alloc_ref({b}, N {{ x: 4 }});"
        );
        let code = format!("{{ {make} {callee}{targs}[{al}, {rx}, {th}]({arg}) }}");
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// R-Spawn clause 13 (decision 16500): a handler `H<S>` whose clause or `finally` runs a
    /// canonical writer of what its field `s: &S` reaches, entered beside a `TExec` task that
    /// reads a node `y` of arena `a`: in a function generic in `S`, whose caller hands it both,
    /// or where `S` is `Ref[a] N`. Every form was accepted at the base; the sloppy one fixes `S`
    /// at `y`'s handle and is refused, the neighbour at `z`'s, in arena `b`.
    fn generic_handler_writes(&mut self, out: &mut Vec<String>) {
        let (Some(th), Some(al)) = (self.root_cap(CapK::Threads), self.root_cap(CapK::Alloc))
        else {
            return;
        };
        self.need("TExec");
        self.need("N");
        let ill = self.chance(self.sloppy);
        let v = self.simple_int().code;
        let [eff, wr, go, h, f, a, b, y, z] = [
            "Egw", "Wgw", "Ggw", "Hgw", "fgw", "agw", "bgw", "ygw", "zgw",
        ]
        .map(|n| self.fresh(n));
        let bound = format!("S: forget portable owned canon({eff})");
        self.items.push(format!(
            "effect {eff}<S> {{ tail op bump(s: &S) -> Unit; }}"
        ));
        self.items.push(format!(
            "handler {wr} for {eff}<Ref[_] N> {{ tail bump(s: &Ref[_] N) {{ (**s).x = 9 }} }}"
        ));
        self.items.push(format!("canon {eff}<Ref[_] N> = {wr};"));
        self.items
            .push(format!("effect {go} {{ tail op go() -> Unit; }}"));
        let write = format!("with c = canon {eff}<S> {{ c.bump(self.s) }}");
        let code = if self.rng.below(2) == 0 {
            format!("tail go() {{ {write} }}")
        } else {
            format!("tail go() {{ () }}\n    finally {{ {write} }}")
        };
        self.items.push(format!(
            "handler {h}<{bound}>(s: &S) for {go} shared {{\n    {code}\n}}"
        ));
        let beside = |caps: (&str, &str), s: &str, arg: &str| {
            let (th, al) = caps;
            format!(
                "with t = TExec[{th}](slots[{al}]()) {{ t.spawn(|| -> Unit {{ let k = (*p).x; () }}); t.yield_now(); with g = {h}<{s}>({arg}) {{ g.go() }} }}"
            )
        };
        let (other, oa) = if ill { (&y, &a) } else { (&z, &b) };
        let used = if self.rng.below(2) == 0 {
            self.items.push(format!(
                "fn {f}<{bound}>[th: Threads, al: Alloc](p: &N, s: &S) -> Unit {{\n    {}\n}}",
                beside(("th", "al"), "S", "s")
            ));
            format!("{f}<Ref[{oa}] N>[{th}, {al}](&*{y}, &{other})")
        } else {
            let with = beside((&th, &al), &format!("Ref[{oa}] N"), &format!("&{other}"));
            format!("let p = &*{y}; {with}")
        };
        let code = format!(
            "{{ let {a} = arena[{al}](); let {y} = alloc_ref({a}, N {{ x: {v} }}); let {b} = arena[{al}](); let {z} = alloc_ref({b}, N {{ x: 4 }}); {used}; {y}.x +% {z}.x }}"
        );
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }

    /// R-Spawn clause 25 (decisions 14633, 14634): a capability `s` installed over a view `&*y`
    /// of a node in arena `a` hands a writer of `a` that view where it sees it apart from what
    /// it writes. Three legs: supplied to `rw<q>[gt]`, which reads in a `TExec` task what `gt`
    /// hands it and writes `q`'s node (an op result through a generic `mid`, an op callback
    /// typed through the effect's type parameter, or a `dyn` box the op takes); handed as the
    /// Δ_inst of `C`, whose clause or `finally` calls `rw` with a field naming a region
    /// parameter or `_`; or a handler `H<A>` whose op hands its clause a callback over `&A`,
    /// installed over the view with `A` a handle into `a`. Every form was accepted at the base;
    /// the sloppy one hands `y` and is refused, the neighbour hands `z`, in arena `b`.
    fn capability_handing(&mut self, out: &mut Vec<String>) {
        let (Some(th), Some(al)) = (self.root_cap(CapK::Threads), self.root_cap(CapK::Alloc))
        else {
            return;
        };
        self.need("TExec");
        self.need("N");
        let ill = self.chance(self.sloppy);
        let v = self.simple_int().code;
        let [two, eff, s, rw, mid, run, c, h, a, b, y, z] = [
            "Cht", "Ech", "Sch", "rwch", "midch", "Rch", "Cch", "Hch", "ach", "bch", "ych", "zch",
        ]
        .map(|n| self.fresh(n));
        let other = if ill { &y } else { &z };
        let task = |read: &str| {
            format!(
                "with t = TExec[th](slots[al]()) {{\n        t.spawn(|| -> Unit {{ let k = {read}; () }});\n        t.yield_now();\n        h.x = 9\n    }}"
            )
        };
        let make = format!(
            "let {a} = arena[{al}](); let {y} = alloc_ref({a}, N {{ x: {v} }}); let {b} = arena[{al}](); let {z} = alloc_ref({b}, N {{ x: 4 }});"
        );
        let leg = self.rng.below(3);
        if leg == 2 {
            // A handler generic over `A`, whose op hands its clause a callback over `&A`.
            self.items.push(format!(
                "effect {eff}<A> {{ once op go(x: A, w: fn(&A) -> Unit within edges {{S}}) -> Unit; }}"
            ));
            self.items.push(format!(
                "handler {h}<A: forget portable owned>[th: Threads, al: Alloc](v: &N) for {eff}<A> shared {{\n    once go(x: A, w: fn(&A) -> Unit within edges {{S}}) cont k {{\n        let c = self.v;\n        with t = TExec[th](slots[al]()) {{\n            t.spawn(|| -> Unit {{ let n = (*c).x; () }});\n            w(&x);\n            forget x\n        }};\n        resume k(())\n    }}\n}}"
            ));
            let code = format!(
                "{{ {make} with g = {h}<Ref[{a}] N>[{th}, {al}](&*{other}) {{ g.go({y}, |p: &Ref[{a}] N| -> Unit {{ let q = *p; q.x = 9 }}) }}; {y}.x }}"
            );
            self.let_val(out, Ty::Int, Val::int(code), 0.0);
            return;
        }
        // The supplied capability's effect, its handler `s` over `v: &N`, and `rw`'s capability.
        let (gt, read, extra, cb) = match if leg == 0 { self.rng.below(3) } else { 0 } {
            0 => {
                self.items
                    .push(format!("struct {two}<A, B>: forget copy {{ a: A, b: B }}"));
                self.items
                    .push(format!("effect {eff}<V> {{ tail op val() -> V; }}"));
                self.items.push(format!(
                    "handler {s}(v: &N) for {eff}<&N> shared {{ tail val() {{ self.v }} }}"
                ));
                ("<&N>", "g(c)", "", String::new())
            }
            1 => {
                self.items
                    .push(format!("effect {eff}<F> {{ tail op visit(f: F) -> Int; }}"));
                self.items.push(format!(
                    "handler {s}(v: &N) for {eff}<fn(&N) -> Int portable> shared {{ tail visit(f: fn(&N) -> Int portable) {{ f(self.v) }} }}"
                ));
                (
                    "<fn(&N) -> Int portable>",
                    "gt.visit(|n: &N| -> Int { (*n).x })",
                    "",
                    String::new(),
                )
            }
            _ => {
                let Some(fr) = self.root_cap(CapK::Free) else {
                    return;
                };
                self.items.push(format!(
                    "effect {eff} {{ tail op visit(f: &Box[_] dyn fn(&N) -> Int) -> Int; }}"
                ));
                self.items.push(format!(
                    "handler {s}(v: &N) for {eff} shared {{ tail visit(f: &Box[_] dyn fn(&N) -> Int) {{ f(self.v) }} }}"
                ));
                let read = "{ let d = dyn[al] |n: &N| -> Int { (*n).x }; let r = gt.visit(&d); destroy[fr] d; r }";
                ("", read, ", fr: Free", fr)
            }
        };
        let gty = format!("{eff}{gt}");
        if read == "g(c)" {
            // The op result reaches `rw` through `mid`, which fixes its `V` at the view.
            self.items.push(format!(
                "fn {rw}<q: region, V: forget copy portable>[th: Threads, al: Alloc](x: {two}<Ref[q] N, V>, g: fn(V) -> Int portable) -> Unit {{\n    let c = x.b;\n    let h = x.a;\n    {}\n}}",
                task(read)
            ));
            self.items.push(format!(
                "fn {mid}<q: region, V: forget copy portable>[gt: {eff}<V>, th: Threads, al: Alloc](y: Ref[q] N, g: fn(V) -> Int portable) -> Unit {{\n    let x = {two}<Ref[q] N, V> {{ a: y, b: gt.val() }};\n    {rw}<V>[th, al](x, g)\n}}"
            ));
        } else {
            self.items.push(format!(
                "fn {rw}<q: region>[gt: {gty} shared, th: Threads, al: Alloc{extra}](h: Ref[q] N) -> Unit {{\n    {}\n}}",
                task(read)
            ));
        }
        let fra = if cb.is_empty() {
            String::new()
        } else {
            format!(", {cb}")
        };
        let enter = |gt: &str, q: &str| {
            if read == "g(c)" {
                format!("{mid}<&N>[{gt}, th, al]({q}, |n: &N| -> Int {{ (*n).x }})")
            } else {
                format!("{rw}[{gt}, th, al{fra}]({q})")
            }
        };
        let code = if leg == 0 {
            let call = enter("s", &y).replace("th, al", &format!("{th}, {al}"));
            format!("{{ {make} with s = {s}(&*{other}) {{ {call} }}; {y}.x }}")
        } else {
            // `C`'s region is a declared parameter or its `_`; `rw` runs in a clause or `finally`.
            let (rp, rty, al_ty) = if self.rng.below(2) == 0 {
                ("<q: region>", "Ref[q] N", "Alloc")
            } else {
                ("", "Ref[_] N", "Alloc[heap]")
            };
            let body = enter("gt", "self.y");
            let clauses = if self.rng.below(2) == 0 {
                format!("tail run() {{ {body} }}")
            } else {
                format!("tail run() {{ () }}\n    finally {{ {body} }}")
            };
            self.items
                .push(format!("effect {run} {{ tail op run() -> Unit; }}"));
            self.items.push(format!(
                "handler {c}{rp}[gt: {gty}, th: Threads, al: {al_ty}](y: {rty}) for {run} {{\n    {clauses}\n}}"
            ));
            format!(
                "{{ {make} with s = {s}(&*{other}) {{ with c = {c}[s, {th}, {al}]({y}) {{ c.run() }} }}; {y}.x }}"
            )
        };
        self.let_val(out, Ty::Int, Val::int(code), 0.0);
    }
}
