//! Built-in functions (`Builtin` and its sub-enums): names, arities, capabilities and the type
//! signatures of the pure ones (`Spec::sig`).

use std::fmt;

use super::*;

/// A built-in function, called with ordinary call syntax (docs/syntax.md). No item is named like
/// one (W-Name), and a call of its name is the built-in whatever binder is in scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Builtin {
    Arena,
    TrackedArena,
    Pool,
    /// `rc[c](v)` (`Plain`) or `arc[c](v)` (`Atomic`): a cell of `c`'s region (decision 775).
    Rc(Count),
    /// `rc_clone(&c)` or `arc_clone(&a)`: one more handle to the cell.
    RcClone(Count),
    Queue,
    Push,
    Pop,
    DropEmpty,
    AllocRef,
    LeakRef,
    Gen(GenOp),
    Migrate,
    Coin,
    /// `choice(n)`: a choice point answering one of `0..n` (0, and no choice, when `n <= 1`);
    /// `coin()` is its two-way case.
    Choice,
    Slots,
    /// `disk_unsynced[lb](who)`: in how many ways a crash of process `who` (a slot label; -1 the
    /// whole machine) can leave its first item of the simulated tree holding what no sync made
    /// durable, 0 when there is none: its unsynced name changes with each sharing a directory
    /// with them, one item, then each linked file holding an unsynced write of its, whole
    /// (R-Device clause 13).
    DiskUnsynced,
    /// `disk_settle[lb](who, how)`: the first item `disk_unsynced(who)` describes is left as a
    /// crash with outcome `how` leaves it (0 lost, 1 kept, 2 torn as a prefix, 3 torn with its
    /// first half unwritten, 4 torn with its second half unwritten, then, where the file has them,
    /// every length kept and no write, and all but the oldest write kept) and durable;
    /// `disk_unsynced(who)` of what is left.
    DiskSettle,
    /// `disk_lose[lb](f, how)`: what no sync made durable of the file or directory `f` names
    /// is doomed (`how` 0: still read, never made durable, taken back by any crash) or taken
    /// back now (`how` 1), as a failed sync leaves it (R-Device clause 13); 1 if there was any,
    /// else 0.
    DiskLose,
    /// The continuation-table ops on a handler's `Slots` field (`slot_new(self.s)`, …).
    Slot(SlotOp),
    SlotSubmit,
    /// `sys_run[s](op_*(…))`: a device op run to completion on the calling strand (R-Sys).
    SysRun,
    /// `sys_try[s](op_*(…))`: a socket op tried once on the calling strand, `None` if it would
    /// block (R-Sys clause 5).
    SysTry,
    /// `sys_run_in[s](self.t, op_*(…))`: a waiting device op run on the calling strand as an
    /// entry of the handler's table `t` for the call's duration, `None` if a cancel request on
    /// `t` wins (R-Sys clause 7).
    SysRunIn,
    /// `op_*(…)`: a device op, written only as `slot_submit`'s last operand or `sys_run`'s, `sys_try`'s or `sys_run_in`'s operand (R-Device clause 9).
    Device(DeviceOp),
    Task,
    /// `task_in(g, f)`: `task(f)` whose task counts in group `g` until it ends (R-Held clause
    /// 11, R-Device clause 15).
    TaskIn,
    Atomic(AtomicOp),
    /// `fence(o)`: an atomic fence (C++ `atomic_thread_fence`), `o` not `Relaxed`.
    Fence,
    /// `compiler_fence(o)`: orders the compiler only, within the thread (C++
    /// `atomic_signal_fence`); no happens-before edge.
    CompilerFence,
    Mutex,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    /// `shl(a, n)` and `shr(a, n)`: shifts that trap when `n` is outside `0..bits` (`shl[p]`).
    Shl,
    Shr,
    /// `bit_and(a, b)`, `bit_or`, `bit_xor`: bitwise operators on fixed-width integers and `Int`;
    /// they never overflow, so they take no capability.
    BitAnd,
    BitOr,
    BitXor,
    /// `bit_not(a)`: the bitwise complement of a fixed-width integer or `Int`.
    BitNot,
    /// `add_proved(a, b)` and kin: arithmetic that performs nothing, accepted only where the
    /// facts entail it cannot overflow or divide by zero (R-OverflowFact).
    Proved(ProvedOp),
    /// The raw-pointer built-ins (`alloc_raw`, `ptr_offset`, …); the U1/U2 ones need `unsafe`.
    Raw(RawOp),
    Unwrap,
    Expect,
    /// `panic_bounds[p](i, len)`: performs `p.panic("index out of bounds")`; the root `Panic`'s
    /// halt names the index and the length (decision 4442).
    PanicBounds,
    /// `panic_detail[p](m, detail)`: performs `p.panic(m)`; the root `Panic`'s halt reads
    /// `m: <detail>`, at most `PANIC_DETAIL_MAX` bytes of `detail` as text.
    PanicDetail,
    CheckedAdd,
    CheckedSub,
    CheckedMul,
    CheckedDiv,
    CheckedRem,
    SaturatingAdd,
    SaturatingSub,
    SaturatingMul,
    /// `count_ones(a)` and kin: bit counts, byte swaps and rotations of a fixed-width integer's
    /// bits and the high half of a product, lane by lane on vectors; they never trap, so they
    /// take no capability.
    Bits(BitsOp),
    /// `spin_loop()`: a busy-wait hint; it changes no state.
    SpinLoop,
    /// `prefetch(p)`: a hint that the memory `p` points to (a reference or a raw pointer) is
    /// read soon, kept in every cache level (`llvm.prefetch`, read, locality 3); it accesses
    /// nothing and changes no state.
    Prefetch,
    /// `prefetch_write(p)`: `prefetch` of memory about to be written.
    PrefetchWrite,
    /// `select_unpredictable(c, a, b)`: `a` if `c` else `b`, both evaluated, lowered without a
    /// branch.
    SelectUnpredictable,
    Convert(ConvertOp),
    /// A float operation (systems.md §1.7): performs nothing.
    Float(FloatOp),
    /// A vector built-in with no scalar counterpart (systems.md §18.2): performs nothing but
    /// a `[p]` load or store's `panic`.
    Simd(SimdOp),
    /// The byte built-ins over `u8` views `&Slice u8` and `Str` (decision 389).
    Bytes(BytesOp),
    /// The inline-array built-ins over `Array[n] T` (R-Array).
    Array(ArrayOp),
    /// A fixed-width integer loaded from or stored to a byte window, big- or little-endian.
    Word(WordOp),
    Replace,
    /// `swap(a, b)`: exchanges `*a` and `*b`, two `&mut T` of one `T`, Rust's `mem::swap`; each
    /// operand is written as `replace`'s is.
    Swap,
    /// `unbox[caps](b)`: the payload of the owned box `b`, whose block is released through
    /// `free⟨r⟩` without running the payload's glue (docs/research/unbox.md).
    Unbox,
}

named_enum! {
    /// A bit built-in on fixed-width integers (`Builtin::Bits`): the result has the operand's
    /// type, so a count is at most the width, which every width's type holds.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum BitsOp {
        CountOnes => "count_ones",
        LeadingZeros => "leading_zeros",
        TrailingZeros => "trailing_zeros",
        SwapBytes => "swap_bytes",
        /// `rotate_left(a, n)`: `a`'s bits rotated by `n` modulo the width, `n` read as its bits.
        RotateLeft => "rotate_left",
        RotateRight => "rotate_right",
        /// `mul_high(a, b)`: the high half of the exact product `a · b`, twice `a`'s width, signed
        /// for a signed type; the low half is `a *% b`.
        MulHigh => "mul_high",
        /// `carryless_mul(a, b)`: the low half of the carry-less (GF(2)) product of two
        /// unsigned integers, bit `k` the XOR of `a[i] & b[k - i]` over `i <= k`.
        CarrylessMul => "carryless_mul",
    }
}

impl BitsOp {
    /// The result on `x` (and `n`), values of `it` in its range: the one definition the
    /// interpreter runs and native code is tested against.
    pub fn apply(self, it: IntTy, x: i128, n: i128) -> i128 {
        let bits = it.bits();
        let mask = u128::MAX >> (128 - bits);
        let u = (x as u128) & mask;
        let k = ((n as u128) & mask) % u128::from(bits);
        let r = match self {
            BitsOp::CountOnes => u128::from(u.count_ones()),
            BitsOp::LeadingZeros => u128::from(u.leading_zeros() - (128 - bits)),
            BitsOp::TrailingZeros => u128::from(u.trailing_zeros().min(bits)),
            BitsOp::SwapBytes => u.swap_bytes() >> (128 - bits),
            BitsOp::RotateLeft => {
                ((u << k) | (u >> ((u128::from(bits) - k) % u128::from(bits)))) & mask
            }
            BitsOp::RotateRight => {
                ((u >> k) | (u << ((u128::from(bits) - k) % u128::from(bits)))) & mask
            }
            // Two 64-bit magnitudes multiply within `u128`, two signed ones within `i128`.
            BitsOp::MulHigh if it.signed() => ((x * n) >> bits) as u128 & mask,
            BitsOp::MulHigh => (u * ((n as u128) & mask)) >> bits,
            BitsOp::CarrylessMul => {
                let b = (n as u128) & mask;
                (0..bits)
                    .filter(|i| b >> i & 1 == 1)
                    .fold(0, |r, i| r ^ (u << i))
                    & mask
            }
        };
        it.wrap(r as i128)
    }
}

named_enum! {
    /// An arithmetic built-in discharged by facts (R-OverflowFact): multiplication is outside
    /// the fragment (design decision 45), so it has no proved form.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum ProvedOp {
        Add => "add_proved",
        Sub => "sub_proved",
        Div => "div_proved",
        Rem => "rem_proved",
        Shl => "shl_proved",
        Shr => "shr_proved",
    }
}

impl ProvedOp {
    pub fn arith(self) -> ArithOp {
        match self {
            ProvedOp::Add => ArithOp::Add,
            ProvedOp::Sub => ArithOp::Sub,
            ProvedOp::Div => ArithOp::Div,
            ProvedOp::Rem => ArithOp::Rem,
            ProvedOp::Shl => ArithOp::Shl,
            ProvedOp::Shr => ArithOp::Shr,
        }
    }
    /// The surface operator that elaborates to it with no `Panic` in scope (surface.md §5).
    pub fn operator(self) -> &'static str {
        match self {
            ProvedOp::Add => "+",
            ProvedOp::Sub => "-",
            ProvedOp::Div => "/",
            ProvedOp::Rem => "%",
            ProvedOp::Shl => "<<",
            ProvedOp::Shr => ">>",
        }
    }
}

named_enum! {
    /// A raw-pointer built-in (systems.md §3.4, WP3.3). `is_unsafe` ones are U1/U2 and are
    /// rejected outside `unsafe` (R-UnsafeScope).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum RawOp {
        AllocRaw => "alloc_raw",
        PtrOffset => "ptr_offset",
        PtrRead => "ptr_read",
        PtrWrite => "ptr_write",
        PtrRef => "ptr_ref",
        PtrMut => "ptr_mut",
        PtrCopy => "ptr_copy",
        /// `ptr_move(src, dst, n)`: `ptr_copy` whose slot ranges may overlap (memmove).
        PtrMove => "ptr_move",
        FreeRaw => "free_raw",
        DestroyRaw => "destroy_raw",
        /// `ptr_slice(p, n)`: the `&Slice T` of `n` slots from `p` (decision 429).
        PtrSlice => "ptr_slice",
        /// `ptr_slice_mut(p, n)`: the `&mut Slice T` of `n` slots from `p`.
        PtrSliceMut => "ptr_slice_mut",
        /// `slice_ptr(s)`: the pointer to element 0 of a `&Slice T` or `&mut Slice T`.
        SlicePtr => "slice_ptr",
        /// `resize_raw[a](p, n, m)`: performs `a.resize` on `alloc_raw`'s block of `n` slots,
        /// to `m` slots in place; whether it did (design decision 52,
        /// research/alloc-storage.md).
        ResizeRaw => "resize_raw",
        /// `realloc_raw[a](p, n, m)`: `alloc_raw`'s block of `n` slots at `p` now holds `m`
        /// slots at the address returned, its first `min(n, m)` slots moved there; `p` is no
        /// longer storage (decision 1241): `a.resize` in place, else `a.alloc`, a copy and
        /// `a.free`.
        ReallocRaw => "realloc_raw",
        /// `bytes_storage(b)`: the bytes of `b` as storage of the calling allocator's own region.
        BytesStorage => "bytes_storage",
        /// `ptr_align_offset(p, a)`: the bytes from `p` to the next address aligned to `a`.
        PtrAlignOffset => "ptr_align_offset",
        /// `ptr_tag(p, t)`: `p` with its mark bits (the low address bits `T`'s alignment leaves
        /// zero) set to `t`, keeping its provenance (R-Provenance, decision 2001).
        PtrTag => "ptr_tag",
        /// `ptr_tag_of(p)`: the mark bits of `p`.
        PtrTagOf => "ptr_tag_of",
        /// `ptr_null<T>()`: the pointer with no provenance, address 0 (R-Provenance clause 2).
        PtrNull => "ptr_null",
        /// `ptr_is_null(p)`: whether `p` is `ptr_null`'s pointer, untagged.
        PtrIsNull => "ptr_is_null",
        /// `ptr_from_addr<T>(a)`: the `Ptr[foreign] T` at address `a`, memory C owns; only
        /// `unsafe` reaches through it (systems.md §3.5).
        PtrFromAddr => "ptr_from_addr",
        /// `ptr_addr(p)`: the address `p` is, mark bits included, with no provenance.
        PtrAddr => "ptr_addr",
        /// `ptr_cast<U>(p)`: the `Ptr[foreign] T` `p` as a `Ptr[foreign] U`.
        PtrCast => "ptr_cast",
        /// `fn_addr("sym")`: the address of the C function `sym`, one an extern of the program
        /// links or an export of it is (W-Link clause 7).
        FnAddr => "fn_addr",
        /// `mem_ptr(&m)`: the address of storage block `m: Mem[r]`, a `Ptr[r] u8` (decision
        /// 653).
        MemPtr => "mem_ptr",
        /// `mem_into_ptr(m)`: consumes block `m`, its address now the `unsafe` code's to give
        /// back.
        MemIntoPtr => "mem_into_ptr",
        /// `mem_from_ptr(p, n)`: the block of `n` bytes at `p`, asserting the caller owns them
        /// and hands them out once (decision 668).
        MemFromPtr => "mem_from_ptr",
        /// `layout_of<T>()`: `T`'s `Layout`; safe code holds only the layouts it is handed.
        LayoutOf => "layout_of",
        /// `layout_array<T>(n)`: the `Layout` of `n` `T`s, its size saturated (an allocation of
        /// it fails rather than being small).
        LayoutArray => "layout_array",
        /// `size_of<T>()`: `T`'s size in bytes, a `usize` (`Index::layout`): its stride in an
        /// array, padding and `align(N)` included. Safe: a number, no `Layout`.
        SizeOf => "size_of",
        /// `align_of<T>()`: `T`'s alignment in bytes, a `usize`.
        AlignOf => "align_of",
        /// `layout_new(size, align)`: a `Layout`, asserting `align` is a power of two and the
        /// size rounded up to it fits an `isize`.
        LayoutNew => "layout_new",
        /// `char_from_u32_unchecked(u)`: the `char` whose scalar value is `u`, asserting `u` is
        /// one (R-Char): what a decoder of text known to be UTF-8 makes without testing again.
        CharFromU32Unchecked => "char_from_u32_unchecked",
    }
}

impl RawOp {
    /// Whether the op is a U1/U2 built-in, allowed only inside `unsafe`, and whether its first
    /// operand is a raw pointer.
    fn row(self) -> (bool, bool) {
        match self {
            RawOp::PtrRead
            | RawOp::PtrWrite
            | RawOp::PtrRef
            | RawOp::PtrMut
            | RawOp::PtrCopy
            | RawOp::PtrMove
            | RawOp::FreeRaw
            | RawOp::DestroyRaw
            | RawOp::PtrSlice
            | RawOp::PtrSliceMut
            | RawOp::ResizeRaw
            | RawOp::ReallocRaw
            | RawOp::PtrTag
            | RawOp::MemFromPtr => (true, true),
            RawOp::BytesStorage
            | RawOp::MemPtr
            | RawOp::MemIntoPtr
            | RawOp::LayoutOf
            | RawOp::LayoutArray
            | RawOp::LayoutNew
            | RawOp::CharFromU32Unchecked => (true, false),
            RawOp::PtrOffset
            | RawOp::PtrAlignOffset
            | RawOp::PtrTagOf
            | RawOp::PtrIsNull
            | RawOp::PtrAddr
            | RawOp::PtrCast => (false, true),
            RawOp::AllocRaw
            | RawOp::SlicePtr
            | RawOp::PtrNull
            | RawOp::PtrFromAddr
            | RawOp::FnAddr
            | RawOp::SizeOf
            | RawOp::AlignOf => (false, false),
        }
    }

    pub fn is_unsafe(self) -> bool {
        self.row().0
    }

    pub fn takes_pointer(self) -> bool {
        self.row().1
    }
}

named_enum! {
    /// A device op (systems.md §11.3): what `slot_submit` hands the reactor under a slot's key.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum DeviceOp {
        Recv => "op_recv",
        Send => "op_send",
        ReadAt => "op_read_at",
        WriteAt => "op_write_at",
        Accept => "op_accept",
        Listen => "op_listen",
        Connect => "op_connect",
        /// `op_openat(dir, path, flags, mode)`: a file or directory beneath `dir` (R-Path), a file it
        /// creates with permissions `mode`.
        Openat => "op_openat",
        /// `op_close(fd)`: consumes any descriptor and answers the close's error (decision 4155).
        Close => "op_close",
        Poll => "op_poll",
        Timeout => "op_timeout",
        /// `op_now()`: the device's monotonic clock in nanoseconds, read at once; never in
        /// flight, so `sys_run`'s operand only (R-Sys clause 2).
        Now => "op_now",
        /// `op_realtime()`: the wall clock in nanoseconds since 1970-01-01T00:00:00Z, read at
        /// once; never in flight, so `sys_run`'s operand only (R-Sys clause 2).
        Realtime => "op_realtime",
        /// `op_getrandom(b)`: fills all of `b` with the device's entropy; never in flight, so
        /// `sys_run`'s operand only (R-Sys clause 2).
        Getrandom => "op_getrandom",
        /// `op_cwd()`: the working directory, the root's first directory (R-Path clause 3).
        Cwd => "op_cwd",
        /// `op_preopen(name)`: the directory the root was handed under `name` (R-Path clause 3).
        Preopen => "op_preopen",
        Mkdirat => "op_mkdirat",
        Removeat => "op_removeat",
        /// `op_renameat(dir, from, to, how)`: replaces `to` (`how` 0), refuses a taken one (1) or
        /// swaps the two (2).
        Renameat => "op_renameat",
        Size => "op_size",
        /// `op_list(dir, b, at)`: `dir`'s names, sorted, from the `at`th (systems.md §11.13).
        List => "op_list",
        /// `op_sync(f)`: brings what was written to file `f` to the device (`fdatasync`,
        /// systems.md §21.14).
        Sync => "op_sync",
        /// `op_statat(dir, path, follow, b)`: the metadata record (`StatField`) of `path` beneath
        /// `dir`, its last link followed when `follow` is 1 (systems.md §27.3).
        Statat => "op_statat",
        /// `op_fstat(f, b)`: the metadata record of an open descriptor.
        Fstat => "op_fstat",
        /// `op_readlinkat(dir, path, b)`: the target of the link `path` names (systems.md §27.4).
        Readlinkat => "op_readlinkat",
        /// `op_symlinkat(dir, target, path)`: makes `path` a link to `target` (systems.md §27.4).
        Symlinkat => "op_symlinkat",
        /// `op_linkat(dir, from, to)`: `to`, a second name of the file or link `from` names.
        Linkat => "op_linkat",
        /// `op_set_size(f, len, reserve)`: `f` cut or grown with zeros to `len` bytes, their blocks
        /// allocated first when `reserve` is 1.
        SetSize => "op_set_size",
        /// `op_lock(f, how)`: the descriptor's advisory lock, given up (0), shared (1) or exclusive
        /// (2), taken at once or `EAGAIN`.
        Lock => "op_lock",
        /// `op_bind(addr, flags)`: a UDP socket bound to an address record.
        Bind => "op_bind",
        /// `op_send_to(s, b, addr, until)`: one datagram.
        SendTo => "op_send_to",
        /// `op_recv_from(s, b, from, until)`: one datagram, its sender's record into `from`.
        RecvFrom => "op_recv_from",
        SetOption => "op_set_option",
        GetOption => "op_get_option",
        /// `op_resolve(name, b)`: the address records of a host's name.
        Resolve => "op_resolve",
        /// `op_spawn(prog, cwd, spec)`: runs the program of file `prog` in directory `cwd` with the
        /// arguments, environment and streams `spec` records, and answers a child descriptor, whose
        /// `op_recv` answers what the child writes and how it ends.
        Spawn => "op_spawn",
        /// `op_child_pipe(c, stream)`: this side's end of a child's pipe, once.
        ChildPipe => "op_child_pipe",
        /// `op_kill(c, signal)`: a signal to a child, or to the group it leads.
        Kill => "op_kill",
        /// `op_search_path()`: a descriptor of the directories `PATH` named as the program
        /// started, which finds programs to run and does nothing else (R-Path clause 11).
        SearchPath => "op_search_path",
        /// `op_find_program(path, name)`: the program `name` of a search path, to run alone.
        FindProgram => "op_find_program",
        /// `op_signals(set)`: a descriptor of the signals whose bits `set` has, which `op_recv`
        /// reads and `op_kill` sends (R-Device clause 17).
        Signals => "op_signals",
        /// `op_shutdown(s, how)`: `shutdown(2)` of a connection, reading (0), writing (1) or both
        /// (2) (systems.md §27.7).
        Shutdown => "op_shutdown",
        /// `op_sockname(s, peer, b)`: the socket's own address (`peer` 0) or its peer's (1), as an
        /// address record (`AddrField`).
        Sockname => "op_sockname",
        /// `op_park_timeout(d)`: a timer under `slot_submit`'s key that a `slot_wake` of the key
        /// completes early, answering `true`, else `false` once `d` ns passed (systems.md §27.6).
        ParkTimeout => "op_park_timeout",
    }
}

/// The simulated wall clock's reading at device clock 0, in nanoseconds since 1970: 1 000 000 000
/// s, 2001-09-09T01:46:40Z (systems.md §27.5). `op_realtime` answers it plus the device clock on
/// every simulated device, the interpreter's and rt.c's.
pub const SIM_WALL_EPOCH_NS: i64 = 1_000_000_000 * 1_000_000_000;

/// A field of the metadata record `op_statat` and `op_fstat` write (systems.md §27.3): a
/// projection of Linux's `struct statx`, little-endian, each field at its natural alignment. The
/// one statement of the layout: the interpreter writes by it, and rt_dev.h's record and std's
/// `fs::Metadata` decoder are to be checked against it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatField {
    /// `u32`: which fields hold, statx's `STATX_*` bits (`STAT_MASK_ALL`).
    Mask,
    /// `u32`: `st_mode`, the type (`FileKind`) and permission bits.
    Mode,
    Nlink,
    Uid,
    Gid,
    Blksize,
    /// `u64` from here.
    Ino,
    Size,
    /// In 512-byte units.
    Blocks,
    /// `makedev(major, minor)`, glibc's encoding.
    Dev,
    Rdev,
    /// `i64` seconds since 1970, then a `u32` of nanoseconds, for each time.
    AtimeSec,
    AtimeNsec,
    MtimeSec,
    MtimeNsec,
    CtimeSec,
    CtimeNsec,
    BtimeSec,
    BtimeNsec,
}

impl StatField {
    /// The record's length, which `op_statat` and `op_fstat` answer; a buffer shorter is `ERANGE`.
    pub const LEN: usize = 128;

    /// The field's byte offset and width.
    pub const fn span(self) -> (usize, usize) {
        match self {
            StatField::Mask => (0, 4),
            StatField::Mode => (4, 4),
            StatField::Nlink => (8, 4),
            StatField::Uid => (12, 4),
            StatField::Gid => (16, 4),
            StatField::Blksize => (20, 4),
            StatField::Ino => (24, 8),
            StatField::Size => (32, 8),
            StatField::Blocks => (40, 8),
            StatField::Dev => (48, 8),
            StatField::Rdev => (56, 8),
            StatField::AtimeSec => (64, 8),
            StatField::AtimeNsec => (72, 4),
            StatField::MtimeSec => (80, 8),
            StatField::MtimeNsec => (88, 4),
            StatField::CtimeSec => (96, 8),
            StatField::CtimeNsec => (104, 4),
            StatField::BtimeSec => (112, 8),
            StatField::BtimeNsec => (120, 4),
        }
    }
}

/// The record's `mask` with every statx bit the record carries: `TYPE`, `MODE`, `NLINK`, `UID`,
/// `GID`, `ATIME`, `MTIME`, `CTIME`, `INO`, `SIZE`, `BLOCKS` and `BTIME` (0x1 to 0x800).
pub const STAT_MASK_ALL: u32 = 0xfff;

/// A field of the address record every address operand is and `op_sockname` writes (systems.md
/// §27.2): the family, a zero byte, the port little-endian, the octets in order, IPv4's 4 or
/// IPv6's 16, then IPv6's scope. The one statement of the layout, as `StatField` is of the metadata
/// record's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddrField {
    /// `u8`: 4 for IPv4, 6 for IPv6.
    Family,
    /// `u16`, little-endian.
    Port,
    /// IPv4's four octets; IPv6's sixteen start here too.
    Ip,
    /// `u32`, little-endian: an IPv6 address's scope id.
    Scope,
}

impl AddrField {
    /// An IPv4 record's length, which `op_sockname` answers; a buffer shorter is `ERANGE`.
    pub const LEN: usize = 8;
    /// An IPv6 record's length, and the longest.
    pub const LEN_V6: usize = 24;
    /// The family byte of an IPv4 address.
    pub const IPV4: u8 = 4;
    /// The family byte of an IPv6 address.
    pub const IPV6: u8 = 6;

    /// The field's byte offset and width.
    pub const fn span(self) -> (usize, usize) {
        match self {
            AddrField::Family => (0, 1),
            AddrField::Port => (2, 2),
            AddrField::Ip => (4, 4),
            AddrField::Scope => (20, 4),
        }
    }
}

/// The lowest port a listen on port 0 takes (systems.md §27.7): Linux's default
/// `ip_local_port_range` starts there.
pub const EPHEMERAL_PORT: u16 = 32768;

/// A file's type as `st_mode >> 12` names it (`S_IFMT`'s values): a record's mode and the kind
/// byte before each name of an `op_list` listing (systems.md §27.3, §27.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FileKind {
    Fifo = 1,
    CharDevice = 2,
    Dir = 4,
    BlockDevice = 6,
    File = 8,
    Link = 10,
    Socket = 12,
}

impl FileKind {
    /// Its type bits in `st_mode`.
    pub const fn mode(self) -> u32 {
        (self as u32) << 12
    }
}

/// An operand of a device op. The borrows are device loans (R-Device clause 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeviceParam {
    /// `&Fd`
    FdRef,
    /// `Fd`, consumed (`op_close`)
    Fd,
    /// `&mut Slice u8`: a buffer the device writes
    BufMut,
    /// `&Slice u8`: a buffer the device reads
    Buf,
    /// `usize`: a file offset
    Off,
    Int,
}

impl DeviceOp {
    /// The device op a call writes (`op_*(…)`, the operand of `slot_submit` or `sys_run`) and
    /// its operands.
    pub fn of_call(e: &Expr) -> Option<(DeviceOp, &[Expr])> {
        match &e.kind {
            ExprKind::Call { callee, args, .. } => match Builtin::from_name(callee) {
                Some(Builtin::Device(op)) => Some((op, args)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The op's code in the runtime's device table (`DEV_*` in rt.c): fixed, not its `ALL` index.
    pub const fn code(self) -> i64 {
        match self {
            DeviceOp::Recv => 0,
            DeviceOp::Send => 1,
            DeviceOp::ReadAt => 2,
            DeviceOp::WriteAt => 3,
            DeviceOp::Accept => 4,
            DeviceOp::Listen => 5,
            DeviceOp::Openat => 6,
            DeviceOp::Close => 7,
            DeviceOp::Poll => 8,
            DeviceOp::Timeout => 9,
            DeviceOp::Connect => 10,
            DeviceOp::Now => 11,
            DeviceOp::Cwd => 12,
            DeviceOp::Mkdirat => 13,
            DeviceOp::Removeat => 14,
            DeviceOp::Renameat => 15,
            DeviceOp::Size => 16,
            DeviceOp::List => 17,
            DeviceOp::Preopen => 18,
            DeviceOp::Getrandom => 19,
            DeviceOp::Sync => 20,
            DeviceOp::Realtime => 21,
            DeviceOp::Statat => 22,
            DeviceOp::Fstat => 23,
            DeviceOp::Readlinkat => 24,
            DeviceOp::Symlinkat => 25,
            DeviceOp::Shutdown => 26,
            DeviceOp::Sockname => 27,
            DeviceOp::ParkTimeout => 28,
            DeviceOp::Linkat => 29,
            DeviceOp::SetSize => 30,
            DeviceOp::Lock => 31,
            DeviceOp::Bind => 32,
            DeviceOp::SendTo => 33,
            DeviceOp::RecvFrom => 34,
            DeviceOp::SetOption => 35,
            DeviceOp::GetOption => 36,
            DeviceOp::Resolve => 37,
            DeviceOp::Spawn => 38,
            DeviceOp::ChildPipe => 39,
            DeviceOp::Kill => 40,
            DeviceOp::SearchPath => 41,
            DeviceOp::FindProgram => 42,
            DeviceOp::Signals => 43,
        }
    }

    pub const fn params(self) -> &'static [DeviceParam] {
        use DeviceParam as P;
        match self {
            DeviceOp::Recv => &[P::FdRef, P::BufMut, P::Int],
            DeviceOp::Send => &[P::FdRef, P::Buf, P::Int],
            DeviceOp::SendTo => &[P::FdRef, P::Buf, P::Buf, P::Int],
            DeviceOp::RecvFrom => &[P::FdRef, P::BufMut, P::BufMut, P::Int],
            DeviceOp::ReadAt => &[P::FdRef, P::BufMut, P::Off],
            DeviceOp::WriteAt => &[P::FdRef, P::Buf, P::Off],
            DeviceOp::Accept
            | DeviceOp::Lock
            | DeviceOp::GetOption
            | DeviceOp::ChildPipe
            | DeviceOp::Kill => &[P::FdRef, P::Int],
            DeviceOp::Spawn => &[P::FdRef, P::FdRef, P::Buf],
            DeviceOp::Listen => &[P::Buf, P::Int, P::Int],
            DeviceOp::Bind | DeviceOp::Connect => &[P::Buf, P::Int],
            DeviceOp::Openat => &[P::FdRef, P::Buf, P::Int, P::Int],
            DeviceOp::Close => &[P::Fd],
            DeviceOp::Poll | DeviceOp::SetOption => &[P::FdRef, P::Int, P::Int],
            DeviceOp::Timeout | DeviceOp::ParkTimeout | DeviceOp::Signals => &[P::Int],
            DeviceOp::Now | DeviceOp::Realtime | DeviceOp::Cwd | DeviceOp::SearchPath => &[],
            DeviceOp::Preopen => &[P::Buf],
            DeviceOp::Getrandom => &[P::BufMut],
            DeviceOp::Resolve => &[P::Buf, P::BufMut, P::Int],
            DeviceOp::Removeat | DeviceOp::FindProgram => &[P::FdRef, P::Buf],
            DeviceOp::Mkdirat => &[P::FdRef, P::Buf, P::Int],
            DeviceOp::Renameat => &[P::FdRef, P::Buf, P::Buf, P::Int],
            DeviceOp::SetSize => &[P::FdRef, P::Off, P::Int],
            DeviceOp::Size | DeviceOp::Sync => &[P::FdRef],
            DeviceOp::List => &[P::FdRef, P::BufMut, P::Off],
            DeviceOp::Statat => &[P::FdRef, P::Buf, P::Int, P::BufMut],
            DeviceOp::Fstat => &[P::FdRef, P::BufMut],
            DeviceOp::Readlinkat => &[P::FdRef, P::Buf, P::BufMut],
            DeviceOp::Symlinkat | DeviceOp::Linkat => &[P::FdRef, P::Buf, P::Buf],
            DeviceOp::Shutdown => &[P::FdRef, P::Int],
            DeviceOp::Sockname => &[P::FdRef, P::Int, P::BufMut],
        }
    }

    /// Whether the op names a file by a path beneath its first operand, a directory (R-Path).
    pub const fn takes_path(self) -> bool {
        matches!(
            self,
            DeviceOp::Openat
                | DeviceOp::Mkdirat
                | DeviceOp::Removeat
                | DeviceOp::Renameat
                | DeviceOp::Statat
                | DeviceOp::Readlinkat
                | DeviceOp::Symlinkat
                | DeviceOp::Linkat
        )
    }

    /// Whether the op consumes its descriptor: `op_close`.
    pub const fn closes(self) -> bool {
        matches!(self, DeviceOp::Close)
    }

    /// The op's kind (R-Device clause 9): which carriers take it and what fault §4's
    /// `device-fault` may give its completion.
    pub const fn kind(self) -> DeviceKind {
        match self {
            DeviceOp::Recv
            | DeviceOp::Send
            | DeviceOp::Accept
            | DeviceOp::SendTo
            | DeviceOp::RecvFrom => DeviceKind::Socket,
            DeviceOp::Connect | DeviceOp::Poll => DeviceKind::Wait,
            DeviceOp::Timeout => DeviceKind::Timer,
            DeviceOp::ReadAt | DeviceOp::WriteAt => DeviceKind::FileAccess,
            DeviceOp::Listen
            | DeviceOp::Close
            | DeviceOp::Size
            | DeviceOp::List
            | DeviceOp::Openat
            | DeviceOp::Mkdirat
            | DeviceOp::Removeat
            | DeviceOp::Renameat
            | DeviceOp::Cwd
            | DeviceOp::Preopen
            | DeviceOp::Sync
            | DeviceOp::Statat
            | DeviceOp::Fstat
            | DeviceOp::Readlinkat
            | DeviceOp::Symlinkat
            | DeviceOp::Linkat
            | DeviceOp::SetSize
            | DeviceOp::Lock
            | DeviceOp::Bind
            | DeviceOp::SetOption
            | DeviceOp::GetOption
            | DeviceOp::Resolve
            | DeviceOp::Spawn
            | DeviceOp::ChildPipe
            | DeviceOp::Kill
            | DeviceOp::SearchPath
            | DeviceOp::FindProgram
            | DeviceOp::Signals
            | DeviceOp::Shutdown
            | DeviceOp::Sockname => DeviceKind::Prompt,
            DeviceOp::Now | DeviceOp::Realtime | DeviceOp::Getrandom => DeviceKind::AtCall,
            DeviceOp::ParkTimeout => DeviceKind::Parked,
        }
    }

    /// Whether `sys_try` admits the op: a socket op, which a kernel answers `EAGAIN` rather
    /// than waiting (R-Sys clause 5).
    pub const fn tries(self) -> bool {
        matches!(self.kind(), DeviceKind::Socket)
    }

    /// Whether `sys_run_in` admits the op: one whose wait a cancel request can end (R-Sys
    /// clause 7).
    pub const fn waits(self) -> bool {
        matches!(
            self.kind(),
            DeviceKind::Socket | DeviceKind::Wait | DeviceKind::Timer
        )
    }

    /// Whether `slot_submit` admits the op: every op but `op_now`, `op_realtime` and
    /// `op_getrandom`, clock reads and an entropy read that complete where they are made and so
    /// are never in flight (R-Device clause 9).
    pub const fn submits(self) -> bool {
        !matches!(self.kind(), DeviceKind::AtCall)
    }

    /// Whether `sys_run` admits the op: every op but `op_park_timeout`, whose wait only a
    /// `slot_wake` of its key cuts short, and `sys_run` holds no key (R-Device clause 9).
    pub const fn runs(self) -> bool {
        !matches!(self.kind(), DeviceKind::Parked)
    }

    /// The errno a fault fails the op with (§4's `device-fault`, `slot_fail_at`'s), where one
    /// may: an op a native thread that cannot attach a device worker fails (decision 576),
    /// `ECONNRESET` (104) on a socket, `EIO` (5) for a file access.
    pub const fn fault(self) -> Option<i64> {
        match self.kind() {
            DeviceKind::Socket | DeviceKind::Wait => Some(104),
            DeviceKind::FileAccess => Some(5),
            DeviceKind::Timer | DeviceKind::Parked | DeviceKind::Prompt | DeviceKind::AtCall => {
                None
            }
        }
    }

    /// The type its completion resumes the submitting continuation with: a count or an `Fd`,
    /// else a positive errno.
    pub fn result(self) -> Ty {
        let result = |t: Ty| Ty::Named("Result".into(), None, vec![t, Ty::Int]);
        match self {
            DeviceOp::Recv
            | DeviceOp::Send
            | DeviceOp::ReadAt
            | DeviceOp::WriteAt
            | DeviceOp::Size
            | DeviceOp::List
            | DeviceOp::Statat
            | DeviceOp::Fstat
            | DeviceOp::Readlinkat
            | DeviceOp::SendTo
            | DeviceOp::RecvFrom
            | DeviceOp::Resolve
            | DeviceOp::Sockname => result(Ty::Fixed(IntTy::Usize)),
            DeviceOp::Poll | DeviceOp::GetOption => result(Ty::Int),
            DeviceOp::Now | DeviceOp::Realtime => Ty::Int,
            DeviceOp::Accept
            | DeviceOp::Listen
            | DeviceOp::Connect
            | DeviceOp::Bind
            | DeviceOp::Spawn
            | DeviceOp::ChildPipe
            | DeviceOp::SearchPath
            | DeviceOp::FindProgram
            | DeviceOp::Signals
            | DeviceOp::Openat
            | DeviceOp::Cwd
            | DeviceOp::Preopen => result(Ty::Fd),
            DeviceOp::Mkdirat
            | DeviceOp::Removeat
            | DeviceOp::Renameat
            | DeviceOp::Close
            | DeviceOp::Sync
            | DeviceOp::Symlinkat
            | DeviceOp::Linkat
            | DeviceOp::SetSize
            | DeviceOp::Lock
            | DeviceOp::SetOption
            | DeviceOp::Kill
            | DeviceOp::Shutdown => result(Ty::Unit),
            DeviceOp::Timeout | DeviceOp::Getrandom => Ty::Unit,
            DeviceOp::ParkTimeout => Ty::Bool,
        }
    }
}

impl DeviceParam {
    pub fn ty(self) -> Ty {
        match self {
            DeviceParam::FdRef => Ty::Borrow(Mutability::Shared, Box::new(Ty::Fd), None),
            DeviceParam::Fd => Ty::Fd,
            DeviceParam::BufMut => Ty::byte_view(Mutability::Mut),
            DeviceParam::Buf => Ty::byte_view(Mutability::Shared),
            DeviceParam::Off => Ty::Fixed(IntTy::Usize),
            DeviceParam::Int => Ty::Int,
        }
    }
}

/// A device op's kind (R-Device clause 9): which carriers take it and its fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeviceKind {
    /// `op_recv`, `op_send`, `op_accept`, `op_send_to`, `op_recv_from`: every carrier, `sys_try` too; `ECONNRESET`.
    Socket,
    /// `op_connect`, `op_poll`: every carrier but `sys_try`; `ECONNRESET`.
    Wait,
    /// `op_timeout`: every carrier but `sys_try`; no fault.
    Timer,
    /// `op_park_timeout`: `slot_submit` alone, whose key a `slot_wake` reaches; no fault.
    Parked,
    /// `op_read_at`, `op_write_at`: `slot_submit` and `sys_run`; `EIO`.
    FileAccess,
    /// `op_listen`, `op_close` and the other file ops: `slot_submit` and `sys_run`; no fault.
    Prompt,
    /// `op_now`, `op_realtime`, `op_getrandom`: read where made, never in flight, so `sys_run`
    /// alone.
    AtCall,
}

named_enum! {
    /// A continuation-table op (systems.md §11): the first operand is a handler's `Slots`
    /// field.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum SlotOp {
        New => "slot_new",
        Park => "slot_park",
        Wake => "slot_wake",
        PushReady => "slot_push_ready",
        Next => "slot_next",
        Take => "slot_take",
        Done => "slot_done",
        Parked => "slot_parked",
        TakeParked => "slot_take_parked",
        Drop => "slot_drop",
        Reap => "slot_reap",
        Cancel => "slot_cancel",
        CancelAll => "slot_cancel_all",
        Inflight => "slot_inflight",
        Enabled => "slot_enabled",
        ReapAt => "slot_reap_at",
        FailAt => "slot_fail_at",
        ShortAt => "slot_short_at",
        /// `slot_bytes_at[lb](self.s, i)`: how the `i`th enabled `Loopback` entry may misbehave:
        /// the bytes its op would move whole when it has a fault (`DeviceOp::fault`; 0 for one
        /// that moves no bytes), -1 when it has none or `i` is not below the count.
        BytesAt => "slot_bytes_at",
        /// `slot_label_at[lb](self.s, i, peer)`: the label the `i`th enabled `Loopback` entry
        /// carries, or with `peer` the label of the socket its op reaches (a connection's peer,
        /// the listener a `connect` names), -1 when it reaches none or `i` is not below the count.
        LabelAt => "slot_label_at",
        /// `slot_timed[lb](self.s)`: the `Loopback` waits in flight that have a deadline, enabled
        /// or not, which the next two number in submission order.
        Timed => "slot_timed",
        /// `slot_until_at[lb](self.s, i)`: the `i`th's deadline as its op was given it, the `Int`
        /// maximum when there is none.
        UntilAt => "slot_until_at",
        /// `slot_end_at[lb](self.s, i, e)`: ends the `i`th with `Err(e)`, moving nothing.
        EndAt => "slot_end_at",
        /// `slot_label(self.s, l)`: the label the running thread's continuations take entering
        /// the table from now on is `l`; answers the one it was. `slot_take` and
        /// `slot_take_parked` set it to the label of the continuation they hand out, so in a clause
        /// it is the running task's: the process it belongs to (systems.md §21.12).
        Label => "slot_label",
        /// `slot_kill[c](self.s, l)`: ends label `l`'s tasks: each continuation parked under it
        /// is readied, for its resumer to cancel, and each `once` op in flight under it is asked
        /// to cancel, as `slot_cancel` asks.
        Kill => "slot_kill",
        /// `slot_killed(self.s)`: whether the running thread's label was ended by `slot_kill`.
        Killed => "slot_killed",
        /// `slot_group(self.s)`: a fresh `Group` of the table (R-Device clause 15).
        Group => "slot_group",
        /// `slot_group_join(self.s, &g, k)`: parks the clause's own `k` until `g` counts no task.
        GroupJoin => "slot_group_join",
        /// `slot_group_close(self.s, g)`: ends `g`, which counts no task, else halts.
        GroupClose => "slot_group_close",
        /// `slot_group_cancel(self.s, &g)`: requests a cancel of each task of `g`, as
        /// `slot_kill` does of a label's.
        GroupCancel => "slot_group_cancel",
        /// `slot_group_cancelled(self.s)`: whether the running task's group was cancelled.
        GroupCancelled => "slot_group_cancelled",
        /// `slot_joined_parked(self.s)`: whether a task of a group whose join is parked is
        /// parked (`finally`'s sweep).
        JoinedParked => "slot_joined_parked",
        /// `slot_take_joined_parked(self.s)`: the first such task, its key used up.
        TakeJoinedParked => "slot_take_joined_parked",
    }
}

impl SlotOp {
    /// Whether the op is the scheduler loop's, written only in `finally` (R-Par): a clause runs
    /// inside one of the tasks it would wait for. `slot_cancel_all` readies nothing, so a clause
    /// may request it (R-Par clause 11).
    pub fn finally_only(self) -> bool {
        match self {
            SlotOp::Next
            | SlotOp::Take
            | SlotOp::Done
            | SlotOp::Parked
            | SlotOp::TakeParked
            | SlotOp::Drop
            | SlotOp::Reap
            | SlotOp::Inflight
            | SlotOp::Enabled
            | SlotOp::ReapAt
            | SlotOp::FailAt
            | SlotOp::ShortAt
            | SlotOp::BytesAt
            | SlotOp::LabelAt
            | SlotOp::Timed
            | SlotOp::UntilAt
            | SlotOp::EndAt
            | SlotOp::JoinedParked
            | SlotOp::TakeJoinedParked => true,
            SlotOp::New
            | SlotOp::Park
            | SlotOp::Wake
            | SlotOp::PushReady
            | SlotOp::Cancel
            | SlotOp::CancelAll
            | SlotOp::Label
            | SlotOp::Kill
            | SlotOp::Killed
            | SlotOp::Group
            | SlotOp::GroupJoin
            | SlotOp::GroupClose
            | SlotOp::GroupCancel
            | SlotOp::GroupCancelled => false,
        }
    }

    /// Whether the op is one of a table's groups' (R-Device clause 15).
    pub fn grouped(self) -> bool {
        matches!(
            self,
            SlotOp::Group
                | SlotOp::GroupJoin
                | SlotOp::GroupClose
                | SlotOp::GroupCancel
                | SlotOp::GroupCancelled
                | SlotOp::JoinedParked
                | SlotOp::TakeJoinedParked
        )
    }
}

named_enum! {
    /// An atomic-cell built-in (`atomic(v)` makes one; the rest take `&Atomic[T]`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum AtomicOp {
        New => "atomic",
        Load => "atomic_load",
        Store => "atomic_store",
        Swap => "atomic_swap",
        FetchAdd => "fetch_add",
        FetchSub => "fetch_sub",
        /// `fetch_and`, `fetch_or`, `fetch_xor`: bitwise on an integer or `Bool` cell.
        FetchAnd => "fetch_and",
        FetchOr => "fetch_or",
        FetchXor => "fetch_xor",
        /// `fetch_max`, `fetch_min`: on an integer cell, signed or unsigned as its type is.
        FetchMax => "fetch_max",
        FetchMin => "fetch_min",
        CompareExchange => "compare_exchange",
        /// `compare_exchange_weak`: may fail though the cell held `old` (natively `cmpxchg
        /// weak`); the interpreter never fails it spuriously, one behaviour the weak form
        /// allows.
        CompareExchangeWeak => "compare_exchange_weak",
        /// `atomic_into_inner(a)`: consumes an owned cell, giving what it holds; no ordering.
        IntoInner => "atomic_into_inner",
    }
}

impl AtomicOp {
    /// Whether the op is `fetch_and`, `fetch_or` or `fetch_xor`.
    pub fn bitwise(self) -> bool {
        matches!(
            self,
            AtomicOp::FetchAnd | AtomicOp::FetchOr | AtomicOp::FetchXor
        )
    }
}

named_enum! {
    /// A pool built-in on generation-checked handles (R-GenCheck).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum GenOp {
        New => "gen_new",
        Get => "gen_get",
        Set => "gen_set",
        Free => "gen_free",
        Live => "gen_live",
    }
}

named_enum! {
    /// A conversion `op<S, D>(x)` between integer and float types (R-Convert).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum ConvertOp {
        From => "from",
        TryFrom => "try_from",
        Wrap => "wrap",
        Sat => "sat",
        /// Integer → float and `f64` → `f32`: the nearest value, ties to even (systems.md
        /// §1.7).
        Nearest => "nearest",
    }
}

named_enum! {
    /// A float built-in (systems.md §1.7): every one correctly rounded, none performs anything.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum FloatOp {
        Add => "fadd",
        Sub => "fsub",
        Mul => "fmul",
        Div => "fdiv",
        Rem => "frem",
        Neg => "fneg",
        Abs => "fabs",
        Sqrt => "fsqrt",
        Floor => "ffloor",
        Ceil => "fceil",
        Trunc => "ftrunc",
        Round => "fround",
        MulAdd => "fmul_add",
        Min => "fmin",
        Max => "fmax",
        IsNan => "fis_nan",
        ToBits => "fto_bits",
        /// `ffrom_bits<F>(u)`: its one type argument names the float type.
        FromBits => "ffrom_bits",
    }
}

named_enum! {
    /// A `Simd`/`Mask` built-in with no scalar counterpart (systems.md §18.2); the scalar
    /// built-ins take vectors lane-wise themselves.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum SimdOp {
        /// `simd_splat<V>(x)`: every lane `x`.
        Splat => "simd_splat",
        /// `simd_lane(v, k)`: lane `k`, `k < N` proved (R-EntryFact).
        Lane => "simd_lane",
        /// `simd_with_lane(v, k, x)`: `v` with lane `k` replaced.
        WithLane => "simd_with_lane",
        Eq => "simd_eq",
        Lt => "simd_lt",
        Le => "simd_le",
        Gt => "simd_gt",
        Ge => "simd_ge",
        /// `simd_select(m, a, b)`: lane `k` of `a` where `m` is set, else of `b`.
        Select => "simd_select",
        /// `mask_any(m)`, `mask_all(m)`: `Bool`.
        Any => "mask_any",
        All => "mask_all",
        /// `mask_bits(m)`: `u64`, lane `k` at bit `k`.
        Bits => "mask_bits",
        /// `mask_first(m)`: `Option<usize>`, the lowest set lane.
        First => "mask_first",
        /// `mask_count(m)`: `usize`, the number of set lanes.
        Count => "mask_count",
        /// Integers wrapping; floats in the fixed pairwise order.
        ReduceAdd => "simd_reduce_add",
        ReduceMin => "simd_reduce_min",
        ReduceMax => "simd_reduce_max",
        ReduceAnd => "simd_reduce_and",
        ReduceOr => "simd_reduce_or",
        ReduceXor => "simd_reduce_xor",
        Reverse => "simd_reverse",
        /// `simd_lookup16(v, t)`: lane `k` is lane `(k - k % 16) + (v[k] & 15)` of `t`, `v` a
        /// `Simd[n] u8` with `n >= 16` and `t` a `Simd[16] u8` (the same table for every 16
        /// lanes, the base `k - k % 16` read as 0) or a `Simd[n] u8` (a table per 16 lanes).
        Lookup16 => "simd_lookup16",
        /// `simd_madd(a, b)`: `a`, `b` two `Simd[2n] i16`, a `Simd[n] i32` whose lane `k` is
        /// `a[2k] * b[2k] + a[2k+1] * b[2k+1]`, the sum wrapping (x86's `pmaddwd`).
        Madd => "simd_madd",
        /// `simd_saturating_madd(a, b)`: `a` a `Simd[2n] u8`, `b` a `Simd[2n] i8`, a `Simd[n]
        /// i16` whose lane `k` is `a[2k] * b[2k] + a[2k+1] * b[2k+1]`, each product exact and
        /// the sum clamped to `i16` (x86's `pmaddubsw`).
        SaturatingMadd => "simd_saturating_madd",
        /// `simd_from_array(a)`: the `Simd[n] T` of an `Array[n] T`, lane `k` element `k`.
        FromArray => "simd_from_array",
        /// `simd_to_array(v)`: the `Array[n] T` of a `Simd[n] T`, element `k` lane `k`.
        ToArray => "simd_to_array",
        /// `simd_bitcast<W>(v)`: `v`'s bytes as the `Simd` type `W` of the same size, lane `k`
        /// of `W` the bytes `k * size(U) ..` of `v`'s lanes laid out little-endian.
        Bitcast => "simd_bitcast",
        /// `simd_load<V>(s, i)`: lanes `s[i .. i + N]`, proved, or `[p]` panicking.
        Load => "simd_load",
        /// `simd_store(s, i, v)`: `v` into `s[i .. i + N]`, proved, or `[p]` panicking.
        Store => "simd_store",
    }
}

impl SimdOp {
    /// The comparison a `simd_eq` … `simd_ge` makes per lane.
    pub fn cmp(self) -> Option<BinOp> {
        Some(match self {
            SimdOp::Eq => BinOp::Eq,
            SimdOp::Lt => BinOp::Lt,
            SimdOp::Le => BinOp::Le,
            SimdOp::Gt => BinOp::Gt,
            SimdOp::Ge => BinOp::Ge,
            _ => return None,
        })
    }
}

named_enum! {
    /// A byte operation on a slice of `u8` or a `Str` (R-Bytes).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum BytesOp {
        Len => "bytes_len",
        At => "byte_at",
        Set => "byte_set",
        Get => "byte_get",
        Put => "byte_put",
        Slice => "slice",
        SliceMut => "slice_mut",
        StrLen => "str_len",
        StrByte => "str_byte",
        StrBytes => "str_bytes",
        PutStr => "put_str",
        PutBytes => "put_bytes",
        /// `copy_bytes[p](dst, src)`: every byte of `src` over every byte of `dst`, of equal
        /// lengths (Rust's `copy_from_slice`, decision 4501).
        Copy => "copy_bytes",
        /// `bytes_align_offset(b, n)`: the bytes from `b`'s first byte to the next address
        /// that is a multiple of `n`, below `n`; it reads no byte (R-Bytes *Alignment*).
        AlignOffset => "bytes_align_offset",
        /// `map_bytes(f)`: the snapshot a descriptor opened with `MAP` holds, the empty view for
        /// any other (R-Path clause 6).
        MapBytes => "map_bytes",
    }
}

impl BytesOp {
    pub fn signature(self) -> (Vec<Ty>, Ty) {
        use Mutability::{Mut, Shared};
        let view = Ty::byte_view;
        let usize_t = || Ty::Fixed(IntTy::Usize);
        let u8_t = || Ty::Fixed(IntTy::U8);
        match self {
            BytesOp::Len => (vec![view(Shared)], usize_t()),
            BytesOp::At => (vec![view(Shared), usize_t()], u8_t()),
            BytesOp::Set => (vec![view(Mut), usize_t(), u8_t()], Ty::Unit),
            BytesOp::Get => (
                vec![view(Shared), usize_t()],
                Ty::Named("Option".into(), None, vec![u8_t()]),
            ),
            BytesOp::Put => (vec![view(Mut), usize_t(), u8_t()], Ty::Bool),
            BytesOp::Slice => (vec![view(Shared), usize_t(), usize_t()], view(Shared)),
            BytesOp::SliceMut => (vec![view(Mut), usize_t(), usize_t()], view(Mut)),
            BytesOp::StrLen => (vec![Ty::Str], usize_t()),
            BytesOp::StrByte => (vec![Ty::Str, usize_t()], u8_t()),
            BytesOp::StrBytes => (vec![Ty::Str], view(Shared)),
            BytesOp::PutStr => (vec![view(Mut), usize_t(), Ty::Str], usize_t()),
            BytesOp::PutBytes => (vec![view(Mut), usize_t(), view(Shared)], usize_t()),
            BytesOp::Copy => (vec![view(Mut), view(Shared)], Ty::Unit),
            BytesOp::AlignOffset => (vec![view(Shared), usize_t()], usize_t()),
            BytesOp::MapBytes => (
                vec![Ty::Borrow(Shared, Box::new(Ty::Fd), None)],
                view(Shared),
            ),
        }
    }

    /// Whether the op traps on an out-of-range index, so names a `Panic` capability;
    /// `byte_get` and `byte_put` report it in their result instead.
    pub fn panics(self) -> bool {
        match self {
            BytesOp::At
            | BytesOp::Set
            | BytesOp::Slice
            | BytesOp::SliceMut
            | BytesOp::StrByte
            | BytesOp::PutStr
            | BytesOp::PutBytes
            | BytesOp::Copy => true,
            BytesOp::Len
            | BytesOp::Get
            | BytesOp::Put
            | BytesOp::StrLen
            | BytesOp::StrBytes
            | BytesOp::AlignOffset
            | BytesOp::MapBytes => false,
        }
    }

    /// The proved form's parameter names and entry facts, when the op has one: written
    /// without `[p]`, it traps never, and each call must entail the facts with the parameters
    /// replaced by its arguments (R-EntryFact; `b.len` is the view's length, `s.len` the
    /// string's). `put_str` and `put_bytes` have none: `at + s.len` sums two terms; `copy_bytes`
    /// entails `src.len == dst.len`.
    pub fn proved(self) -> Option<ProvedForm> {
        use FactOp::{Le, Lt};
        match self {
            BytesOp::At => Some((&["b", "i"], &[("i", Lt, "b.len")])),
            BytesOp::Set => Some((&["b", "i", "v"], &[("i", Lt, "b.len")])),
            BytesOp::Slice | BytesOp::SliceMut => {
                Some((&["b", "lo", "hi"], &[("lo", Le, "hi"), ("hi", Le, "b.len")]))
            }
            BytesOp::StrByte => Some((&["s", "i"], &[("i", Lt, "s.len")])),
            BytesOp::Copy => Some((&["dst", "src"], &[("src.len", FactOp::Eq, "dst.len")])),
            BytesOp::PutStr
            | BytesOp::PutBytes
            | BytesOp::Len
            | BytesOp::Get
            | BytesOp::Put
            | BytesOp::StrLen
            | BytesOp::StrBytes
            | BytesOp::AlignOffset
            | BytesOp::MapBytes => None,
        }
    }
}

named_enum! {
    /// An inline-array built-in (R-Array, systems.md §22): `array_empty<T>()` and
    /// `array_repeat(x, n)` make one, the rest read, replace or borrow an element or view the
    /// whole as a `Slice`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum ArrayOp {
        /// `array_empty<T>()`: the array of no `T`, of any element type.
        Empty => "array_empty",
        /// `array_repeat(x, n)`: `n` copies of a `copy` `x`, `n` a literal or `usize` `const`.
        Repeat => "array_repeat",
        /// `array_get[p](a, i)`: a copy of `a[i]`, of a `copy` `T`; written without `[p]`, the
        /// call entails `i < a.len`, as each element built-in's does.
        Get => "array_get",
        /// `array_replace[p](a, i, x)`: `x` into `a[i]`, returning the element it replaces.
        Replace => "array_replace",
        /// `array_ref[p](a, i)`: `&a[i]`.
        Ref => "array_ref",
        /// `array_mut[p](a, i)`: `&mut a[i]`, as `array_ref`.
        Mut => "array_mut",
        /// `array_view(a)`: the `&Slice T` of `a`'s `n` elements.
        View => "array_view",
        /// `array_view_mut(a)`: the `&mut Slice T` of them.
        ViewMut => "array_view_mut",
    }
}

impl ArrayOp {
    /// Whether it takes the array `&mut` (`array_replace`, `array_mut`, `array_view_mut`).
    pub fn writes(self) -> bool {
        matches!(self, ArrayOp::Replace | ArrayOp::Mut | ArrayOp::ViewMut)
    }

    /// The proved form's parameter names and entry facts (`BytesOp::proved`): the element
    /// borrows' `i < a.len`, `a.len` the array's length.
    pub fn proved(self) -> Option<ProvedForm> {
        match self {
            ArrayOp::Get | ArrayOp::Ref | ArrayOp::Mut => {
                Some((&["a", "i"], &[("i", FactOp::Lt, "a.len")]))
            }
            ArrayOp::Replace => Some((&["a", "i", "x"], &[("i", FactOp::Lt, "a.len")])),
            ArrayOp::Empty | ArrayOp::Repeat | ArrayOp::View | ArrayOp::ViewMut => None,
        }
    }
}

/// A byte built-in's proved form (`BytesOp::proved`): its parameter names and its entry facts
/// `(lhs, op, rhs)` over them.
pub type ProvedForm = (
    &'static [&'static str],
    &'static [(&'static str, FactOp, &'static str)],
);

named_enum! {
    /// A fixed-width integer `T` read from or written to the `size_of(T)` bytes of a `u8` view
    /// or a `Str` at `at` (`Builtin::Word`), most significant byte first (`_be`) or last
    /// (`_le`). Like `byte_at`, each traps at `[p]` when the window passes the end, and written
    /// without `[p]` is the proved form whose call entails `at + size_of(T) <= b.len`
    /// (R-EntryFact).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum WordOp {
        LoadBe => "load_be",
        LoadLe => "load_le",
        StoreBe => "store_be",
        StoreLe => "store_le",
        StrLoadBe => "str_load_be",
        StrLoadLe => "str_load_le",
    }
}

impl WordOp {
    /// Whether the window holds the most significant byte first.
    pub fn big(self) -> bool {
        matches!(self, WordOp::LoadBe | WordOp::StoreBe | WordOp::StrLoadBe)
    }

    /// Whether it writes the window (through a `&mut Slice u8`) rather than reading it.
    pub fn stores(self) -> bool {
        matches!(self, WordOp::StoreBe | WordOp::StoreLe)
    }

    /// Whether it reads a `Str` rather than a `u8` view.
    pub fn on_str(self) -> bool {
        matches!(self, WordOp::StrLoadBe | WordOp::StrLoadLe)
    }
}

/// Which capabilities a built-in names in `[…]` (`Spec::caps`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapArity {
    None,
    /// A panic site: one `Panic` capability.
    Panic,
    /// One backing `Alloc` capability.
    Alloc,
    /// The root's device capability, `Reactor` or `Loopback` (R-Device clause 1).
    Device,
    /// The root's `Loopback` alone: the simulated network's order is the program's (R-Device
    /// clause 11).
    Loopback,
    /// The root's `Sys` (R-Sys).
    Sys,
    /// Whatever the built-in's own rule admits (`free_raw`, `destroy_raw`).
    Any,
}

/// How many type arguments a built-in takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeArity {
    Exact(usize),
    /// The atomic and mutex built-ins: the payload type, or inferred from the operand.
    AtMostOne,
}

impl TypeArity {
    pub fn admits(self, n: usize) -> bool {
        match self {
            TypeArity::Exact(k) => n == k,
            TypeArity::AtMostOne => n <= 1,
        }
    }
}

/// The operation of an arithmetic built-in on fixed-width integers (`Builtin::arith`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
}

/// A pure built-in's type signature (`Spec::sig`), over one type variable `T`: what the checker,
/// surface inference and native lowering each type its operands and result by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sig {
    /// Its operands; the `Bool` ones come first.
    pub params: &'static [SigTy],
    pub ret: SigTy,
    /// What `T` ranges over: the first `T` operand's type, which the later ones take.
    pub t: TyClass,
    /// Whether `T` may also be a vector of the class's lane type, the built-in lane by lane.
    pub lanes: bool,
}

/// A type in a `Sig`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SigTy {
    T,
    /// `Bool`, or as a result on a vector `T`, the `Mask` of its lanes.
    Bool,
    /// `Option<T>`.
    OptionT,
    /// The bits of float `T`: the unsigned integer of its width.
    Bits,
    /// A shift amount applied to every lane: `T`'s lane type (`lane_ty`), `T` itself on a
    /// scalar `T`.
    Lane,
    /// A shift amount: a `Lane` one, or on a vector `T` also `T` itself, one amount per lane.
    Amount,
}

/// The type a `SigTy::Lane` operand takes beside `T` = `ty`: a vector's lane type, else `ty`.
pub fn lane_ty(ty: &Ty) -> Ty {
    match ty {
        Ty::Simd(_, lane) => lane.ty(),
        t => t.clone(),
    }
}

impl SigTy {
    /// Whether it is a shift amount, typed by `lane_ty` of `T`.
    pub fn amount(self) -> bool {
        matches!(self, SigTy::Lane | SigTy::Amount)
    }
}

/// What a `Sig`'s `T` ranges over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TyClass {
    Fixed,
    /// An unsigned fixed-width integer.
    Unsigned,
    /// `Int` or a fixed-width integer.
    Integer,
    Float,
    /// `Int`, a fixed-width integer, a float, `Bool` or `char`.
    Scalar,
}

impl Sig {
    const fn of(params: &'static [SigTy], ret: SigTy, t: TyClass) -> Sig {
        Sig {
            params,
            ret,
            t,
            lanes: false,
        }
    }

    const fn lanes(self) -> Sig {
        Sig {
            lanes: true,
            ..self
        }
    }

    /// Whether `ty` may be its `T`.
    pub fn admits(self, ty: &Ty) -> bool {
        use TyClass::{Fixed, Float, Integer, Scalar, Unsigned};
        match (ty, self.t) {
            (Ty::Int, Integer | Scalar)
            | (Ty::Fixed(_), Fixed | Integer | Scalar)
            | (Ty::Float(_), Float | Scalar)
            | (Ty::Bool | Ty::Char, Scalar) => true,
            (Ty::Fixed(it), Unsigned) => !it.signed(),
            (Ty::Simd(_, Lane::Int(it)), Unsigned) => self.lanes && !it.signed(),
            (Ty::Simd(_, Lane::Int(_)), Fixed | Integer) | (Ty::Simd(_, Lane::Float(_)), Float) => {
                self.lanes
            }
            _ => false,
        }
    }

    /// How a diagnostic names what `T` may be.
    pub fn wants(self) -> &'static str {
        match self.t {
            TyClass::Fixed => "a fixed-width integer type",
            TyClass::Unsigned => "an unsigned fixed-width integer type",
            TyClass::Integer => "`Int` or a fixed-width integer type",
            TyClass::Float => "a float type",
            TyClass::Scalar => "`Int`, a fixed-width integer, a float, `Bool` or `char`",
        }
    }
}

impl fmt::Display for Builtin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// `Builtin::name`, `from_name` and `all` from one table: each variant without a family with
/// its name, then each family variant with its `named_enum!`, which names its ops.
macro_rules! builtin_names {
    ($($v:ident $(($($a:tt)+))? => $name:literal,)* ; $($f:ident($t:ident),)*) => {
        impl Builtin {
            pub const fn name(self) -> &'static str {
                match self {
                    $(Builtin::$v $(($($a)+))? => $name,)*
                    $(Builtin::$f(op) => op.name(),)*
                }
            }

            /// The built-in called `name`: one string match per family, each compiled to a
            /// switch on the length and the bytes.
            pub fn from_name(name: &str) -> Option<Builtin> {
                match name {
                    $($name => Some(Builtin::$v $(($($a)+))?),)*
                    _ => None $(.or_else(|| $t::from_name(name).map(Builtin::$f)))*,
                }
            }

            /// Every built-in.
            pub fn all() -> impl Iterator<Item = Builtin> {
                [$(Builtin::$v $(($($a)+))?,)*].into_iter()
                    $(.chain($t::ALL.iter().map(|&op| Builtin::$f(op))))*
            }
        }
    };
}

builtin_names! {
    Arena => "arena",
    TrackedArena => "tracked_arena",
    Pool => "pool",
    Rc(Count::Plain) => "rc",
    RcClone(Count::Plain) => "rc_clone",
    Rc(Count::Atomic) => "arc",
    RcClone(Count::Atomic) => "arc_clone",
    Queue => "queue",
    Push => "push",
    Pop => "pop",
    DropEmpty => "drop_empty",
    AllocRef => "alloc_ref",
    LeakRef => "leak_ref",
    Replace => "replace",
    Swap => "swap",
    Unbox => "unbox",
    Migrate => "migrate",
    Coin => "coin",
    Choice => "choice",
    DiskUnsynced => "disk_unsynced",
    DiskSettle => "disk_settle",
    DiskLose => "disk_lose",
    Slots => "slots",
    SlotSubmit => "slot_submit",
    SysRun => "sys_run",
    SysTry => "sys_try",
    SysRunIn => "sys_run_in",
    Task => "task",
    TaskIn => "task_in",
    Fence => "fence",
    CompilerFence => "compiler_fence",
    Mutex => "mutex",
    Add => "add",
    Sub => "sub",
    Mul => "mul",
    Div => "div",
    Rem => "rem",
    Shl => "shl",
    Shr => "shr",
    BitAnd => "bit_and",
    BitOr => "bit_or",
    BitXor => "bit_xor",
    BitNot => "bit_not",
    Unwrap => "unwrap",
    Expect => "expect",
    PanicBounds => "panic_bounds",
    PanicDetail => "panic_detail",
    CheckedAdd => "checked_add",
    CheckedSub => "checked_sub",
    CheckedMul => "checked_mul",
    CheckedDiv => "checked_div",
    CheckedRem => "checked_rem",
    SaturatingAdd => "saturating_add",
    SaturatingSub => "saturating_sub",
    SaturatingMul => "saturating_mul",
    SpinLoop => "spin_loop",
    Prefetch => "prefetch",
    PrefetchWrite => "prefetch_write",
    SelectUnpredictable => "select_unpredictable",
    ;
    Gen(GenOp),
    Slot(SlotOp),
    Device(DeviceOp),
    Atomic(AtomicOp),
    Proved(ProvedOp),
    Raw(RawOp),
    Bits(BitsOp),
    Convert(ConvertOp),
    Float(FloatOp),
    Simd(SimdOp),
    Bytes(BytesOp),
    Array(ArrayOp),
    Word(WordOp),
}

/// A built-in's attributes (`Builtin::spec`), one row per built-in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spec {
    /// The number of value arguments.
    pub arity: usize,
    /// How many more trailing ones a call may pass (`alloc_raw`'s, `resize_raw`'s and
    /// `realloc_raw`'s alignment, W-Align clause 5).
    pub optional: usize,
    /// How many type arguments it takes.
    pub targs: TypeArity,
    /// The capabilities written in `[…]`.
    pub caps: CapArity,
    /// The first and last operands it reads itself rather than as values evaluated before it
    /// runs: a place (a queue, a `Slots` table), an owner it names, a device op.
    pub lead: usize,
    pub trail: usize,
    /// Whether it runs no code but its own and writes no struct field, so every field term
    /// survives it (`check::facts`). A panic site's panic ends or unwinds the path: the path
    /// that continues ran none.
    pub quiet: bool,
    /// Its type signature, when it is pure and its types follow one.
    pub sig: Option<Sig>,
}

impl Spec {
    const fn new(arity: usize, caps: CapArity) -> Spec {
        Spec {
            arity,
            optional: 0,
            targs: TypeArity::Exact(0),
            caps,
            lead: 0,
            trail: 0,
            quiet: true,
            sig: None,
        }
    }

    const fn typed(sig: Sig, caps: CapArity) -> Spec {
        Spec {
            sig: Some(sig),
            ..Spec::new(sig.params.len(), caps)
        }
    }

    const fn targs(self, targs: TypeArity) -> Spec {
        Spec { targs, ..self }
    }

    const fn optional(self, optional: usize) -> Spec {
        Spec { optional, ..self }
    }

    /// Whether a call may pass `n` value arguments.
    pub fn admits(&self, n: usize) -> bool {
        n >= self.arity && n - self.arity <= self.optional
    }

    /// The arguments it takes, as a diagnostic says it: `2` or `2 or 3`.
    pub fn arity_text(&self) -> String {
        match self.optional {
            0 => self.arity.to_string(),
            k => format!("{} or {}", self.arity, self.arity + k),
        }
    }

    const fn lead(self, lead: usize) -> Spec {
        Spec { lead, ..self }
    }

    const fn loud(self) -> Spec {
        Spec {
            quiet: false,
            ..self
        }
    }
}

impl Builtin {
    /// The arithmetic a panicking (`add`) or checked (`checked_add`) built-in computes.
    pub fn arith(self) -> Option<ArithOp> {
        Some(match self {
            Builtin::Add | Builtin::CheckedAdd => ArithOp::Add,
            Builtin::Proved(op) => op.arith(),
            Builtin::Sub | Builtin::CheckedSub => ArithOp::Sub,
            Builtin::Mul | Builtin::CheckedMul => ArithOp::Mul,
            Builtin::Div | Builtin::CheckedDiv => ArithOp::Div,
            Builtin::Rem | Builtin::CheckedRem => ArithOp::Rem,
            Builtin::Shl => ArithOp::Shl,
            Builtin::Shr => ArithOp::Shr,
            _ => return None,
        })
    }

    /// Whether a call of it can be a value of the fact fragment (R-OverflowFact clause 2): a
    /// length (`bytes_len`, `str_len`), or a sum or difference that cannot wrap (`add[p]`,
    /// `sub[p]`, `add_proved`, `sub_proved`), when its operands are. The checker's
    /// `affine_of` reads these calls and no other.
    pub fn fact_value(self) -> bool {
        matches!(
            self,
            Builtin::Bytes(BytesOp::Len | BytesOp::StrLen)
                | Builtin::Add
                | Builtin::Sub
                | Builtin::Proved(ProvedOp::Add | ProvedOp::Sub)
        )
    }

    /// Whether the first argument names a region owner (`alloc_ref(a, v)`, `gen_free(p, g)`):
    /// the call reads the owner by name and does not consume it.
    pub fn names_owner(self) -> bool {
        matches!(
            self,
            Builtin::AllocRef
                | Builtin::LeakRef
                | Builtin::Gen(GenOp::New | GenOp::Live | GenOp::Free)
        )
    }

    /// Its attributes.
    pub fn spec(self) -> Spec {
        use CapArity as C;
        use TypeArity::{AtMostOne, Exact};
        use {SigTy as P, TyClass as Class};
        const T1: &[P] = &[P::T];
        const T2: &[P] = &[P::T, P::T];
        let (s, typed) = (Spec::new, Spec::typed);
        match self {
            Builtin::Arena | Builtin::TrackedArena | Builtin::Pool => s(0, C::Alloc),
            Builtin::Slots => s(0, C::Alloc).loud(),
            Builtin::Rc(_) => s(1, C::Alloc).loud(),
            Builtin::Queue | Builtin::Coin | Builtin::SpinLoop => s(0, C::None),
            Builtin::Prefetch | Builtin::PrefetchWrite => s(1, C::None),
            Builtin::Choice => s(1, C::None),
            Builtin::DiskUnsynced => s(1, C::Loopback).loud(),
            Builtin::DiskSettle => s(2, C::Loopback).loud(),
            Builtin::DiskLose => s(2, C::Loopback).loud(),
            Builtin::Migrate => s(0, C::None).loud(),
            Builtin::Push | Builtin::AllocRef | Builtin::LeakRef => s(2, C::None).lead(1).loud(),
            Builtin::Pop | Builtin::DropEmpty => s(1, C::None).lead(1).loud(),
            Builtin::RcClone(_) | Builtin::Task => s(1, C::None).loud(),
            Builtin::TaskIn => s(2, C::None).loud(),
            Builtin::Replace => s(2, C::None).loud(),
            Builtin::Swap => s(2, C::None).loud(),
            Builtin::Unbox => s(1, C::Any).loud(),
            Builtin::Gen(op) => match op {
                GenOp::New => s(2, C::None).lead(1).loud(),
                GenOp::Live => s(2, C::None).lead(1),
                GenOp::Free => s(2, C::Panic).lead(1).loud(),
                GenOp::Get => s(1, C::Panic).loud(),
                GenOp::Set => s(2, C::Panic).loud(),
            },
            Builtin::Slot(op) => {
                let arity = match op {
                    SlotOp::New
                    | SlotOp::Next
                    | SlotOp::Take
                    | SlotOp::Done
                    | SlotOp::Parked
                    | SlotOp::TakeParked
                    | SlotOp::Drop
                    | SlotOp::Reap
                    | SlotOp::CancelAll
                    | SlotOp::Inflight
                    | SlotOp::Enabled
                    | SlotOp::Timed
                    | SlotOp::Killed
                    | SlotOp::Group
                    | SlotOp::GroupCancelled
                    | SlotOp::JoinedParked
                    | SlotOp::TakeJoinedParked => 1,
                    SlotOp::Wake
                    | SlotOp::PushReady
                    | SlotOp::Cancel
                    | SlotOp::ReapAt
                    | SlotOp::BytesAt
                    | SlotOp::UntilAt
                    | SlotOp::Label
                    | SlotOp::Kill
                    | SlotOp::GroupClose
                    | SlotOp::GroupCancel => 2,
                    SlotOp::Park
                    | SlotOp::FailAt
                    | SlotOp::ShortAt
                    | SlotOp::LabelAt
                    | SlotOp::EndAt
                    | SlotOp::GroupJoin => 3,
                };
                let caps = match op {
                    SlotOp::Reap | SlotOp::Cancel | SlotOp::CancelAll | SlotOp::Kill => C::Device,
                    SlotOp::Enabled
                    | SlotOp::ReapAt
                    | SlotOp::FailAt
                    | SlotOp::ShortAt
                    | SlotOp::BytesAt
                    | SlotOp::LabelAt
                    | SlotOp::Timed
                    | SlotOp::UntilAt
                    | SlotOp::EndAt => C::Loopback,
                    SlotOp::New
                    | SlotOp::Park
                    | SlotOp::Wake
                    | SlotOp::PushReady
                    | SlotOp::Next
                    | SlotOp::Take
                    | SlotOp::Done
                    | SlotOp::Parked
                    | SlotOp::TakeParked
                    | SlotOp::Drop
                    | SlotOp::Inflight
                    | SlotOp::Label
                    | SlotOp::Killed
                    | SlotOp::Group
                    | SlotOp::GroupJoin
                    | SlotOp::GroupClose
                    | SlotOp::GroupCancel
                    | SlotOp::GroupCancelled
                    | SlotOp::JoinedParked
                    | SlotOp::TakeJoinedParked => C::None,
                };
                s(arity, caps).lead(1).loud()
            }
            // The table, the key's continuation and value, and the device op `sys_run` would run.
            Builtin::SlotSubmit => Spec {
                trail: 1,
                ..s(4, C::Device).lead(1).loud()
            },
            Builtin::SysRun | Builtin::SysTry => s(1, C::Sys).lead(1).loud(),
            Builtin::SysRunIn => s(2, C::Sys).lead(2).loud(),
            // Its operands are its `sys_run`'s or `slot_submit`'s to evaluate.
            Builtin::Device(op) => s(op.params().len(), C::None).lead(op.params().len()).loud(),
            Builtin::Atomic(op) => {
                let arity = match op {
                    AtomicOp::New | AtomicOp::IntoInner => 1,
                    AtomicOp::Load => 2,
                    AtomicOp::Store
                    | AtomicOp::Swap
                    | AtomicOp::FetchAdd
                    | AtomicOp::FetchSub
                    | AtomicOp::FetchAnd
                    | AtomicOp::FetchOr
                    | AtomicOp::FetchXor
                    | AtomicOp::FetchMax
                    | AtomicOp::FetchMin => 3,
                    AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak => 5,
                };
                let spec = s(arity, C::None).targs(AtMostOne);
                match op {
                    AtomicOp::Load | AtomicOp::IntoInner => spec,
                    _ => spec.loud(),
                }
            }
            Builtin::Fence | Builtin::CompilerFence => s(1, C::None),
            Builtin::Mutex => s(1, C::None).targs(AtMostOne).loud(),
            Builtin::Add | Builtin::Sub | Builtin::Mul => {
                typed(Sig::of(T2, P::T, Class::Integer).lanes(), C::Panic)
            }
            Builtin::Shl | Builtin::Shr => typed(
                Sig::of(&[P::T, P::Amount], P::T, Class::Integer).lanes(),
                C::Panic,
            ),
            Builtin::Div | Builtin::Rem => typed(Sig::of(T2, P::T, Class::Integer), C::Panic),
            Builtin::BitAnd | Builtin::BitOr | Builtin::BitXor => {
                typed(Sig::of(T2, P::T, Class::Integer).lanes(), C::None)
            }
            Builtin::BitNot => typed(Sig::of(T1, P::T, Class::Integer).lanes(), C::None),
            // A vector shifted by one amount needs only the amount's facts (R-OverflowFact).
            Builtin::Proved(ProvedOp::Shl | ProvedOp::Shr) => typed(
                Sig::of(&[P::T, P::Lane], P::T, Class::Integer).lanes(),
                C::None,
            ),
            Builtin::Proved(_) => typed(Sig::of(T2, P::T, Class::Integer), C::None),
            Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem => typed(Sig::of(T2, P::OptionT, Class::Integer), C::None),
            Builtin::SaturatingAdd | Builtin::SaturatingSub | Builtin::SaturatingMul => {
                typed(Sig::of(T2, P::T, Class::Integer).lanes(), C::None)
            }
            Builtin::Unwrap => s(1, C::Panic).targs(Exact(1)),
            Builtin::Expect => s(2, C::Panic).targs(Exact(1)),
            Builtin::PanicBounds => s(2, C::Panic),
            Builtin::PanicDetail => s(2, C::Panic),
            Builtin::Bits(op) => {
                let (params, class) = match op {
                    BitsOp::CountOnes
                    | BitsOp::LeadingZeros
                    | BitsOp::TrailingZeros
                    | BitsOp::SwapBytes => (T1, Class::Fixed),
                    BitsOp::RotateLeft | BitsOp::RotateRight | BitsOp::MulHigh => {
                        (T2, Class::Fixed)
                    }
                    BitsOp::CarrylessMul => (T2, Class::Unsigned),
                };
                typed(Sig::of(params, P::T, class).lanes(), C::None)
            }
            Builtin::SelectUnpredictable => typed(
                Sig::of(&[P::Bool, P::T, P::T], P::T, Class::Scalar),
                C::None,
            ),
            Builtin::Convert(_) => s(1, C::None).targs(Exact(2)),
            Builtin::Float(op) => {
                let sig = match op {
                    FloatOp::Neg
                    | FloatOp::Abs
                    | FloatOp::Sqrt
                    | FloatOp::Floor
                    | FloatOp::Ceil
                    | FloatOp::Trunc
                    | FloatOp::Round => Sig::of(T1, P::T, Class::Float).lanes(),
                    FloatOp::Add
                    | FloatOp::Sub
                    | FloatOp::Mul
                    | FloatOp::Div
                    | FloatOp::Rem
                    | FloatOp::Min
                    | FloatOp::Max => Sig::of(T2, P::T, Class::Float).lanes(),
                    FloatOp::MulAdd => Sig::of(&[P::T; 3], P::T, Class::Float).lanes(),
                    FloatOp::IsNan => Sig::of(T1, P::Bool, Class::Float).lanes(),
                    // The bits of a vector are not a scalar's.
                    FloatOp::ToBits => Sig::of(T1, P::Bits, Class::Float),
                    // Its type argument names its float type.
                    FloatOp::FromBits => return s(1, C::None).targs(Exact(1)),
                };
                typed(sig, C::None)
            }
            Builtin::Simd(op) => {
                let arity = match op {
                    SimdOp::Splat
                    | SimdOp::Any
                    | SimdOp::All
                    | SimdOp::Bits
                    | SimdOp::First
                    | SimdOp::Count
                    | SimdOp::ReduceAdd
                    | SimdOp::ReduceMin
                    | SimdOp::ReduceMax
                    | SimdOp::ReduceAnd
                    | SimdOp::ReduceOr
                    | SimdOp::ReduceXor
                    | SimdOp::Reverse
                    | SimdOp::FromArray
                    | SimdOp::ToArray
                    | SimdOp::Bitcast => 1,
                    SimdOp::Lane
                    | SimdOp::Eq
                    | SimdOp::Lt
                    | SimdOp::Le
                    | SimdOp::Gt
                    | SimdOp::Ge
                    | SimdOp::Load
                    | SimdOp::Lookup16
                    | SimdOp::Madd
                    | SimdOp::SaturatingMadd => 2,
                    SimdOp::WithLane | SimdOp::Select | SimdOp::Store => 3,
                };
                let (caps, targs) = match op {
                    SimdOp::Load => (C::Panic, 1),
                    SimdOp::Store => (C::Panic, 0),
                    SimdOp::Splat | SimdOp::Bitcast => (C::None, 1),
                    _ => (C::None, 0),
                };
                s(arity, caps).targs(Exact(targs))
            }
            Builtin::Bytes(op) => {
                let arity = match op {
                    BytesOp::Len | BytesOp::StrLen | BytesOp::StrBytes | BytesOp::MapBytes => 1,
                    BytesOp::At
                    | BytesOp::Get
                    | BytesOp::StrByte
                    | BytesOp::Copy
                    | BytesOp::AlignOffset => 2,
                    BytesOp::Set
                    | BytesOp::Put
                    | BytesOp::Slice
                    | BytesOp::SliceMut
                    | BytesOp::PutStr
                    | BytesOp::PutBytes => 3,
                };
                let spec = s(arity, if op.panics() { C::Panic } else { C::None });
                match op {
                    BytesOp::PutStr | BytesOp::PutBytes | BytesOp::Copy => spec.loud(),
                    _ => spec,
                }
            }
            Builtin::Array(op) => match op {
                ArrayOp::Empty => s(0, C::None).targs(Exact(1)),
                ArrayOp::Repeat => s(2, C::None),
                ArrayOp::Get | ArrayOp::Ref | ArrayOp::Mut => s(2, C::Panic),
                ArrayOp::Replace => s(3, C::Panic).loud(),
                ArrayOp::View | ArrayOp::ViewMut => s(1, C::None),
            },
            // A load names the type it reads; a store's is its operand's.
            Builtin::Word(op) if op.stores() => s(3, C::Panic).targs(AtMostOne),
            Builtin::Word(_) => s(2, C::Panic).targs(Exact(1)),
            Builtin::Raw(op) => match op {
                RawOp::AllocRaw => s(1, C::Alloc).targs(Exact(1)).optional(1),
                RawOp::ResizeRaw | RawOp::ReallocRaw => s(3, C::Alloc).optional(1),
                RawOp::FreeRaw => s(2, C::Any),
                RawOp::DestroyRaw => s(1, C::Any).loud(),
                RawOp::LayoutOf | RawOp::PtrNull | RawOp::SizeOf | RawOp::AlignOf => {
                    s(0, C::None).targs(Exact(1))
                }
                RawOp::LayoutArray | RawOp::PtrFromAddr | RawOp::PtrCast => {
                    s(1, C::None).targs(Exact(1))
                }
                RawOp::PtrRead
                | RawOp::PtrRef
                | RawOp::PtrMut
                | RawOp::SlicePtr
                | RawOp::BytesStorage
                | RawOp::PtrTagOf
                | RawOp::PtrIsNull
                | RawOp::PtrAddr
                | RawOp::FnAddr
                | RawOp::MemPtr
                | RawOp::MemIntoPtr
                | RawOp::CharFromU32Unchecked => s(1, C::None),
                RawOp::PtrOffset
                | RawOp::PtrWrite
                | RawOp::PtrSlice
                | RawOp::PtrSliceMut
                | RawOp::PtrAlignOffset
                | RawOp::PtrTag
                | RawOp::MemFromPtr
                | RawOp::LayoutNew => s(2, C::None),
                RawOp::PtrCopy | RawOp::PtrMove => s(3, C::None),
            },
        }
    }
}

/// Upper bound on the number of elements of an inline array (R-Array).
pub const BYTES_MAX: i128 = 1 << 20;

/// The most bytes of a `panic_detail` the root's halt copies: a bound on the halt's text, which
/// ends in `…` when the detail is longer (`PANIC_DETAIL_MAX` in rt.c).
pub const PANIC_DETAIL_MAX: usize = 4096;

/// An effect the root Δ supplies to `main` (`prelude::ROOT` holds its handlers).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RootEffect {
    Panic,
    Fatal,
    Process,
    Throw,
    Signal,
    Stderr,
    Stdout,
    Stdin,
    Terminal,
    Alloc,
    Free,
    Reactor,
    Sys,
    Loopback,
    Threads,
    Lock,
    Env,
    Exit,
    Cpu,
}

impl RootEffect {
    /// Every root effect, in the order of `prelude::ROOT`'s handlers.
    pub const ALL: [RootEffect; 19] = [
        RootEffect::Panic,
        RootEffect::Fatal,
        RootEffect::Process,
        RootEffect::Throw,
        RootEffect::Signal,
        RootEffect::Stderr,
        RootEffect::Stdout,
        RootEffect::Stdin,
        RootEffect::Terminal,
        RootEffect::Alloc,
        RootEffect::Free,
        RootEffect::Reactor,
        RootEffect::Sys,
        RootEffect::Loopback,
        RootEffect::Threads,
        RootEffect::Lock,
        RootEffect::Env,
        RootEffect::Exit,
        RootEffect::Cpu,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            RootEffect::Panic => "Panic",
            RootEffect::Fatal => "Fatal",
            RootEffect::Process => "Process",
            RootEffect::Throw => "Throw",
            RootEffect::Signal => "Signal",
            RootEffect::Stderr => "Stderr",
            RootEffect::Stdout => "Stdout",
            RootEffect::Stdin => "Stdin",
            RootEffect::Terminal => "Terminal",
            RootEffect::Alloc => "Alloc",
            RootEffect::Free => "Free",
            RootEffect::Reactor => "Reactor",
            RootEffect::Sys => "Sys",
            RootEffect::Loopback => "Loopback",
            RootEffect::Threads => "Threads",
            RootEffect::Lock => "Lock",
            RootEffect::Env => "Env",
            RootEffect::Exit => "Exit",
            RootEffect::Cpu => "Cpu",
        }
    }
    /// The root effect declared as `name`.
    pub fn from_name(name: &str) -> Option<RootEffect> {
        RootEffect::ALL.into_iter().find(|e| e.name() == name)
    }
    /// Only the root implements it: thread creation, the reactor, raw device access (`Sys`), the
    /// simulated network (`Loopback`), blocking locks (R-NoAmbient) and the CPU's features, whose
    /// answer a feature handler's installation trusts (systems.md §18.4).
    pub const fn root_only(self) -> bool {
        matches!(
            self,
            RootEffect::Reactor
                | RootEffect::Sys
                | RootEffect::Loopback
                | RootEffect::Threads
                | RootEffect::Lock
                | RootEffect::Cpu
        )
    }
    /// What a root-only effect's capability is the authority for, which no handler could be.
    pub const fn authority(self) -> &'static str {
        match self {
            RootEffect::Cpu => {
                "it answers what the CPU running the program has, which a feature handler's installation trusts"
            }
            _ => "it is the authority to start threads, to wait for I/O and to block on a lock",
        }
    }
    /// Its capabilities serve a region (`Alloc`, `Free`).
    pub const fn serves_region(self) -> bool {
        matches!(self, RootEffect::Alloc | RootEffect::Free)
    }
}

impl fmt::Display for RootEffect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}
