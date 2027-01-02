//! Mid-level IR for the native slice: typed locals, basic blocks and explicit terminators.
//!
//! Control flow is represented as basic blocks with `Goto`, `Branch`, `Switch` and `Return`
//! terminators so structured exits (WP3) and `match` on tagged unions (WP2) lower to jumps and
//! `Switch` without reshaping the IR.

use std::collections::HashMap;
use std::fmt;

use crate::check::Alias;
use crate::layout::{self, StoredTag, Tag, TagInt, field_index};
use crate::syntax::{AtomicOrd, BinOp, BitsOp, FloatOp, FloatTy, IntTy, Lane, SimdOp, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub u32);

impl fmt::Display for LocalId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "_{}", self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId(pub u32);

impl fmt::Display for BlockId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}", self.0)
    }
}

/// MIR value types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MirTy {
    Unit,
    Int,
    Fixed(IntTy),
    Float(FloatTy),
    /// `Simd[n] T`: `<n x T>`, aligned to its size.
    Simd(u32, Lane),
    /// `Mask[n] T`: `<n x i1>` in registers; in memory, as the interpreter's storage lays it
    /// out (`n` lanes of `T`'s width), `<n x iW>` with each lane sign-extended (all ones or 0).
    Mask(u32, Lane),
    Bool,
    Str,
    /// Raw or typed pointer (capabilities, borrows, boxes, `Ref[r]`, closure envs, frames).
    Ptr,
    /// Arena owner state, rt.c's `WeirArena` (`{ ptr cur, ptr end, ptr chunks, ptr drops, ptr
    /// backing, ptr env }`, `layout::ARENA`).
    Arena,
    /// Pool owner state, rt.c's `WeirPool` (`{ ptr slots, i32 len, i32 cap, i32 free_head, i32
    /// newest, ptr backing, ptr env }`, `layout::POOL`).
    Pool,
    /// Inline byte array `Array[n] u8` (`[n x i8]`), `n` bytes, align 1 as a value; its local
    /// is aligned to `BYTES_ALIGN`.
    Bytes(u64),
    /// A struct, enum, frame or inline-array layout (`Layouts`).
    Struct(LayoutId),
}

impl From<layout::Word> for MirTy {
    fn from(w: layout::Word) -> MirTy {
        match w {
            layout::Word::Ptr => MirTy::Ptr,
            layout::Word::Int => MirTy::Int,
            layout::Word::Usize => MirTy::Fixed(IntTy::Usize),
        }
    }
}

impl From<TagInt> for MirTy {
    fn from(t: TagInt) -> MirTy {
        MirTy::Fixed(t.int_ty())
    }
}

/// A row of `Layouts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LayoutId(u32);

impl LayoutId {
    /// A view, a `&Slice T` or `&mut Slice T` of any element type (`layout::VIEW`): it crosses a
    /// call as its two words.
    pub const VIEW: LayoutId = LayoutId(0);
    /// A storage block `Mem[r]` (`layout::MEM`).
    pub const MEM: LayoutId = LayoutId(1);
    /// A closure value: its function and its environment (`layout::CLOSURE`).
    pub const CLOSURE: LayoutId = LayoutId(2);
    pub const QUEUE: LayoutId = LayoutId(3);
    pub const SLOTS: LayoutId = LayoutId(4);
    pub const WAKER: LayoutId = LayoutId(5);
    /// Every step frame's header (`HEADER`).
    pub const FRAME_HEADER: LayoutId = LayoutId(6);
    /// A task frame's header (`header_fields`).
    pub const TASK_HEADER: LayoutId = LayoutId(7);
}

/// Every step frame's header, `WeirFrame` in rt.c: its resume state, the completion slot of a
/// ready continuation (negative: the completion it holds, rt.c `held_put`), and the link of the
/// queue it is on. A frame's start zeroes the first two together, but a linked one's
/// (`Stmt::StepStart`).
pub const HEADER: [(&str, MirTy); 3] = [
    ("state", MirTy::Fixed(IntTy::I32)),
    ("slot", MirTy::Fixed(IntTy::I32)),
    ("link", MirTy::Ptr),
];
pub const HDR_SLOT: usize = field_index(&HEADER, "slot");
pub const HDR_LINK: usize = field_index(&HEADER, "link");
/// A step's `cancel` argument at a linked start (`Stmt::StepStart`): the step begins at `bb0`
/// without reading the state, which the start did not store; a step function's own cancel flag
/// is the argument's low bit.
pub const STEP_START: i128 = 2;
/// A task frame's fields after `HEADER`: its step function, the backing pair `(backing, env)`
/// its frame chunk came from and goes back to (a null `backing`: the root heap, R-FrameAlloc),
/// and its byte size, which a free of a root-heap task frame names for its class (rt.c
/// `weir_rt_frame_free`, decision 1742).
pub const TASK_EXTRA: [(&str, MirTy); 4] = [
    ("step", MirTy::Ptr),
    ("backing", MirTy::Ptr),
    ("env", MirTy::Ptr),
    ("size", MirTy::Int),
];
pub const TASK_STEP: usize = HEADER.len() + field_index(&TASK_EXTRA, "step");
pub const TASK_BACKING: usize = HEADER.len() + field_index(&TASK_EXTRA, "backing");
pub const TASK_ENV: usize = HEADER.len() + field_index(&TASK_EXTRA, "env");
pub const TASK_SIZE: usize = HEADER.len() + field_index(&TASK_EXTRA, "size");

/// The field of a task frame's header, last in it, that holds its group's word in a program with
/// groups (R-Device clause 15; lower/tasks.rs `Groups`): the group's slot index + 1, 0 for a task
/// of no group (rt.c `group_word`). Other programs' task headers have no such field.
pub const TASK_GROUP: usize = HEADER.len() + TASK_EXTRA.len();

/// The header fields of a frame, a task's when `task`, then the group word when `group` (the
/// program has groups, `TASK_GROUP`).
pub fn header_fields(task: bool, group: bool) -> Vec<MirTy> {
    let extra: &[(&str, MirTy)] = if task { &TASK_EXTRA } else { &[] };
    let group_word: &[(&str, MirTy)] = if task && group {
        &[("group", MirTy::Int)]
    } else {
        &[]
    };
    (HEADER.iter().chain(extra).chain(group_word))
        .map(|&(_, t)| t)
        .collect()
}

/// A `Bytes` local's alignment, its `alloca`'s (`llvm.rs` `local_align`), in a frame too.
pub const BYTES_ALIGN: usize = 16;

/// From this alignment, a stack page's, no stack storage states its own: an `alloca` is rounded
/// up by hand (`llvm.rs` `emit_alloca`), an argument is copied by its callee into one, and a
/// result is written through `%out`, where LLVM would make aligned slots of its own. LLVM
/// (clang 23.1.7, x86-64) miscompiles a frame it realigns to a page under
/// `"probe-stack"="inline-asm"`: where shrink-wrapping sinks the prologue into a case of a jump
/// table, the probe loop splits that block, and the table keeps the address of its last part, so
/// the case runs without its saved registers and realigned stack (`tests/native/page_match.w`, a
/// signal at `-O1` and `-O2`). This goes when the oldest clang `Clang::usable` takes compiles
/// that program with the alignment stated.
pub const PAGE_ALIGN: usize = 4096;

/// How a value moves: through registers or through memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    /// Loaded, stored and passed whole.
    Reg,
    /// A view: loaded and stored whole, passed and taken as its two words.
    Pair,
    /// Holds a `Bytes` or an array inline: block-moved, never loaded whole, passed `byval` and
    /// returned through the caller's `%out`.
    Mem,
}

#[derive(Clone, Debug)]
pub struct VariantLayout {
    pub name: String,
    /// Its position among its enum's variants; what a tag read gives for it is
    /// `LayoutRow::tag_case`'s.
    pub position: u32,
    /// `(byte_offset, field_ty)` within the enum's payload area.
    pub fields: Vec<(usize, MirTy)>,
}

#[derive(Clone, Debug)]
pub enum LayoutKind {
    /// Reserved, laid out later: a declaration whose fields reach itself, a step frame.
    Pending,
    Struct {
        fields: Vec<MirTy>,
        /// Each field's byte offset.
        offsets: Vec<usize>,
        /// A 16-aligned blob's `n` (`Layouts::bytes_blob`): its field reads as a `Bytes[n]`.
        blob: Option<u64>,
    },
    Enum {
        tag: Tag,
        /// The payload area's offset and alignment, `enum_layout`'s: an `align(N)` raises the
        /// enum as if it were wrapped, leaving the payload where it was (systems.md §19.1).
        payload_offset: usize,
        payload_align: usize,
        variants: Vec<VariantLayout>,
    },
    /// `Array[len] T` (R-Array): `len` elements of `elem` at its stride, `{ [len x T] }` in the
    /// IR, aligned as `elem`; always `Pass::Mem`, so no whole array is loaded or passed in
    /// registers whatever its length.
    Array { elem: MirTy, len: u64 },
}

#[derive(Clone, Debug)]
pub struct LayoutRow {
    /// The IR type name, unique per row.
    pub name: String,
    pub kind: LayoutKind,
    /// Size and alignment, any declared `align(N)` included (`layout::raise_align`).
    pub size: usize,
    pub align: usize,
    pub pass: Pass,
}

impl LayoutRow {
    pub fn fields(&self) -> &[MirTy] {
        match &self.kind {
            LayoutKind::Struct { fields, .. } => fields,
            _ => panic!("`{}` is not a laid-out struct", self.name),
        }
    }

    pub fn offsets(&self) -> &[usize] {
        match &self.kind {
            LayoutKind::Struct { offsets, .. } => offsets,
            _ => panic!("`{}` is not a laid-out struct", self.name),
        }
    }

    pub fn variants(&self) -> &[VariantLayout] {
        match &self.kind {
            LayoutKind::Enum { variants, .. } => variants,
            _ => panic!("`{}` is not a laid-out enum", self.name),
        }
    }

    /// The byte offset of an enum's payload area: its tag, padded to the payload's alignment.
    pub fn payload_offset(&self) -> usize {
        match self.kind {
            LayoutKind::Enum { payload_offset, .. } => payload_offset,
            _ => panic!("`{}` is not a laid-out enum", self.name),
        }
    }

    /// An enum's tag, the one place its type is decided.
    pub fn tag(&self) -> Tag {
        match self.kind {
            LayoutKind::Enum { tag, .. } => tag,
            _ => panic!("`{}` is not a laid-out enum", self.name),
        }
    }

    /// How to read the tag of this enum at `whole`.
    pub fn tag_read(&self, whole: Place) -> TagRead {
        match self.tag() {
            Tag::Implied => TagRead::Known(Operand::Fixed(IntTy::U8, 0)),
            Tag::Stored(s) => {
                let tag = Operand::Place(whole.project(PlaceElem::EnumTag(s)));
                TagRead::Computed(s.int.into(), Rvalue::Use(tag))
            }
            Tag::Null { .. } => {
                let ptr = Operand::Place(whole.project(PlaceElem::EnumPayload(0, MirTy::Ptr)));
                TagRead::Computed(
                    MirTy::Bool,
                    Rvalue::Binary(BinOp::Eq, ptr, Operand::NullPtr),
                )
            }
        }
    }

    /// Where and what writing variant `v` of this enum at `whole` stores as its tag, when it
    /// stores one.
    pub fn tag_write(&self, whole: Place, v: &VariantLayout) -> Option<(Place, Rvalue)> {
        let Tag::Stored(s) = self.tag() else {
            return None;
        };
        Some((
            whole.project(PlaceElem::EnumTag(s)),
            Rvalue::Use(self.tag_operand(v)),
        ))
    }

    /// Variant `v`'s tag as a constant of the type `tag_read` reads it at: a stored tag's
    /// integer, a `u8` when none is stored, and for a null niche whether the pointer is null.
    pub fn tag_operand(&self, v: &VariantLayout) -> Operand {
        let value = self.tag().value(v.position);
        match self.tag() {
            Tag::Implied => Operand::Fixed(IntTy::U8, i128::from(value)),
            Tag::Stored(s) => Operand::Fixed(s.int.int_ty(), i128::from(value)),
            Tag::Null { .. } => Operand::Bool(value == 1),
        }
    }

    /// The case matching variant `v` in a `switch` on what `tag_read` reads.
    pub fn tag_case(&self, v: &VariantLayout) -> i64 {
        i64::from(self.tag().value(v.position))
    }
}

/// How an enum's tag is read (`LayoutRow::tag_read`).
pub enum TagRead {
    /// No tag is stored: the one variant's, a constant.
    Known(Operand),
    /// Computed from the value, into a temporary of this type.
    Computed(MirTy, Rvalue),
}

/// What identifies a layout made on demand; records native code makes once each have none.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LayoutKey {
    /// A struct or enum declaration's instance, by its mangled name (`mangle_inst`).
    Decl(String),
    /// A handler instance's `with` frame: its mangled name and its answer.
    Handler(String, Option<MirTy>),
    /// A `with` frame with the field a structured exit out of its body uses.
    Exits(LayoutId),
    PoolCaps(usize),
    Mutex(MirTy),
    Blob(u64),
    /// `Array[len] T` of element type `.0`.
    Array(MirTy, u64),
    /// Step function `.0`'s frame.
    Frame(String),
}

/// What a row is made of, before it is laid out.
#[derive(Clone, Debug)]
pub enum Shape {
    Struct(Vec<MirTy>),
    /// Each variant's name and payload fields, tagged in order.
    Enum(Vec<(String, Vec<VariantField>)>),
    /// `len` elements of one type.
    Array(MirTy, u64),
}

/// A variant's field before it is laid out.
#[derive(Clone, Copy, Debug)]
pub enum VariantField {
    Value(MirTy),
    /// A pointer no value holds null (`check::never_null`), which an enum may take null of for
    /// a field-less variant (`layout::Field::NonNull`).
    NonNull,
}

impl VariantField {
    pub fn ty(self) -> MirTy {
        match self {
            VariantField::Value(t) => t,
            VariantField::NonNull => MirTy::Ptr,
        }
    }
}

/// The program's struct, enum and frame layouts, each laid out once (`crate::layout`).
#[derive(Clone, Debug)]
pub struct Layouts {
    rows: Vec<LayoutRow>,
    keys: HashMap<LayoutKey, LayoutId>,
    /// Rows defined while a type they hold by value is still being made, with their floor.
    waiting: Vec<(LayoutId, Shape, usize)>,
}

impl std::ops::Index<LayoutId> for Layouts {
    type Output = LayoutRow;
    fn index(&self, id: LayoutId) -> &LayoutRow {
        &self.rows[id.0 as usize]
    }
}

impl Layouts {
    /// The runtime-owned records (`crate::layout`) and the frame headers, at their `LayoutId`
    /// constants; a task header has a group word when `group`.
    pub fn new(group: bool) -> Self {
        let mut l = Layouts {
            rows: Vec::new(),
            keys: HashMap::new(),
            waiting: Vec::new(),
        };
        for (name, fields) in [
            ("bytes.view", &layout::VIEW[..]),
            ("mem.block", &layout::MEM[..]),
            ("weir.closure", &layout::CLOSURE[..]),
            ("weir.queue", &layout::QUEUE[..]),
            ("weir.slots", &layout::SLOTS[..]),
            ("weir.waker", &layout::WAKER[..]),
        ] {
            l.add_struct(name.into(), fields.iter().map(|&(_, w)| w.into()).collect());
        }
        l.add_struct("weir.fhdr".into(), header_fields(false, false));
        l.add_struct("weir.thdr".into(), header_fields(true, group));
        l.rows[LayoutId::VIEW.0 as usize].pass = Pass::Pair;
        l
    }

    pub fn ids(&self) -> impl ExactSizeIterator<Item = LayoutId> {
        (0..self.rows.len() as u32).map(LayoutId)
    }

    pub fn get(&self, key: &LayoutKey) -> Option<LayoutId> {
        self.keys.get(key).copied()
    }

    /// A row named `name` to be laid out later (`define`), keyed by `key`.
    pub fn reserve(&mut self, key: Option<LayoutKey>, name: String) -> LayoutId {
        let id = LayoutId(u32::try_from(self.rows.len()).expect("a layout count"));
        self.rows.push(LayoutRow {
            name,
            kind: LayoutKind::Pending,
            size: 0,
            align: 0,
            pass: Pass::Reg,
        });
        if let Some(key) = key {
            self.keys.insert(key, id);
        }
        id
    }

    /// A new struct of `fields`, aligned as its fields are.
    pub fn add_struct(&mut self, name: String, fields: Vec<MirTy>) -> LayoutId {
        let id = self.reserve(None, name);
        self.define(id, Shape::Struct(fields), 1);
        id
    }

    /// Key `key`'s struct, made of `make()`'s name and fields when it has none yet.
    pub fn keyed_struct(
        &mut self,
        key: LayoutKey,
        make: impl FnOnce() -> (String, Vec<MirTy>),
    ) -> LayoutId {
        if let Some(id) = self.get(&key) {
            return id;
        }
        let (name, fields) = make();
        let id = self.reserve(Some(key), name);
        self.define(id, Shape::Struct(fields), 1);
        id
    }

    /// Lays out `id` as `shape` with a declared least alignment `floor` once every type it
    /// holds by value is laid out: a declaration may reach a row still being made (`T`'s
    /// field `Option<Gen<T>>`, made from inside the `Option`).
    pub fn define(&mut self, id: LayoutId, shape: Shape, floor: usize) {
        self.waiting.push((id, shape, floor));
        while let Some(i) = (self.waiting.iter()).position(|(_, s, _)| self.laid_out(s)) {
            let (id, shape, floor) = self.waiting.swap_remove(i);
            self.lay_out(id, shape, floor);
        }
    }

    fn laid_out(&self, shape: &Shape) -> bool {
        let laid = |t: &MirTy| !matches!(*t, MirTy::Struct(r) if matches!(self[r].kind, LayoutKind::Pending));
        match shape {
            Shape::Struct(fields) => fields.iter().all(laid),
            Shape::Enum(variants) => {
                (variants.iter().flat_map(|(_, fs)| fs)).all(|f| laid(&f.ty()))
            }
            Shape::Array(elem, _) => laid(elem),
        }
    }

    /// A struct's fields at C's offsets; an enum's variants by `layout::enum_layout`, its natural
    /// `(size, payload_align)` raised to `floor` as if wrapped, the payload where it was.
    fn lay_out(&mut self, id: LayoutId, shape: Shape, floor: usize) {
        let pass = match &shape {
            Shape::Struct(fields) => self.pass_of(fields.iter().copied()),
            Shape::Enum(variants) => {
                self.pass_of(variants.iter().flat_map(|(_, fs)| fs).map(|f| f.ty()))
            }
            Shape::Array(..) => Pass::Mem,
        };
        let (natural, kind) = match shape {
            Shape::Struct(fields) => {
                let mut offsets = Vec::with_capacity(fields.len());
                let sizes = fields.iter().map(|&t| self.type_layout(t));
                let natural = layout::struct_layout(sizes, |o| offsets.push(o));
                let blob = None;
                (
                    natural,
                    LayoutKind::Struct {
                        fields,
                        offsets,
                        blob,
                    },
                )
            }
            Shape::Enum(variants) => {
                let mut offsets = vec![Vec::new(); variants.len()];
                let natural = layout::enum_layout(
                    (variants.iter()).map(|(_, fs)| fs.iter().map(|&f| self.field_layout(f))),
                    |v, off| offsets[v].push(off),
                );
                let variants = (variants.into_iter().zip(offsets).zip(0..))
                    .map(|(((name, fs), offs), v)| VariantLayout {
                        name,
                        position: v,
                        fields: offs
                            .into_iter()
                            .zip(fs.into_iter().map(VariantField::ty))
                            .collect(),
                    })
                    .collect();
                (
                    natural.size_align(),
                    LayoutKind::Enum {
                        tag: natural.tag,
                        payload_offset: natural.payload_offset,
                        payload_align: natural.payload_align,
                        variants,
                    },
                )
            }
            // The element's size is a multiple of its alignment, so it is the stride
            // (`Index::layout`).
            Shape::Array(elem, len) => {
                let (size, align) = self.type_layout(elem);
                let size = usize::try_from(len).ok().and_then(|n| size.checked_mul(n));
                let size = size.expect("an array's size fits a `usize`");
                ((size, align), LayoutKind::Array { elem, len })
            }
        };
        let row = &mut self.rows[id.0 as usize];
        (row.size, row.align) = layout::raise_align(natural, floor);
        row.pass = pass;
        row.kind = kind;
    }

    /// A `Bytes[n]` frame or state field: a 16-aligned vector, then its bytes past the first 16,
    /// so the field holds `Bytes` as the local does and starts where its `alloca` would be
    /// aligned (`BYTES_ALIGN`).
    pub fn bytes_blob(&mut self, n: u64) -> LayoutId {
        let lanes = u32::try_from(BYTES_ALIGN / 8).expect("a small alignment");
        let id = self.keyed_struct(LayoutKey::Blob(n), || {
            let rest = MirTy::Bytes(n.saturating_sub(BYTES_ALIGN as u64));
            let fields = vec![MirTy::Simd(lanes, Lane::Int(IntTy::U64)), rest];
            (format!("bytes.a16.{n}"), fields)
        });
        if let LayoutKind::Struct { blob, .. } = &mut self.rows[id.0 as usize].kind {
            *blob = Some(n);
        }
        id
    }

    /// `Array[len] T` of element type `elem`, one row per element type and length.
    pub fn array(&mut self, elem: MirTy, len: u64) -> LayoutId {
        let key = LayoutKey::Array(elem, len);
        if let Some(id) = self.get(&key) {
            return id;
        }
        let name = format!("array.{len}.{}", self.rows.len());
        let id = self.reserve(Some(key), name);
        self.define(id, Shape::Array(elem, len), 1);
        id
    }

    /// Step function `func`'s frame, laid out by `frame::lay_out_frames`.
    pub fn frame(&mut self, func: &str) -> LayoutId {
        let key = LayoutKey::Frame(func.to_string());
        match self.get(&key) {
            Some(id) => id,
            None => self.reserve(Some(key), format!("sframe.{func}")),
        }
    }

    /// Step function `func`'s frame, once `frame` has reserved it.
    pub fn frame_id(&self, func: &str) -> LayoutId {
        (self.get(&LayoutKey::Frame(func.to_string())))
            .unwrap_or_else(|| panic!("`{func}` has no frame"))
    }

    /// `ty`'s size and alignment in bytes as LLVM lays out `llvm.rs`'s type for it on a 64-bit
    /// target: one layout for allocations, frames and the IR.
    pub fn type_layout(&self, ty: MirTy) -> (usize, usize) {
        match ty {
            MirTy::Unit | MirTy::Bool => (1, 1),
            MirTy::Fixed(it) => {
                let n = (it.bits() / 8) as usize;
                (n, n)
            }
            MirTy::Float(ft) => {
                let n = (ft.bits() / 8) as usize;
                (n, n)
            }
            MirTy::Simd(n, lane) | MirTy::Mask(n, lane) => {
                let n = n as usize * lane.bytes() as usize;
                (n, n)
            }
            MirTy::Int | MirTy::Str | MirTy::Ptr => (8, 8),
            MirTy::Bytes(n) => (n as usize, 1),
            MirTy::Arena => layout::ARENA,
            MirTy::Pool => layout::POOL,
            MirTy::Struct(id) => {
                let row = &self[id];
                assert!(
                    !matches!(row.kind, LayoutKind::Pending),
                    "`{}` sized before it is laid out",
                    row.name
                );
                (row.size, row.align)
            }
        }
    }

    pub fn pass(&self, ty: MirTy) -> Pass {
        match ty {
            MirTy::Bytes(_) => Pass::Mem,
            MirTy::Struct(id) => self[id].pass,
            _ => Pass::Reg,
        }
    }

    /// Whether `ty` is aligned to a stack page or more (`PAGE_ALIGN`).
    pub fn page_aligned(&self, ty: MirTy) -> bool {
        self.type_layout(ty).1 >= PAGE_ALIGN
    }

    /// Whether a value of `ty` holds a vector in its IR type, which LLVM passes in registers
    /// chosen by the function's own CPU features (`llvm.rs` `abi_pass`): a `Simd`, a `Mask`, or
    /// a struct or enum holding one, or aligned past 8 (an enum's payload area and a raised
    /// alignment are vectors). An array is in memory already.
    pub fn holds_vector(&self, ty: MirTy) -> bool {
        match ty {
            MirTy::Simd(..) | MirTy::Mask(..) => true,
            MirTy::Struct(id) => {
                let row = &self[id];
                match &row.kind {
                    LayoutKind::Struct { fields, .. } => {
                        row.align > 8 || fields.iter().any(|&t| self.holds_vector(t))
                    }
                    LayoutKind::Enum { .. } => row.align > 8,
                    LayoutKind::Array { .. } | LayoutKind::Pending => false,
                }
            }
            _ => false,
        }
    }

    /// A layout holding `fields` by value is in memory if one of them is.
    fn pass_of(&self, fields: impl IntoIterator<Item = MirTy>) -> Pass {
        if fields.into_iter().any(|t| self.pass(t) == Pass::Mem) {
            Pass::Mem
        } else {
            Pass::Reg
        }
    }

    fn field_layout(&self, f: VariantField) -> layout::Field {
        match f {
            VariantField::Value(t) => {
                let (size, align) = self.type_layout(t);
                layout::Field::Plain(size, align)
            }
            VariantField::NonNull => layout::Field::NonNull,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PlaceElem {
    /// Dereference a pointer local/field to the pointee of the given type. Every pointer names
    /// storage aligned to its pointee's type, which its accesses claim (decision 3873).
    Deref(MirTy),
    /// Field `.0`, of type `.1`, of the struct the place has projected to.
    Field(usize, MirTy),
    /// The tag of the enum the place has projected to, at its offset 0 (`LayoutRow::tag`).
    EnumTag(StoredTag),
    /// Payload field at byte `.0` within the payload area (at `LayoutRow::payload_offset`) of
    /// the enum the place has projected to.
    EnumPayload(usize, MirTy),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub local: LocalId,
    pub proj: Vec<PlaceElem>,
    pub ty: MirTy,
}

impl Place {
    pub fn local(local: LocalId, ty: MirTy) -> Self {
        Place {
            local,
            proj: Vec::new(),
            ty,
        }
    }

    /// The pointee of type `ty` of pointer local `local`.
    pub fn deref(local: LocalId, ty: MirTy) -> Self {
        Place {
            local,
            proj: vec![PlaceElem::Deref(ty)],
            ty,
        }
    }

    /// Field `idx`, of type `ty`, of the struct `s` pointer local `ptr` points to.
    pub fn field_of_ptr(ptr: LocalId, s: LayoutId, idx: usize, ty: MirTy) -> Self {
        Place {
            local: ptr,
            proj: vec![
                PlaceElem::Deref(MirTy::Struct(s)),
                PlaceElem::Field(idx, ty),
            ],
            ty,
        }
    }

    /// This place projected by `elem`, typed as `elem` yields.
    pub fn project(mut self, elem: PlaceElem) -> Self {
        self.ty = match elem {
            PlaceElem::Deref(t) | PlaceElem::Field(_, t) | PlaceElem::EnumPayload(_, t) => t,
            PlaceElem::EnumTag(tag) => tag.int.into(),
        };
        self.proj.push(elem);
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Operand {
    Unit,
    Int(i64),
    Fixed(IntTy, i128),
    /// A float by its bits (an `f32`'s in the low 32).
    Float(FloatTy, u64),
    Bool(bool),
    Str(String),
    NullPtr,
    /// The address of function `func` (glue, a task frame's step function, a `par` site's branch).
    FnAddr(String),
    /// The address of runtime function `.0` (an owner's backing).
    RtAddr(RtFn),
    /// The address of a read-only global holding these bytes, one per distinct contents (a
    /// `b"…"` literal's view, decision 4298).
    Bytes(Vec<u8>),
    /// The address of the read-only global holding a borrowed constant (`&C`), one per distinct
    /// contents.
    Static(ConstData),
    /// The address of symbol `.0`, a `static` item's.
    Symbol(String),
    /// The address of `place` for the length of one runtime call, which keeps no copy of it; an
    /// address that outlives the statement is `Rvalue::AddrOf`, so the frame pass sees it.
    Addr(Place),
    Place(Place),
}

impl Operand {
    /// Local `local`, of type `ty`, read.
    pub fn local(local: LocalId, ty: MirTy) -> Self {
        Operand::Place(Place::local(local, ty))
    }

    pub fn ty(&self) -> MirTy {
        match self {
            Operand::Unit => MirTy::Unit,
            Operand::Int(_) => MirTy::Int,
            Operand::Fixed(it, _) => MirTy::Fixed(*it),
            Operand::Float(ft, _) => MirTy::Float(*ft),
            Operand::Bool(_) => MirTy::Bool,
            Operand::Str(_) => MirTy::Str,
            Operand::NullPtr
            | Operand::FnAddr(_)
            | Operand::RtAddr(_)
            | Operand::Bytes(_)
            | Operand::Static(_)
            | Operand::Symbol(_)
            | Operand::Addr(_) => MirTy::Ptr,
            Operand::Place(p) => p.ty,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SaturatingOp {
    Add,
    Sub,
    Mul,
}

/// A conversion's source or destination: an integer or a float type (`Int` is `I64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumTy {
    Int(IntTy),
    Float(FloatTy),
    /// A `char`, an `i32` holding a scalar value (R-Char).
    Char,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConvertKind {
    From,
    Wrap,
    Sat,
    Nearest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OverflowOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AtomicRmwOp {
    Xchg,
    Add,
    Sub,
    And,
    Or,
    Xor,
    /// Signed and unsigned maximum and minimum (`fetch_max`/`fetch_min` by the cell's type).
    Max,
    Min,
    UMax,
    UMin,
}

/// Whether a compare-exchange may fail though the cell held the expected value (`cmpxchg weak`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CasStrength {
    Strong,
    Weak,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BranchHint {
    None,
    ThenCold,
    ElseCold,
}

/// A `const`'s value as a read-only global's contents: its bytes as the value's layout holds
/// them, and at the offsets of `relocs` the address of another read-only global.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ConstData {
    pub bytes: Vec<u8>,
    pub align: usize,
    /// In increasing offset order, each 8 bytes over zeroes in `bytes`.
    pub relocs: Vec<(usize, Reloc)>,
}

/// The address a pointer word of a `ConstData` holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Reloc {
    /// A `Str`'s: its `@.str.N` global.
    Str(String),
    /// A static byte view's data: its `@.bytes.N` global.
    Bytes(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rvalue {
    Use(Operand),
    AddrOf(Place),
    Binary(BinOp, Operand, Operand),
    /// Integer arithmetic the checker proved in range (R-OverflowFact): it cannot wrap.
    Proved(OverflowOp, Operand, Operand),
    SaturatingArith(SaturatingOp, IntTy, Operand, Operand),
    /// `count_ones` and the other `Bits` built-ins at `.1`, over the operand (and amount).
    Bits(BitsOp, IntTy, Vec<Operand>),
    /// `select_unpredictable`: `.1` if `.0` else `.2`, as one `select` the optimiser keeps.
    SelectUnpredictable(Operand, Operand, Operand),
    Convert(ConvertKind, NumTy, NumTy, Operand),
    /// A float built-in at float type `.1` over its operands, as `float::apply` defines it
    /// (`ffrom_bits`' operand is the bits, its type `.1`'s).
    Float(FloatOp, FloatTy, Vec<Operand>),
    /// Vector operation `op` over `args`, whose first vector has `n` lanes of `lane`
    /// (systems.md §18.2): each lane-wise one is the scalar operation per lane.
    Simd {
        op: SimdRv,
        n: u32,
        lane: Lane,
        args: Vec<Operand>,
    },
    /// The struct the destination is, of these fields.
    Aggregate(Vec<Operand>),
    ZeroInit(MirTy),
    /// The value `ConstData` holds, copied from a read-only global: a `Bytes[n]` or array
    /// `const`'s.
    ConstData(ConstData),
    Closure {
        func: String,
        env: Operand,
    },
    /// An arena's `alloc` of `size` bytes aligned to `align` (rt.c's arena policy).
    ArenaAlloc {
        arena: Operand,
        size: usize,
        align: usize,
    },
    /// The root heap's `alloc` of `size` bytes aligned to `align`.
    HeapAlloc {
        size: usize,
        align: usize,
    },
    /// `ArenaAlloc` of `bytes` bytes aligned to `align`, either known only at run time
    /// (`alloc_raw`, an explicit `alloc(l)`).
    ArenaAllocBytes {
        arena: Operand,
        bytes: Operand,
        align: Operand,
    },
    /// `HeapAlloc` of `bytes` bytes aligned to `align`, either known only at run time.
    HeapAllocBytes {
        bytes: Operand,
        align: Operand,
    },
    /// A pool node of `size` bytes aligned to `align` from the pool's backing: its handle.
    PoolAlloc {
        pool: Operand,
        size: usize,
        align: usize,
    },
    /// The bytes from address `.0` to the next multiple of `.1` (at least 1): `ptr_align_offset`.
    PtrAlignOffset(Operand, Operand),
    /// `ptr_tag`: `ptr` with its low address bits below `align` replaced by `tag`, keeping its
    /// provenance (`llvm.ptrmask`, then a byte step; R-Provenance clause 3).
    PtrTag {
        ptr: Operand,
        tag: Operand,
        align: usize,
    },
    /// `ptr_tag_of`: the low address bits of `.0` below `.1`, as a `usize`.
    PtrTagOf(Operand, usize),
    /// `ptr_is_null`: whether `.0` with its bits below `.1` cleared is null, as a `Bool`.
    PtrIsNull(Operand, usize),
    /// `ptr_from_addr`: the pointer at the address `.0`, a `usize` (`inttoptr`).
    PtrFromAddr(Operand),
    /// `ptr_addr`: the address `.0` is, a `usize` (`ptrtoint`).
    PtrAddr(Operand),
    /// The root `Cpu`'s answer for a feature (systems.md §18.4): `true` where the build's target
    /// has it, else its bit of the word the runtime filled at start-up (`weir_rt_cpu`), as a
    /// `Bool`.
    CpuHas(crate::prelude::Feature),
    /// Whether code holding the CPU features `features` (`Feature::bit`s) with the build's
    /// target's is at `level`, as a `Bool`: a constant of the build, `Isa.level()`'s answer
    /// (systems.md §18.4 "A kernel chosen by level").
    IsaLevelIs {
        features: u8,
        level: crate::prelude::IsaLevel,
    },
    /// A frame of step function `func`'s layout from the root heap (a recursive suspending call).
    HeapAllocFrame(String),
    /// The same as a frame chunk (`layout::FRAME_CHUNK`) through a capability's backing pair
    /// `(backing, env)` (R-FrameAlloc); the frame pass checks that `func`'s frame fits it.
    ChunkFrame {
        backing: Operand,
        env: Operand,
        func: String,
    },
    /// The byte size of step function `func`'s frame (a `par` site's branch frames).
    FrameSize(String),
    /// The alignment of step function `func`'s frame (a `par` site's branch frames).
    FrameAlign(String),
    /// The frame the last suspension of a chain driven at body `body` started at, or with
    /// `step` its direct step (`IrFn::Inner`, `IrFn::InnerStep`); null where that body's chains
    /// are never resumed directly (`Direct`). The frame pass resolves it.
    Noted {
        step: bool,
        body: String,
    },
    /// Address `base + idx` bytes past `base` (`getelementptr i8`).
    PtrAdd(Operand, Operand),
    /// `count` values of `ty` in bytes, as LLVM lays them out (its alloc size, padding included).
    SizeOf {
        ty: MirTy,
        count: Operand,
    },
    /// The address of element `index` of an array of `ty` starting at `ptr`: with `inbounds`,
    /// one lowering knows lies in the array or one past it (a bounds-checked element), else a
    /// wrapping step that may leave the object and come back (`ptr_offset`, Rust's
    /// `wrapping_add`), never LLVM's poison.
    PtrIndex {
        ty: MirTy,
        ptr: Operand,
        index: Operand,
        inbounds: bool,
    },
    /// Load a value of the given type from a pointer (unaligned).
    PtrLoad(MirTy, Operand),
}

/// A bitwise operation on one integer type's bits: `and`, `or`, `xor`, and the shifts `shl` and
/// `shr` (arithmetic for signed types, logical for unsigned). A shift's amount is checked before
/// the statement runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BitOp {
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

impl BitOp {
    pub fn name(self) -> &'static str {
        match self {
            BitOp::And => "and",
            BitOp::Or => "or",
            BitOp::Xor => "xor",
            BitOp::Shl => "shl",
            BitOp::Shr => "shr",
        }
    }
}

/// A vector operation (`Rvalue::Simd`); `n` and `lane` are its first vector operand's, or for
/// `Splat` its result's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdRv {
    /// Scalar `args[0]` in every lane.
    Splat,
    /// Lane `args[1]` (a `usize` the checker proved below `n`) of `args[0]`.
    Extract,
    /// `args[0]` with lane `args[1]` replaced by scalar `args[2]`.
    Insert,
    /// A comparison `simd_eq` … `simd_ge` to a `Mask`; float lanes compare ordered (NaN false).
    Cmp(SimdOp),
    /// Mask `args[0]`'s lane of `args[1]`, else of `args[2]`.
    Select,
    /// `mask_any`, `mask_all` (a `Bool`), `mask_bits` (a `u64`, lane `k` at bit `k`),
    /// `mask_count` (a `usize`), and `mask_first`'s lane: the lowest set one, a `usize`
    /// (meaningful only when one is set).
    MaskQuery(SimdOp),
    /// `simd_reduce_*`; a float sum and a float minimum or maximum combine lane `k` with lane
    /// `k + n/2`, halving until one lane is left (the interpreter's order).
    Reduce(SimdOp),
    /// `simd_reverse`.
    Reverse,
    /// `simd_lookup16` in a table of `.0` lanes: lane `k` is lane `args[0][k] & 15` of the
    /// 16-lane table `args[1]`, or of lane `k`'s 16-lane chunk of an `n`-lane one.
    Lookup16(u32),
    /// `simd_madd` (`n` lanes of `i16`, wrapping into `n / 2` of `i32`) and, `.0` set,
    /// `simd_saturating_madd` (`u8` lanes by `i8` ones, clamped into `n / 2` of `i16`): lane `k`
    /// is `args[0][2k] * args[1][2k] + args[0][2k+1] * args[1][2k+1]`.
    Madd(bool),
    /// `simd_bitcast` to `.0` lanes of `.1`: the operand's bytes, the same `n * size(lane)`.
    Bitcast(u32, Lane),
    /// Wrapping `+% -% *%`, lane by lane (`add[p]` and kin once their overflow test passed).
    Wrap(OverflowOp),
    /// Whether `Wrap` of the operands overflows the lane type in some lane, as a `Bool`.
    Overflows(OverflowOp),
    /// A bitwise operation lane by lane; a shift's amounts are checked before (`BadShift`).
    Bit(BitOp),
    /// Whether some lane of shift amount `args[0]` lies outside `0..bits`, as a `Bool`.
    BadShift,
    /// `bit_not`.
    Not,
    Sat(SaturatingOp),
    Bits(BitsOp),
    /// A float built-in lane by lane; `fis_nan` gives a `Mask`.
    Float(FloatOp),
    /// A conversion to lanes of `.1`, lane by lane (the scalar `Rvalue::Convert`).
    Convert(ConvertKind, Lane),
    /// Whether every lane of `args[0]` is exactly a value of lane type `.0` (`try_from`), as a
    /// `Bool`; the converted vector is `Convert`'s (`Wrap` from integers, `Sat` from floats).
    Exact(Lane),
    /// `n` lanes from the element address `args[0]` of a slice of `lane`s.
    Load,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Stmt {
    /// The source position of the statements after it in its block, up to the next `Loc`, and
    /// of the block's terminator; a block's statements before its first `Loc` are at its
    /// function's first position. Debug locations only: it runs nothing.
    Loc(Span),
    Assign(Place, Rvalue),
    OverflowArith {
        op: OverflowOp,
        it: IntTy,
        lhs: Operand,
        rhs: Operand,
        val_dst: Place,
        ovf_dst: Place,
    },
    DivRem {
        is_rem: bool,
        it: IntTy,
        lhs: Operand,
        rhs: Operand,
        dst: Place,
    },
    /// `dst = lhs op rhs` on `it`'s bits.
    Bitwise {
        op: BitOp,
        it: IntTy,
        lhs: Operand,
        rhs: Operand,
        dst: Place,
    },
    TryFromCheck {
        src: NumTy,
        dst: NumTy,
        arg: Operand,
        ok_dst: Place,
        val_dst: Place,
    },
    PoolCheck {
        pool: Operand,
        handle: Operand,
        ok_dst: Place,
        ptr_dst: Place,
    },
    PoolFree {
        pool: Operand,
        handle: Operand,
        ok_dst: Place,
        ptr_dst: Place,
    },
    AtomicMemLoad {
        ty: MirTy,
        ptr: Operand,
        ord: AtomicOrd,
        dst: Place,
    },
    AtomicMemStore {
        ty: MirTy,
        ptr: Operand,
        val: Operand,
        ord: AtomicOrd,
    },
    AtomicRmw {
        op: AtomicRmwOp,
        ty: MirTy,
        ptr: Operand,
        val: Operand,
        ord: AtomicOrd,
        dst: Place,
    },
    AtomicCmpXchg {
        ty: MirTy,
        ptr: Operand,
        expected: Operand,
        new: Operand,
        succ: AtomicOrd,
        fail: AtomicOrd,
        strength: CasStrength,
        val_dst: Place,
        ok_dst: Place,
    },
    /// `spin_loop()`: the target's busy-wait hint, if it has one.
    SpinHint,
    /// `prefetch(p)` (`write`: `prefetch_write`): one `llvm.prefetch` of address `ptr`, data
    /// cache, locality 3; it accesses nothing, so any address is legal.
    Prefetch {
        ptr: Operand,
        write: bool,
    },
    /// A frame chunk (`layout::FRAME_CHUNK`) into `dst` through backing pair `(backing, env)`,
    /// taken at a call R-FrameAlloc clause 5 names, right before it (a shield mark may sit
    /// between): the frame pass makes it that call's frame when the call is a recursive step
    /// call, and a plain `FrameChunk` runtime call otherwise. The lowering frees it after the
    /// call.
    FrameChunk {
        dst: LocalId,
        backing: Operand,
        env: Operand,
    },
    /// `fence(ord)` (`fence ord`) or, with `single_thread`, `compiler_fence(ord)` (`fence
    /// syncscope("singlethread") ord`).
    Fence {
        ord: AtomicOrd,
        single_thread: bool,
    },
    /// Store `val` (its own type) through pointer `ptr` (unaligned).
    PtrStore {
        ptr: Operand,
        val: Operand,
    },
    /// Store vector `val` at element address `ptr` of a slice of its lanes.
    SimdStore {
        ptr: Operand,
        val: Operand,
    },
    /// Copy `len` bytes from `src` to `dst`; the ranges may overlap unless `disjoint` (then
    /// `llvm.memcpy`, else `llvm.memmove`). `elem` is the type both pointers are aligned for (a
    /// raw slot move: `alloc_raw` honours its `T`'s alignment and `ptr_offset` steps whole
    /// slots); `None` claims byte alignment.
    MemMove {
        dst: Operand,
        src: Operand,
        len: Operand,
        elem: Option<MirTy>,
        disjoint: bool,
    },
    /// A call of a lowered function, clause or closure value `{ ptr fn, ptr env }`.
    Call {
        dst: Place,
        callee: Callee,
        ret: RetShape,
        args: Vec<Operand>,
    },
    /// Starts step function `func` in the frame at `frame`: state 0 and the parameters. With
    /// `linked`, the step function emitting it steps the frame only to pass its suspensions on
    /// (`frame::rewrite_calls`), so the frame's direct step continues it once done
    /// (`frame::Direct`), else that link is null; and its first step, the next statement, passes
    /// `STEP_START`, so the state is not stored, nor the slot: such a frame is never a
    /// continuation, which only a drive's body frame is.
    StepStart {
        func: String,
        frame: Operand,
        args: Vec<Operand>,
        linked: bool,
    },
    /// One step of `func`'s frame; `susp` is set when it suspended, else the call's results are
    /// written as for a `Call` of shape `Fallible` (`code: None`) or `WithBody`. With `via`, the step
    /// function is the one that pointer names, of `func`'s signature (a task's).
    StepCall {
        susp: LocalId,
        dst: Place,
        code: Option<LocalId>,
        unw: LocalId,
        func: String,
        frame: Operand,
        cancel: Operand,
        via: Option<Operand>,
    },
    /// A call of runtime function `func` (`rt.c`) with scalar or pointer arguments.
    RtCall {
        dst: Option<Place>,
        func: RtFn,
        args: Vec<Operand>,
    },
    /// `RtCall` of an inline helper the module defines.
    IrCall {
        dst: Option<Place>,
        func: IrFn,
        args: Vec<Operand>,
    },
}

/// The function a `Stmt::Call` runs.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Callee {
    /// A lowered function or clause, by name.
    Fn(String),
    /// A closure value `{ ptr fn, ptr env }`; the env is the first argument.
    Closure(Operand),
}

/// What a `Stmt::Call`'s callee returns besides its value (its `FnShape`), and the locals that
/// take it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RetShape {
    Plain,
    Fallible { unw: LocalId },
    WithBody { code: LocalId, unw: LocalId },
}

impl RetShape {
    pub fn shape(self) -> FnShape {
        match self {
            RetShape::Plain => FnShape::Plain,
            RetShape::Fallible { .. } => FnShape::Fallible,
            RetShape::WithBody { .. } => FnShape::WithBody,
        }
    }
}

/// What a function returns besides its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnShape {
    /// The value only: the function cannot abort.
    Plain,
    /// `{ ptr unw, T val }`.
    Fallible,
    /// `{ i64 code, ptr unw, T val }`: a `with` body's or a task's, whose code is a structured
    /// exit.
    WithBody,
}

impl FnShape {
    /// `Fallible` if `fallible`, else `Plain`.
    pub fn fallible_if(fallible: bool) -> Self {
        if fallible {
            FnShape::Fallible
        } else {
            FnShape::Plain
        }
    }
}

/// Whether a function is inlined at every call, at none, or as LLVM decides, with or without a
/// hint. Lowering marks its own units by size and speed, never for correctness; a user's
/// `#[inline…]` replaces that mark both ways (`From<InlineHint>`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inline {
    Auto,
    /// LLVM `inlinehint`: its threshold raised (225 to 325 at `-O2`), no more.
    Hint,
    /// LLVM `alwaysinline`.
    Always,
    /// LLVM `noinline`.
    Never,
    /// LLVM `cold` and `noinline`.
    Cold,
}

impl From<crate::syntax::InlineHint> for Inline {
    fn from(h: crate::syntax::InlineHint) -> Self {
        use crate::syntax::InlineHint;
        match h {
            InlineHint::Hint => Inline::Hint,
            InlineHint::Always => Inline::Always,
            InlineHint::Never => Inline::Never,
            InlineHint::Cold => Inline::Cold,
        }
    }
}

/// A unit lowered from a function or clause: its symbol, the function or clause (`f`, `H.op`,
/// named as the program writes it) and where it is declared, and its hint if any.
#[derive(Clone, Debug)]
pub struct Origin {
    pub sym: String,
    pub item: String,
    pub at: Span,
    pub hint: Option<crate::syntax::InlineHint>,
}

/// What the lowering made a function for, as the frame pass needs it (`frame::lay_out_frames`):
/// a set of the flags below.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FnRoles(u16);

impl FnRoles {
    /// A step function whatever it calls: a body a suspending handler drives, a task.
    pub const FORCED: FnRoles = FnRoles(1);
    /// Taken for one that may suspend when it was finished (`LowerCtx::push_fn`): with
    /// `FORCED`, an over-approximation of the frame pass's `step`.
    pub const MAY_STEP: FnRoles = FnRoles(1 << 1);
    /// A task frame's step function, whose header also holds its step function and backing
    /// arena (`TASK_EXTRA`): a `task(f)` task.
    pub const TASK: FnRoles = FnRoles(1 << 2);
    /// A `par` statement's branch wrapper, which rt.c calls as a `WeirBranchFn`: its `int8_t`
    /// result is extended at the definition, since Apple's arm64 C caller reads the whole
    /// register (decision 15308).
    pub const PAR_BRANCH: FnRoles = FnRoles(1 << 3);
    /// The stub of a closure literal whose function exists only per direct call: no indirect
    /// call may reach one.
    pub const STUB: FnRoles = FnRoles(1 << 4);
    /// A closure literal function whose value some binding holds without its literal: only
    /// these reach an indirect call (W-FnValue: a `fn` value flows only from a literal through
    /// `let`s and arguments).
    pub const ESCAPED: FnRoles = FnRoles(1 << 5);
    /// Glue a release site calls that may suspend: it returns `{ unw, … }` and is called
    /// directly, never by the runtime (decision 3590).
    pub const SUSPENDING_GLUE: FnRoles = FnRoles(1 << 6);
    /// A foreign entry (decision 7324): the plain function a C frame calls for a closure that
    /// may step, whose one call of it the frame pass drives in a frame of its own when the
    /// closure steps, so that call never makes it a step function.
    pub const FOREIGN: FnRoles = FnRoles(1 << 7);
    /// What C calls an `export "C" fn` by: a global symbol of the C signature, whose narrow
    /// result is extended as C's callers read it.
    pub const EXPORT: FnRoles = FnRoles(1 << 8);

    pub fn has(self, r: FnRoles) -> bool {
        self.0 & r.0 == r.0
    }
}

impl std::ops::BitOr for FnRoles {
    type Output = FnRoles;
    fn bitor(self, r: FnRoles) -> FnRoles {
        FnRoles(self.0 | r.0)
    }
}

/// A C type of a runtime signature, as LLVM spells it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtTy {
    Void,
    /// `uint8_t`.
    I8,
    /// `int8_t`.
    S8,
    I32,
    I64,
    Ptr,
    /// A pointer the callee keeps no copy of, declared `nocapture`: without it an arena header
    /// escapes and LLVM reloads its bump pointer after every store through a box
    /// (spikes/native-bench, k2).
    PtrNc,
}

impl RtTy {
    /// The parameter as a declaration states it. A narrow integer is extended to 32 bits by
    /// the caller, as C's ABI asks on Apple's arm64 and clang's x86-64 (each C callee there
    /// reads the whole register): LLVM extends each argument of a call to a declaration so
    /// marked. A result is declared bare, so no caller assumes its upper bits: AArch64 Linux's
    /// C leaves them unspecified.
    pub fn decl(self) -> &'static str {
        match self {
            RtTy::PtrNc => "ptr nocapture",
            RtTy::I8 => "i8 zeroext",
            RtTy::S8 => "i8 signext",
            t => t.ir(),
        }
    }

    /// The type as a call spells it.
    pub fn ir(self) -> &'static str {
        match self {
            RtTy::Void => "void",
            RtTy::I8 | RtTy::S8 => "i8",
            RtTy::I32 => "i32",
            RtTy::I64 => "i64",
            RtTy::Ptr | RtTy::PtrNc => "ptr",
        }
    }
}

impl fmt::Display for RtTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.ir())
    }
}

/// The runtime's entry points (`rt.c`, `rt_dev.c`), one row each: the variant, its C symbol,
/// its signature and its declaration's attributes (`rt_prototypes_match` checks the rows
/// against the C prototypes).
macro_rules! rt_fns {
    ($($(#[$m:meta])* $v:ident = $name:literal ($($p:ident),*) -> $r:ident $($attrs:literal)?;)*) => {
        /// A runtime entry point an `RtCall` names.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum RtFn {
            $($(#[$m])* $v,)*
        }

        impl RtFn {
            #[cfg(test)]
            const ALL: &[RtFn] = &[$(RtFn::$v),*];

            pub fn name(self) -> &'static str {
                match self {
                    $(RtFn::$v => $name,)*
                }
            }

            /// The return type and parameter types, as the C prototype states them.
            pub fn sig(self) -> (RtTy, &'static [RtTy]) {
                match self {
                    $(RtFn::$v => (RtTy::$r, &[$(RtTy::$p),*]),)*
                }
            }

            /// The declaration's attributes.
            pub fn decl_attrs(self) -> &'static str {
                match self {
                    $(RtFn::$v => concat!("" $(, $attrs)?),)*
                }
            }
        }
    };
}

rt_fns! {
    /// Starts the runtime from `main`'s `argc`/`argv`.
    Init = "weir_rt_init" (I32, Ptr) -> Void;
    /// `Init` for a program whose package says `runtime sealed`: it reads no `WEIR_` variable.
    InitSealed = "weir_rt_init_sealed" (I32, Ptr) -> Void;
    /// `weir build --confine`, after `Init`: the kernel enforces the root authority, the
    /// `confine::Authority` bits held (systems.md §26).
    Confine = "weir_rt_confine" (I64) -> Void;
    Halt = "weir_rt_halt" (Ptr) -> Void " noreturn";
    /// A root `Panic`'s panic: the message, and where the user's code panicked (`file:line:col`
    /// as `SourceMap::site` names it, or null).
    Fatal = "weir_rt_fatal" (Ptr, Ptr) -> Void " noreturn";
    /// A root `Panic`'s failed bounds check: the index, the length, and where, as `Fatal`.
    FatalBounds = "weir_rt_fatal_bounds" (I64, I64, Ptr) -> Void " noreturn";
    /// A root `Panic`'s `panic_detail`: the message, the detail's bytes and length, and where, as
    /// `Fatal`.
    FatalDetail = "weir_rt_fatal_detail" (Ptr, Ptr, I64, Ptr) -> Void " noreturn";
    Unwind = "weir_rt_unwind" (Ptr) -> Void " noreturn";
    /// The run's `exit <code>` outcome: `main`'s `ExitCode`, or the root `Exit`'s unwind.
    Exit = "weir_rt_exit" (I8) -> Void " noreturn";
    /// The root `Env.arg(i, b)`: index, buffer, its length, the result's (tag, value).
    EnvArg = "weir_rt_env_arg" (I64, Ptr, I64, Ptr) -> Void;
    /// The root `Env.var(name, b)`: the name's bytes, the buffer, the result's (tag, value).
    EnvVar = "weir_rt_env_var" (Ptr, I64, Ptr, I64, Ptr) -> Void;
    /// The root `Env.var_at(i, b)`: index, buffer, its length, the result's (tag, value).
    EnvVarAt = "weir_rt_env_var_at" (I64, Ptr, I64, Ptr) -> Void;
    /// The root `Env.program(b)`: buffer, its length, the result's (tag, value).
    EnvProgram = "weir_rt_env_program" (Ptr, I64, Ptr) -> Void;
    /// The root `Stdin.read(b)` (line 0) or `Stdin.read_line(b)` (line 1): the buffer, its
    /// length, whether to stop after a `\n`, the result's (tag, value).
    StdinRead = "weir_rt_stdin_read" (Ptr, I64, S8, Ptr) -> Void;
    /// The root `Terminal`'s ops: whether the standard stream of this descriptor is a terminal.
    IsTerminal = "weir_rt_is_terminal" (S8) -> I8;
    /// How many columns (0) or rows (1) the terminal has.
    TerminalSize = "weir_rt_terminal_size" (S8) -> I64;
    /// The root `Threads`' `name_errno(b)` (0), `pin_errno(b)` (1) and `cpus_errno(b)` (2): which,
    /// the view, its length, the result's (tag, value).
    Thread = "weir_rt_thread_op" (S8, Ptr, I64, Ptr) -> Void;
    /// The root `Threads.stack_size(bytes)`.
    StackSize = "weir_rt_stack_size" (I64) -> Void;
    /// The root `Threads.threads_refused()`.
    ThreadsRefused = "weir_rt_threads_refused" () -> I64;
    /// The root `Threads.cpu_quota()`.
    CpuQuota = "weir_rt_cpu_quota" () -> I64;
    OutUnit = "weir_rt_out_unit" () -> Void;
    OutInt = "weir_rt_out_int" (I64) -> Void;
    OutUint = "weir_rt_out_uint" (I64) -> Void;
    /// A float's bits (an `f32`'s zero-extended) and whether it is an `f32`.
    OutFloat = "weir_rt_out_float" (I64, I8) -> Void;
    OutBool = "weir_rt_out_bool" (I8) -> Void;
    /// `main`'s `char`, its scalar value zero-extended: printed as its literal.
    OutChar = "weir_rt_out_char" (I64) -> Void;
    OutStr = "weir_rt_out_str" (Ptr) -> Void;
    OutTag = "weir_rt_out_tag" (Ptr) -> Void;
    /// `main`'s array: its address, its dimensions' `(length, stride)` pairs outermost first,
    /// their count, the scalar element's form (`elem_kind`, llvm.rs) and the label every
    /// element prints for an opaque one.
    OutArray = "weir_rt_out_array" (Ptr, Ptr, I64, I8, Ptr) -> Void;
    /// The root `Alloc`'s `alloc` (only the root's ops reach the heap).
    HeapAlloc = "weir_rt_heap_alloc" (I64, I64) -> Ptr;
    /// `realloc_raw` on the root: the block grown or shrunk in place or moved (decision 1241).
    /// `cold`: a buffer grows by doubling, so its growth is the rare path where it is reached.
    HeapRealloc = "weir_rt_heap_realloc" (Ptr, I64, I64, I64) -> Ptr " cold";
    /// A task or recursive call's frame from the root heap, through the thread's frame
    /// magazine (decision 1742).
    FrameAlloc = "weir_rt_frame_alloc" (I64, I64) -> Ptr;
    /// A frame chunk (`layout::FRAME_CHUNK`, its size and alignment) through a capability's
    /// backing pair `(fn, env)`: its `alloc` run (R-FrameAlloc).
    FrameChunk = "weir_rt_frame_chunk" (Ptr, Ptr, I64, I64) -> Ptr;
    /// A frame larger than its chunk or aligned past it (of the size and alignment the last two
    /// give): one request through the backing pair, its layout rounded up to whole chunks (its
    /// `alloc` run once, as the interpreter runs it for one chunk), which `FrameChunkFree` gives
    /// back with the layout it was taken at.
    FrameChunkOver = "weir_rt_frame_chunk_over" (Ptr, Ptr, I64, I64, I64, I64) -> Ptr;
    /// A frame chunk back through the backing pair it came from: its `free` run.
    FrameChunkFree = "weir_rt_frame_chunk_free" (Ptr, Ptr, Ptr, I64, I64) -> Void;
    ArenaRefill = "weir_rt_arena_refill" (PtrNc, I64) -> Ptr;
    /// An arena's refill for a 16-aligned inline bump.
    ArenaRefillAligned = "weir_rt_arena_refill_aligned" (PtrNc, I64, I64) -> Ptr;
    /// An arena's `alloc` aligned past what the inline bump serves (8, and 16 padded).
    ArenaAllocAligned = "weir_rt_arena_alloc" (PtrNc, I64, I64) -> Ptr;
    /// An arena's `resize` of its newest block: whether it grew or shrank in place.
    ArenaResize = "weir_rt_arena_resize" (PtrNc, Ptr, I64, I64) -> I8;
    /// Starts an owner over its backing `(fn, env)` pair (research/alloc-storage.md §2.4).
    ArenaInit = "weir_rt_arena_init" (Ptr, Ptr, Ptr) -> Void;
    PoolInit = "weir_rt_pool_init" (Ptr, Ptr, Ptr) -> Void;
    /// Poisons the header a move left behind (`FnBuilder::relocate_pool`): every handle is
    /// stale through it, its release frees nothing and an allocation through it halts.
    PoolMoved = "weir_rt_pool_moved" (Ptr) -> Void;
    /// The root's, an arena's and a pool's `alloc` backing functions, whose addresses an owner
    /// holds.
    RootBacking = "weir_rt_root_backing" (Ptr, Ptr, I64, I64) -> Ptr;
    ArenaBacking = "weir_rt_arena_backing" (Ptr, Ptr, I64, I64) -> Ptr;
    PoolBacking = "weir_rt_pool_backing" (Ptr, Ptr, I64, I64) -> Ptr;
    PoolAlloc = "weir_rt_pool_alloc" (Ptr, I64, I64) -> I64;
    /// A block through a pool's `alloc`: a node of the pool, its address.
    PoolBox = "weir_rt_pool_box" (Ptr, I64, I64) -> Ptr;
    PoolFree = "weir_rt_pool_free" (Ptr, I64) -> Ptr;
    /// Gives a freed pool node back to the pool's backing.
    PoolNodeFree = "weir_rt_pool_node_free" (Ptr, Ptr, I64, I64) -> Void;
    /// A pool's backing environment: the arena or pool it allocates from, or a user `Alloc`
    /// handler's frame (a frame through the pool's `alloc`, `frame::Hop::PoolEnv`).
    PoolEnv = "weir_rt_pool_env" (Ptr) -> Ptr;
    Event = "weir_rt_event" (Ptr) -> Void;
    Signal = "weir_rt_signal" (Ptr) -> Void;
    Stderr = "weir_rt_stderr" (Ptr) -> Void;
    StderrBytes = "weir_rt_stderr_bytes" (Ptr, I64) -> Void;
    EventBytes = "weir_rt_event_bytes" (Ptr, I64) -> Void;
    /// The root `Stdout`'s ops: `(bytes, length)` to the process's standard output.
    Stdout = "weir_rt_stdout" (Ptr, I64) -> Void;
    /// The root `Stdout.try_write(b)` (0) or `Stderr.try_write(b)` (1): the bytes, their length,
    /// which stream, the result's (tag, value).
    StreamTry = "weir_rt_stream_try" (Ptr, I64, S8, Ptr) -> Void;
    Coin = "weir_rt_coin" () -> I8;
    Choice = "weir_rt_choice" (I64) -> I64;
    /// `disk_unsynced[lb](who)`, `disk_settle[lb](who, how)` and `disk_lose[lb](f, how)` (`f`
    /// the descriptor's address) on the simulated tree (R-Device clause 13).
    DiskUnsynced = "weir_rt_disk_unsynced" (I64) -> I64;
    DiskSettle = "weir_rt_disk_settle" (I64, I64) -> I64;
    DiskLose = "weir_rt_disk_lose" (Ptr, I64) -> I64;
    /// `map_bytes(f)` (`f` the descriptor's address, R-Path clause 6): the snapshot's address,
    /// its length written through the second operand.
    MapBytes = "weir_rt_map_bytes" (Ptr, Ptr) -> Ptr;
    HeapFree = "weir_rt_heap_free" (Ptr) -> Void;
    /// The value a handle of C's names, claimed: the handle, its type's kind, whether the claim
    /// is alone, and who asks (R-ExportHandle clause 5). It ends the process where it fails.
    HandleClaim = "weir_rt_handle_claim" (I64, I64, I8, Ptr) -> Ptr;
    /// Gives back a claim: the handle, and whether it was alone.
    HandleRelease = "weir_rt_handle_release" (I64, I8) -> Void;
    /// Ends the handle, claimed alone, of a value taken out.
    HandleEnd = "weir_rt_handle_end" (I64) -> Void;
    /// A handle of a value: its block and its type's kind.
    HandleNew = "weir_rt_handle_new" (Ptr, I64) -> I64;
    /// A root-heap frame back to the freeing thread's frame magazine (decision 1742).
    FrameFree = "weir_rt_frame_free" (Ptr, I64) -> Void;
    /// rt.c never stores the arena pointer, so the arena header does not escape.
    ArenaDestroy = "weir_rt_arena_destroy" (PtrNc) -> Void;
    /// Registers a tracked value of a glue kind (the program's numbering of stored types).
    TrackedRegister = "weir_rt_tracked_register" (Ptr, I64, Ptr) -> Void;
    /// Releases a tracked arena: the glue runs each registered value's glue by its kind, with
    /// the capabilities in scope at the call.
    TrackedDestroy = "weir_rt_tracked_destroy" (Ptr, Ptr, Ptr) -> Void;
    /// A tracked release lowered in the releasing function, for glue that may suspend
    /// (decision 3590): detaches the arena's drop list, a cursor for `TrackedNext`.
    TrackedTake = "weir_rt_tracked_take" (Ptr) -> Ptr;
    /// The next value whose glue is due from a drop-list cursor, its glue kind written through
    /// the second argument; null once none is left.
    TrackedNext = "weir_rt_tracked_next" (Ptr, Ptr) -> Ptr;
    PoolRegister = "weir_rt_pool_register" (Ptr, I64, I64) -> Void;
    PoolDestroy = "weir_rt_pool_destroy" (Ptr, Ptr, Ptr) -> Void;
    /// `TrackedTake` of a pool: its newest registered slot, a cursor for `PoolNext`.
    PoolTake = "weir_rt_pool_take" (Ptr) -> I64;
    /// `TrackedNext` of a pool: `(pool, cursor, kind)`.
    PoolNext = "weir_rt_pool_next" (Ptr, Ptr, Ptr) -> Ptr;
    /// What a pool's release does after the glue: its live nodes and slot table go back.
    PoolRelease = "weir_rt_pool_release" (Ptr) -> Void;
    /// A fresh `Rc` cell at the argument (header, count 1); yields the payload pointer.
    RcInit = "weir_rt_rc_init" (Ptr) -> Ptr;
    RcRegister = "weir_rt_rc_register" (Ptr, I64, Ptr) -> Void;
    RcInc = "weir_rt_rc_inc" (Ptr) -> Void;
    /// Decrements the count of an `Rc` payload; true when it reached zero and its glue is due.
    RcDec = "weir_rt_rc_dec" (Ptr) -> I8;
    /// `RcInc` of an `Arc`: an atomic relaxed increment (decision 775).
    ArcInc = "weir_rt_arc_inc" (Ptr) -> Void;
    /// `RcDec` of an `Arc`: an atomic release decrement, the last one acquiring the others.
    ArcDec = "weir_rt_arc_dec" (Ptr) -> I8;
    /// The calling thread's copy of a shared-driven frame's per-drive fields: `(frame, size,
    /// align)`, the copy aligned to the frame's layout (decision 3873). Its answer depends only
    /// on its frame and the calling thread, which one step never changes, so LLVM merges a
    /// function's calls of it; it is called through `IrFn::Comm`.
    Comm = "weir_rt_comm" (Ptr, I64, I64) -> Ptr " nounwind willreturn memory(none)";
    Par = "weir_rt_par" (I64, Ptr, Ptr, I64, I64, I8) -> Ptr;
    Deadlock = "weir_rt_deadlock" () -> Void;
    /// `slots[c]()`: the table's runtime state through its backing pair (`layout::SLOTS_STATE`).
    SlotsInit = "weir_rt_slots_init" (Ptr) -> Void;
    SlotNew = "weir_rt_slot_new" (Ptr, Ptr) -> Void;
    SlotPark = "weir_rt_slot_park" (Ptr, Ptr, Ptr) -> Void;
    /// A clause's park in a program with groups: table, key, continuation, the `with` body's
    /// frame and the task header's group offset, as `SlotMark`'s.
    SlotParkGroup = "weir_rt_slot_park_group" (Ptr, Ptr, Ptr, Ptr, I64) -> Void;
    SlotWake = "weir_rt_slot_wake" (Ptr, Ptr) -> I8;
    SlotPushReady = "weir_rt_slot_push_ready" (Ptr, Ptr) -> Void;
    SlotNext = "weir_rt_slot_next" (Ptr) -> I64;
    SlotTake = "weir_rt_slot_take" (Ptr) -> Ptr;
    SlotTakeParked = "weir_rt_slot_take_parked" (Ptr) -> Ptr;
    SlotDone = "weir_rt_slot_done" (Ptr) -> Void;
    SlotParked = "weir_rt_slot_parked" (Ptr) -> I8;
    SlotDrop = "weir_rt_slot_drop" (Ptr) -> Void;
    /// Table, waker, continuation, op code, the `FdRef`'s address, each buffer operand's
    /// (address, length) in order, the integer operands, `once`, `loopback`.
    SlotSubmit = "weir_rt_slot_submit" (Ptr, Ptr, Ptr, I64, Ptr, Ptr, I64, Ptr, I64, I64, I64, I64, I64) -> Void;
    SlotReap = "weir_rt_slot_reap" (Ptr) -> I64;
    SlotCancel = "weir_rt_slot_cancel" (Ptr, Ptr) -> Void;
    SlotCancelAll = "weir_rt_slot_cancel_all" (Ptr) -> Void;
    SlotLabel = "weir_rt_slot_label" (Ptr, I64) -> I64;
    SlotKill = "weir_rt_slot_kill" (Ptr, I64) -> Void;
    SlotKilled = "weir_rt_slot_killed" (Ptr) -> I8;
    /// `slot_group`: the table, the `Group` written (a slot and its generation, as a `Waker`).
    SlotGroup = "weir_rt_slot_group" (Ptr, Ptr) -> Void;
    /// `task_in(g, f)`'s count of its task in `g` (table, group): the word its header holds.
    GroupEnter = "weir_rt_group_enter" (Ptr, Ptr) -> I64;
    /// A task whose header names a group ended: table, group word.
    GroupLeave = "weir_rt_group_leave" (Ptr, I64) -> Void;
    /// Table, group, continuation, and `SlotMark`'s body frame and group offset.
    SlotGroupJoin = "weir_rt_slot_group_join" (Ptr, Ptr, Ptr, Ptr, I64) -> Void;
    SlotGroupClose = "weir_rt_slot_group_close" (Ptr, Ptr) -> Void;
    SlotGroupCancel = "weir_rt_slot_group_cancel" (Ptr, Ptr) -> Void;
    /// Table, the task this thread steps innermost (`HField::Running`), the group word's offset.
    SlotGroupCancelled = "weir_rt_slot_group_cancelled" (Ptr, Ptr, I64) -> I8;
    SlotJoinedParked = "weir_rt_slot_joined_parked" (Ptr) -> I8;
    SlotTakeJoinedParked = "weir_rt_slot_take_joined_parked" (Ptr) -> Ptr;
    /// Before a park or submit in a program with groups: table, key, continuation, the
    /// `with` body's frame and the group word's offset; the slot keeps the continuation's group.
    SlotMark = "weir_rt_slot_mark" (Ptr, Ptr, Ptr, Ptr, I64) -> Void;
    /// Before a suspending clause parks, readies or submits its continuation, in a program with
    /// groups and some `shield`: the continuation, `SlotMark`'s body frame and offset, and whether
    /// a `shield` covers the suspension, which its task's group word then says.
    SlotShield = "weir_rt_slot_shield" (Ptr, Ptr, I64, I8) -> Void;
    SlotCancelled = "weir_rt_slot_cancelled" () -> I8;
    /// Adds to the shielded drives this thread is in, and answers how many it is in.
    ShieldDepth = "weir_rt_shield_depth" (I64) -> I64;
    /// A `resume` (0) or `cancel` (1) of a continuation whose header `slot` is negative: the
    /// completion it holds goes to its perform site, or the cancel halts.
    SlotDrive = "weir_rt_slot_drive" (Ptr, I8) -> Void;
    SlotInflight = "weir_rt_slot_inflight" (Ptr) -> I64;
    SlotEnabled = "weir_rt_slot_enabled" (Ptr) -> I64;
    SlotReapAt = "weir_rt_slot_reap_at" (Ptr, I64) -> I64;
    SlotFailAt = "weir_rt_slot_fail_at" (Ptr, I64, I64) -> I64;
    SlotBytesAt = "weir_rt_slot_bytes_at" (Ptr, I64) -> I64;
    SlotLabelAt = "weir_rt_slot_label_at" (Ptr, I64, I8) -> I64;
    SlotShortAt = "weir_rt_slot_short_at" (Ptr, I64, I64) -> I64;
    SlotTimed = "weir_rt_slot_timed" (Ptr) -> I64;
    SlotUntilAt = "weir_rt_slot_until_at" (Ptr, I64) -> I64;
    SlotEndAt = "weir_rt_slot_end_at" (Ptr, I64, I64) -> I64;
    SlotCompletion = "weir_rt_slot_completion" (Ptr) -> Void;
    /// Hands a clause's `resume` value to its device perform site, as `slot_take` hands a
    /// completion.
    SlotHand = "weir_rt_slot_hand" (Ptr) -> Void;
    /// A `Bool` completion (`op_park_timeout`'s), and a clause's `resume` of one handed to its
    /// perform site: one truth, where `SlotCompletion` and `SlotHand` move a `WeirResult`.
    SlotCompletionBool = "weir_rt_slot_completion_bool" () -> I8;
    SlotHandBool = "weir_rt_slot_hand_bool" (I8) -> Void;
    /// Before an `op_resolve`: the program's one mention of the resolver of the runtime in Weir,
    /// which a program without it is linked without.
    Resolves = "weir_rt_resolves" () -> Void;
    SysRun = "weir_rt_sys_run" (I64, Ptr, Ptr, I64, Ptr, I64, I64, I64, Ptr) -> Void;
    SysTry = "weir_rt_sys_try" (I64, Ptr, Ptr, I64, Ptr, I64, I64, I64, Ptr) -> I8;
    SysRunIn = "weir_rt_sys_run_in" (Ptr, I64, Ptr, Ptr, I64, Ptr, I64, I64, I64, Ptr) -> I8;
    ParEscape = "weir_rt_par_escape" () -> Void;
    LockAcquire = "weir_rt_lock_acquire" (Ptr) -> Void;
    LockRelease = "weir_rt_lock_release" (Ptr) -> Void;
}

/// An inline helper `llvm.rs` defines in the module, called as a runtime entry point is
/// (`Stmt::IrCall`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrFn {
    /// `RtFn::Comm` through an inlined test of the calling thread's last answer (`llvm.rs`
    /// `COMM_FAST`), which calls it only on a miss.
    Comm,
    /// The frame the last suspension started at (`frame::Direct`), or null when its function
    /// has no direct step: what a drive resumes next without walking down to it.
    Inner,
    /// That frame's direct step function (`frame::Direct`).
    InnerStep,
    /// Calls direct step function `fn` on frame `frame` with cancel flag `cancel`: whether the
    /// chain it continues is still suspended (`frame::Direct`).
    Direct,
}

impl IrFn {
    pub fn name(self) -> &'static str {
        match self {
            IrFn::Comm => "weir.comm",
            IrFn::Inner => "weir.inner",
            IrFn::InnerStep => "weir.inner_step",
            IrFn::Direct => "weir.direct",
        }
    }

    pub fn sig(self) -> (RtTy, &'static [RtTy]) {
        match self {
            IrFn::Comm => RtFn::Comm.sig(),
            IrFn::Inner | IrFn::InnerStep => (RtTy::Ptr, &[]),
            IrFn::Direct => (RtTy::I8, &[RtTy::Ptr, RtTy::Ptr, RtTy::I8]),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Terminator {
    Goto(BlockId),
    Branch {
        cond: Operand,
        then_bb: BlockId,
        else_bb: BlockId,
        hint: BranchHint,
    },
    /// Multi-way branch on an integer discriminant (used for sum types / `match`).
    Switch {
        discr: Operand,
        targets: Vec<(i64, BlockId)>,
        otherwise: BlockId,
    },
    /// Normal return: `unw` is `None` for non-fallible functions, or `Some(ptr)` (`null` on Ok);
    /// `exit_code` is `Some(code)` for `with` body functions (`0` = normal, `1` = unwind, `>= 2` = structured exit).
    /// `val` is `None` on an unwind or a structured exit, which carry no result: the result slot
    /// is then zero, and a result written through `%out` is not written.
    Return {
        exit_code: Option<Operand>,
        unw: Option<Operand>,
        val: Option<Operand>,
    },
    Halt(Operand),
    /// A root `Panic`'s panic with `msg`, at `at`: a static `SourceMap::site` string, or, in
    /// library code, the root `Panic` capability's pointer, which the user's code passed in as
    /// its own site (decision 4441).
    Fatal {
        msg: Operand,
        at: Operand,
    },
    /// A root `Panic`'s failed bounds check, `index` past `len`, at `at` as `Fatal`'s: the halt
    /// names both (decision 4442).
    FatalBounds {
        index: Operand,
        len: Operand,
        at: Operand,
    },
    /// A root `Panic`'s `panic_detail`, at `at` as `Fatal`'s: the halt reads `msg: <detail>`, the
    /// detail the `len` bytes at `ptr`.
    FatalDetail {
        msg: Operand,
        ptr: Operand,
        len: Operand,
        at: Operand,
    },
    Unwind(Operand),
    Unreachable,
    /// Saves the state of a step function and returns `suspended`; the next step of its frame
    /// continues at `resume`.
    Suspend {
        resume: BlockId,
    },
}

#[derive(Clone, Debug)]
pub struct BasicBlock {
    pub stmts: Vec<Stmt>,
    pub term: Terminator,
}

#[derive(Clone, Copy, Debug)]
pub struct MirParam {
    pub local: LocalId,
    pub alias: Alias,
}

#[derive(Clone, Debug)]
pub struct MirFn {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret: MirTy,
    pub shape: FnShape,
    pub inline: Inline,
    pub roles: FnRoles,
    /// The local the lowering made for each step's cancel flag, if any (`frame::lay_out_frames`
    /// makes one for a step function that has none).
    pub cancel: Option<LocalId>,
    /// The CPU features this instance is compiled with (`Feature::bit`s, inclusions taken):
    /// those of the capabilities it was given (systems.md §18.4).
    pub features: u8,
    pub locals: Vec<MirTy>,
    pub blocks: Vec<BasicBlock>,
    /// A suspending function's frame: set by `frame::lay_out_frames`.
    pub step: Option<StepInfo>,
    /// What the checker proved of its values (`Index::fn_claims`): a function lowered from a
    /// declaration, stated at its definition and at each direct call (design decision 94).
    pub claims: Option<Claimed>,
}

/// A function's claims (`check::FnClaims`), its declared parameters from `params[first]` on.
#[derive(Clone, Debug)]
pub struct Claimed {
    pub first: usize,
    pub of: std::sync::Arc<crate::check::FnClaims>,
}

/// The frame of a step function `step(frame, cancel)`: a header (state tag, slot, `Queue` link
/// word, and a task's step function and arena), then the locals live across a suspension (its
/// parameters and address-taken locals included).
#[derive(Clone, Debug)]
pub struct StepInfo {
    /// The frame's struct layout (`{ state, slot, link, … }`).
    pub frame: LayoutId,
    /// Per local, its field in the frame; `None` keeps it in the step's own stack frame.
    pub field_of: Vec<Option<usize>>,
    /// State `i + 1` continues at `resumes[i]`; state 0 starts at `bb0`.
    pub resumes: Vec<BlockId>,
    /// The local the step's cancel flag is stored into on every entry.
    pub cancel: LocalId,
    /// Per resume: its suspension only passes on a suspension of the callee it steps
    /// (`frame::rewrite_calls`), so it leaves the last suspension's frame noted (`IrFn::Inner`).
    pub forwards: Vec<bool>,
    /// Whether the function lies on a chain resumed directly (`frame::Direct`): every other
    /// suspension notes its frame.
    pub notes: bool,
    /// The frame's fields for its direct step, when it has one.
    pub direct: Option<Direct>,
    /// One resume point, every start linked (`StepStart::linked`, first stepped with
    /// `STEP_START`) and no direct step: any other step resumes there, so the frame keeps no
    /// state, and a suspension stores none.
    pub stateless: bool,
}

/// A step frame's fields for its direct step `<name>.direct(frame, cancel) -> i8` (`llvm.rs`):
/// the frame that started it as a call it passes suspensions on for (`StepStart::linked`) and
/// that frame's direct step, and the result it ended with, as its `Stepped` result's fields.
/// A drive resumes the frame its body's last suspension started at through its direct step,
/// not by stepping each frame between: once that frame ends, its result is kept and its state
/// is `DONE`, and its parent's direct step runs, whose step of it returns the result kept; a
/// null parent ends the chain, and the drive steps its body, which steps down to the frame
/// that ended. So a resume of a suspension `n` calls deep costs what the frames that run do,
/// not `n` steps (worklist L15 item 6). Only a chain that may reach a recursion of forwarding
/// calls is resumed so (`frame::lay_out_frames`): one of fixed depth steps faster (decision 10980).
#[derive(Clone, Debug)]
pub struct Direct {
    pub parent: usize,
    pub parent_step: usize,
    /// The fields of the inner result in its order: exit code (a `with` body's), unwind and
    /// value.
    pub result: Vec<usize>,
}

/// The state of a frame whose direct step ended it (`Direct`).
pub const DONE: i32 = -1;

#[derive(Clone, Debug)]
pub enum MainOut {
    Unit,
    Int,
    Fixed(IntTy),
    Float(FloatTy),
    Bool,
    Char,
    Str,
    Tag(String),
    /// Enum outcome (`main_ret`): the label of each tag (`V` for nullary, `V(..)` for payload).
    Enum(Vec<(i64, String)>),
    /// The prelude's `ExitCode { code: u8 }`: the run ends `exit <code>` (W-Root clause 4).
    Exit,
    /// `Array[n1] … Array[nk] T` (R-Array): `dims` holds each level's length and element
    /// stride, outermost first; each `T` prints as `elem` (never an `Enum`, `Exit` or `Array`),
    /// each level between `[` and `]`, as the interpreter shows it.
    Array {
        dims: Vec<(u64, usize)>,
        elem: Box<MainOut>,
    },
}

/// What C `main` starts and prints the result of.
#[derive(Clone, Debug)]
pub struct Main {
    /// What C `main` calls with `main`'s root capabilities: `main`'s instance, or the root
    /// installing a foreign effect's `link` handler around it (`root_entry`).
    pub entry: String,
    pub ret: MirTy,
    pub out: MainOut,
    pub cap_count: usize,
    pub throw_idx: Option<usize>,
    /// Which of `main`'s capabilities is the root `Exit`, whose slot holds the code it raises.
    pub exit_idx: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct MirProgram {
    pub layouts: Layouts,
    pub fns: Vec<MirFn>,
    /// None in a library, whose exports are its roots.
    pub main: Option<Main>,
    pub pars: Vec<ParVerdict>,
    /// Native instances per source item (a `fn`, a handler's clause or `finally`, a type's drop
    /// glue), most first: what `weir build` reports past `INSTANCE_NOTE`.
    pub instances: Vec<InstanceCount>,
    /// The source items the lowered units instantiate: `weir build --manifest`'s reached code.
    pub reached: super::manifest::Reached,
    /// The C symbols linked externs call (W-Link), declared in the module.
    pub foreign: Vec<ForeignDecl>,
    pub statics: Vec<StaticItem>,
    /// The root authority the lowered device ops add up to (systems.md §26.2).
    pub authority: super::confine::Authority,
    /// Every unit lowered from a function or clause, in the order lowered.
    pub origins: Vec<Origin>,
}

/// A source item's native instances: all of them, and the most sharing one choice of type
/// arguments. Only closure literals and handler tuples multiply the second, so it is the count
/// a `dyn` parameter folds into one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceCount {
    pub item: String,
    pub total: usize,
    pub per_types: usize,
}

/// The storage of a `static` item (W-Static).
#[derive(Clone, Debug)]
pub struct StaticItem {
    pub sym: String,
    pub size: usize,
    pub align: usize,
    pub thread: bool,
    pub linkage: StaticLinkage,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StaticLinkage {
    /// The program's alone.
    Internal,
    /// Defined here under its C name.
    Defined,
    /// Defined by C.
    External,
}

/// A C function a linked extern calls: its symbol, result and parameters.
#[derive(Clone, Debug)]
pub struct ForeignDecl {
    /// What its calls name it by, one for each extern.
    pub name: String,
    /// `None` where each call goes to the address its first argument is (`link *p`).
    pub sym: Option<String>,
    pub ret: CPass,
    pub params: Vec<CPass>,
}

/// How a linked extern's argument or result crosses to C (W-Link).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CPass {
    /// As Weir passes it: a scalar, a `Str` or pointer, a view as its address and length.
    Plain(MirTy),
    /// An `Option` of a pointer, this enum layout in Weir: C's pointer, null for `None`.
    Nullable(LayoutId),
}

/// A `par` site and, when its branches stay on one thread, what they could drive from several at
/// once.
#[derive(Clone, Debug)]
pub struct ParVerdict {
    pub span: Span,
    pub blocker: Option<String>,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// rt.c asserts the sizes of a table's state and slot (`_Static_assert`) that
    /// `layout::SLOTS_STATE` and `layout::SLOT_BYTES` state, the blocks the interpreter asks a
    /// table's backing for (R-FrameAlloc clause 1).
    #[test]
    fn slots_storage_layouts_are_rt_cs() {
        let (size, align) = crate::layout::SLOTS_STATE;
        let src = crate::native::RT_C;
        let state = format!("WEIR_SLOTS_STATE = {size}, WEIR_SLOTS_ALIGN = {align}");
        assert!(src.contains(&state), "rt.c lacks `{state}`");
        let state = format!("sizeof(WeirSlotsRt) == {size}");
        assert!(src.contains(&state), "rt.c lacks `{state}`");
        let slot = format!("sizeof(WeirSlot) == {}", crate::layout::SLOT_BYTES);
        assert!(src.contains(&slot), "rt.c lacks `{slot}`");
    }

    /// rt_dev.h states the device's op codes and the two records its ops write as
    /// `syntax::DeviceOp::code`, `StatField` and `AddrField` do (systems.md §27.2, §27.3): each
    /// op's `WEIR_DEV_<NAME> = <code>`, each field's `F(<NAME>, <offset>, <width>)` row in order,
    /// each record's length, the record's full mask and the simulated wall clock's epoch. A field
    /// added in Rust fails to compile here (`stat_row`, `addr_row`) until it is named, and then
    /// fails the comparison until rt_dev.h has its row.
    #[test]
    fn device_records_are_rt_dev_hs() {
        use crate::syntax::{AddrField, DeviceOp, SIM_WALL_EPOCH_NS, STAT_MASK_ALL, StatField};
        let h = crate::native::RT_DEV_H;
        let has = |s: String| assert!(h.contains(&s), "rt_dev.h lacks `{s}`");
        for &op in DeviceOp::ALL {
            let name = op.name().trim_start_matches("op_").to_uppercase();
            has(format!("WEIR_DEV_{name} = {},", op.code()));
        }
        // A field's name in C and the field after it, in offset order.
        fn stat_row(f: StatField) -> (&'static str, Option<StatField>) {
            use StatField as S;
            match f {
                S::Mask => ("MASK", Some(S::Mode)),
                S::Mode => ("MODE", Some(S::Nlink)),
                S::Nlink => ("NLINK", Some(S::Uid)),
                S::Uid => ("UID", Some(S::Gid)),
                S::Gid => ("GID", Some(S::Blksize)),
                S::Blksize => ("BLKSIZE", Some(S::Ino)),
                S::Ino => ("INO", Some(S::Size)),
                S::Size => ("SIZE", Some(S::Blocks)),
                S::Blocks => ("BLOCKS", Some(S::Dev)),
                S::Dev => ("DEV", Some(S::Rdev)),
                S::Rdev => ("RDEV", Some(S::AtimeSec)),
                S::AtimeSec => ("ATIME_SEC", Some(S::AtimeNsec)),
                S::AtimeNsec => ("ATIME_NSEC", Some(S::MtimeSec)),
                S::MtimeSec => ("MTIME_SEC", Some(S::MtimeNsec)),
                S::MtimeNsec => ("MTIME_NSEC", Some(S::CtimeSec)),
                S::CtimeSec => ("CTIME_SEC", Some(S::CtimeNsec)),
                S::CtimeNsec => ("CTIME_NSEC", Some(S::BtimeSec)),
                S::BtimeSec => ("BTIME_SEC", Some(S::BtimeNsec)),
                S::BtimeNsec => ("BTIME_NSEC", None),
            }
        }
        fn addr_row(f: AddrField) -> (&'static str, Option<AddrField>) {
            match f {
                AddrField::Family => ("FAMILY", Some(AddrField::Port)),
                AddrField::Port => ("PORT", Some(AddrField::Ip)),
                AddrField::Ip => ("IP", Some(AddrField::Scope)),
                AddrField::Scope => ("SCOPE", None),
            }
        }
        // The `F(NAME, offset, width)` rows of rt_dev.h's `#define <table>(F)`.
        let c_rows = |table: &str| -> Vec<String> {
            let start = h.find(&format!("#define {table}(F)")).expect("the table");
            (h[start..].lines().skip(1))
                .map_while(|l| l.trim().strip_prefix("F(")?.split_once(')'))
                .map(|(row, _)| row.replace(' ', ""))
                .collect()
        };
        let mut want = Vec::new();
        let mut f = Some(StatField::Mask);
        while let Some(g) = f {
            let ((name, next), (at, w)) = (stat_row(g), g.span());
            want.push(format!("{name},{at},{w}"));
            f = next;
        }
        assert_eq!(c_rows("WEIR_DEV_STAT_FIELDS"), want, "the metadata record");
        let mut want = Vec::new();
        let mut f = Some(AddrField::Family);
        while let Some(g) = f {
            let ((name, next), (at, w)) = (addr_row(g), g.span());
            want.push(format!("{name},{at},{w}"));
            f = next;
        }
        assert_eq!(c_rows("WEIR_DEV_ADDR_FIELDS"), want, "the address record");
        has(format!("#define WEIR_DEV_STAT_LEN {}\n", StatField::LEN));
        has(format!(
            "#define WEIR_DEV_STAT_MASK_ALL {STAT_MASK_ALL:#x}\n"
        ));
        has(format!("#define WEIR_DEV_ADDR_LEN {}\n", AddrField::LEN));
        has(format!(
            "#define WEIR_DEV_ADDR_LEN_V6 {}\n",
            AddrField::LEN_V6
        ));
        has(format!("#define WEIR_DEV_ADDR_IPV4 {}\n", AddrField::IPV4));
        has(format!("#define WEIR_DEV_ADDR_IPV6 {}\n", AddrField::IPV6));
        has(format!(
            "#define WEIR_DEV_SIM_WALL_EPOCH_NS INT64_C({SIM_WALL_EPOCH_NS})\n"
        ));
    }

    /// Every `RtFn` row states its C definition's arity and widths (`rt.c`, `rt_dev.c`): a
    /// mismatch would be an ABI error nothing else sees.
    #[test]
    fn rt_prototypes_match() {
        let src = [crate::native::RT_C, crate::native::RT_DEV_C].concat();
        // Function-pointer typedefs (`typedef void (*WeirGlue)(…)`) are pointers.
        let fn_ptrs: Vec<&str> = (src.lines())
            .filter_map(|l| {
                l.strip_prefix("typedef ")?
                    .split_once("(*")?
                    .1
                    .split_once(')')
            })
            .map(|(name, _)| name)
            .collect();
        // A parameter's (`named`) or a result's C type.
        let width = |decl: &str, named: bool| {
            let words: Vec<&str> = (decl.split_whitespace())
                .filter(|w| *w != "const")
                .collect();
            match &words[..words.len() - usize::from(named)] {
                _ if decl.contains('*') => RtTy::Ptr,
                [t] if fn_ptrs.contains(t) => RtTy::Ptr,
                ["void"] => RtTy::Void,
                ["uint8_t"] => RtTy::I8,
                ["int8_t"] => RtTy::S8,
                ["int" | "int32_t" | "uint32_t"] => RtTy::I32,
                ["int64_t" | "uint64_t" | "size_t"] => RtTy::I64,
                t => panic!("`{decl}`: no width for `{}`", t.join(" ")),
            }
        };
        /// Splits `s` at the commas outside parentheses, up to its unmatched `)`.
        fn split(s: &str) -> Vec<&str> {
            let (mut parts, mut depth, mut from) = (Vec::new(), 0, 0);
            for (i, c) in s.char_indices() {
                match c {
                    '(' => depth += 1,
                    ')' if depth == 0 => {
                        parts.push(&s[from..i]);
                        return parts;
                    }
                    ')' => depth -= 1,
                    ',' if depth == 0 => {
                        parts.push(&s[from..i]);
                        from = i + 1;
                    }
                    _ => {}
                }
            }
            panic!("an unclosed parameter list");
        }
        for &f in RtFn::ALL {
            let name = f.name();
            // The definition: the name after a return type that starts its line.
            let def = (src.match_indices(&format!("{name}("))).find_map(|(i, _)| {
                let ret = &src[src[..i].rfind('\n').map_or(0, |n| n + 1)..i];
                let is_ty = |c: char| c.is_ascii_alphanumeric() || " _*".contains(c);
                (!ret.is_empty() && !ret.starts_with(' ') && ret.chars().all(is_ty))
                    .then(|| (ret, &src[i + name.len() + 1..]))
            });
            let (ret, rest) = def.unwrap_or_else(|| panic!("`{name}` is defined in C"));
            let params = match split(rest)[..] {
                [p] if p.trim() == "void" => Vec::new(),
                ref ps => ps.iter().map(|p| width(p, true).decl()).collect(),
            };
            let (want_ret, want) = f.sig();
            assert_eq!(width(ret, false).ir(), want_ret.ir(), "`{name}`'s result");
            // A parameter's signedness too, which its extension follows (`RtTy::decl`).
            let want: Vec<&str> = (want.iter())
                .map(|t| match t {
                    RtTy::PtrNc => RtTy::Ptr.decl(),
                    t => t.decl(),
                })
                .collect();
            assert_eq!(params, want, "`{name}`'s parameters");
        }
    }
}
