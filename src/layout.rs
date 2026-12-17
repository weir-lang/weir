//! Layout arithmetic, stated once: the checker's `Index::layout` on Core W types (the `Layout`
//! an allocation hands its `Alloc`, design decision 52) and native code's `mir::Layouts` on MIR
//! types are adapters over it, so the interpreter asks a clause for the bytes native code will
//! write. Sizes and alignments are in bytes, as LLVM lays out `llvm.rs`'s types on a 64-bit
//! target (`layouts_and_field_alignments_are_llvms`).

use crate::syntax::IntTy;

/// The runtime's `WeirArena` (`cur`, `end`, `chunks`, `drops`, and the backing pair's function
/// and environment), 6 words; rt.c asserts it.
pub const ARENA_WORDS: usize = 6;
/// The runtime's `WeirPool` (`slots`, `len` and `cap`, the free-list and registered-list heads,
/// and the backing pair's function and environment), 5 words; rt.c asserts it.
pub const POOL_WORDS: usize = 5;
/// An arena owner's size and alignment.
pub const ARENA: (usize, usize) = (ARENA_WORDS * 8, 8);
/// A pool owner's size and alignment.
pub const POOL: (usize, usize) = (POOL_WORDS * 8, 8);
/// The `Layout { size, align }` of a frame chunk (R-FrameAlloc): every frame the rule names is
/// one block of it, taken by an `alloc` of its `Alloc` and given back by its `free`, in the
/// interpreter and natively alike. Fixed, so a clause sees the same request on both backends
/// whatever the native layout pass makes the frame (decision 773); natively a frame larger or
/// more aligned than it, through a capability other than the root's, is one request of its own
/// layout rounded up to whole chunks (R-FrameAlloc clause 15, *Gap*).
pub const FRAME_CHUNK: (usize, usize) = (2048, 16);

/// The address an allocation of no bytes aligned to `align` answers from the root or an arena
/// (rt.c `ZERO_BLOCK`): `max(align, 16)`, below `vm.mmap_min_addr`, so it is no block and needs
/// no free; the interpreter puts a root block's base there too (decisions 3871, 14224).
pub const fn zero_block(align: usize) -> usize {
    if align > 16 { align } else { 16 }
}

/// A field of a runtime-owned record: a word, typed as native code types it.
#[derive(Clone, Copy, Debug)]
pub enum Word {
    Ptr,
    Int,
    Usize,
}

/// A runtime-owned record's fields, every one a word: native code lays out a struct of them,
/// the checker their size and alignment (`words`).
pub type Record = [(&'static str, Word)];

/// A closure value: its function and its environment.
pub const CLOSURE: [(&str, Word); 2] = [("fn", Word::Ptr), ("env", Word::Ptr)];
/// A storage block `Mem[r]`: its address and its size (decision 668).
pub const MEM: [(&str, Word); 2] = [("ptr", Word::Ptr), ("size", Word::Usize)];
/// A view, an unsized `&Slice T`: its address, then its length.
pub const VIEW: [(&str, Word); 2] = [("ptr", Word::Ptr), ("len", Word::Usize)];
/// A `Queue`: its list's head and tail.
pub const QUEUE: [(&str, Word); 2] = [("head", Word::Ptr), ("tail", Word::Ptr)];
/// A `Slots` table, rt.c's `WeirSlots`: its runtime state (`SLOTS_STATE`, taken at
/// `slots[c]()`) and the backing pair the state, the slot array and its tasks' frame chunks come
/// from (R-FrameAlloc clause 1; a null function: the root `Alloc`).
pub const SLOTS: [(&str, Word); 3] = [
    ("rt", Word::Ptr),
    ("backing", Word::Ptr),
    ("env", Word::Ptr),
];
/// The `Layout` of a `Slots` table's runtime state, rt.c's `WeirSlotsRt` (rt.c asserts it): one
/// block through the table's backing, taken at `slots[c]()` and given back at `slot_drop`
/// (R-FrameAlloc clause 1), in the interpreter and natively alike.
pub const SLOTS_STATE: (usize, usize) = (9016, 8);
/// One slot of a table's slot array, rt.c's `WeirSlot` (rt.c asserts it).
pub const SLOT_BYTES: usize = 160;

/// The chunk of a table's slot array holding slot `i`: chunk 0 holds slots 0 to 7, chunk
/// `c > 0` the `8 << (c - 1)` slots from index `8 << (c - 1)` on, so slots never move.
pub const fn slot_chunk_of(i: usize) -> usize {
    if i < 8 {
        0
    } else {
        (usize::BITS - (i >> 3).leading_zeros()) as usize
    }
}

/// The index of the first slot of chunk `c` of a table's slot array.
pub const fn slot_chunk_base(c: usize) -> usize {
    if c == 0 { 0 } else { 8 << (c - 1) }
}

/// The `Layout` of chunk `c` of a table's slot array (rt.c's `slot_grow`): one block through the
/// table's backing, taken by the `slot_new` whose slot is its first and given back at
/// `slot_drop`. A freed slot is reused before the array grows, so the table holds as many chunks
/// as its peak of slots in use needs (R-FrameAlloc clause 1).
pub const fn slot_chunk(c: usize) -> (usize, usize) {
    let n = if c == 0 { 8 } else { slot_chunk_base(c) };
    (n * SLOT_BYTES, 8)
}

/// A `Waker`: its slot and generation.
pub const WAKER: [(&str, Word); 2] = [("slot", Word::Int), ("gen", Word::Int)];

/// A record's size and alignment.
pub const fn words(fields: &Record) -> (usize, usize) {
    (8 * fields.len(), 8)
}

/// The position of field `name` in `fields`, for index constants evaluated at compile time.
pub const fn field_index<T>(fields: &[(&str, T)], name: &str) -> usize {
    let mut i = 0;
    'fields: while i < fields.len() {
        let (a, b) = (fields[i].0.as_bytes(), name.as_bytes());
        i += 1;
        if a.len() != b.len() {
            continue;
        }
        let mut j = 0;
        while j < a.len() {
            if a[j] != b[j] {
                continue 'fields;
            }
            j += 1;
        }
        return i - 1;
    }
    panic!("no such field")
}

/// C's struct layout over fields of `(size, align)`, passing each field's offset to `at`: the
/// natural size and alignment, before any declared `align(N)` (`raise_align`). An empty struct
/// is one byte (`llvm.rs` gives it one `i8`).
pub fn struct_layout(
    fields: impl IntoIterator<Item = (usize, usize)>,
    mut at: impl FnMut(usize),
) -> (usize, usize) {
    let (mut size, mut align, mut empty) = (0usize, 1, true);
    for (s, a) in fields {
        size = size.next_multiple_of(a);
        at(size);
        size += s;
        align = align.max(a);
        empty = false;
    }
    if empty {
        return (1, 1);
    }
    (size.next_multiple_of(align), align)
}

/// `(size, align)` raised by a declaration's `align(N)` to at least `floor` (systems.md §19.1):
/// the alignment is the larger of the two and the size rounded up to it.
pub fn raise_align((size, align): (usize, usize), floor: usize) -> (usize, usize) {
    let align = align.max(floor);
    (size.next_multiple_of(align), align)
}

/// The unsigned integer an enum's tag is stored as, at the enum's offset 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TagInt {
    U8,
    U16,
    U32,
}

impl TagInt {
    /// Its size, which is its alignment.
    pub const fn bytes(self) -> usize {
        match self {
            TagInt::U8 => 1,
            TagInt::U16 => 2,
            TagInt::U32 => 4,
        }
    }

    pub const fn int_ty(self) -> IntTy {
        match self {
            TagInt::U8 => IntTy::U8,
            TagInt::U16 => IntTy::U16,
            TagInt::U32 => IntTy::U32,
        }
    }
}

/// A stored tag: variant `i`'s value is `i`, so a tag read holds one of `0..variants`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StoredTag {
    pub int: TagInt,
    pub variants: u32,
}

/// How an enum's value says which variant it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Tag {
    /// One variant or none: nothing is stored, and the variant is known.
    Implied,
    /// The smallest unsigned integer that numbers two or more variants.
    Stored(StoredTag),
    /// Two variants, one field-less, at position `null`, and one holding only a pointer no value
    /// holds null (`Field::NonNull`): the pointer is the whole value, null for the field-less
    /// variant [from Rust's null pointer optimisation]. The tag read is whether it is null.
    Null { null: u32 },
}

impl Tag {
    /// The tag of an enum of `variants` variants none of which is a null niche.
    pub fn numbering(variants: usize) -> Tag {
        let int = match variants {
            0 | 1 => return Tag::Implied,
            2..=0x100 => TagInt::U8,
            0x101..=0x1_0000 => TagInt::U16,
            _ => TagInt::U32,
        };
        let variants = u32::try_from(variants).expect("an enum's variants fit a `u32` tag");
        Tag::Stored(StoredTag { int, variants })
    }

    /// The bytes it takes at the enum's start.
    pub const fn bytes(self) -> usize {
        match self {
            Tag::Implied | Tag::Null { .. } => 0,
            Tag::Stored(s) => s.int.bytes(),
        }
    }

    /// What reading the tag of variant `v` (its position) gives: `v`, or for a null niche 1 for
    /// the field-less variant (the pointer is null) and 0 for the other.
    pub fn value(self, v: u32) -> u32 {
        match self {
            Tag::Implied | Tag::Stored(_) => v,
            Tag::Null { null } => u32::from(v == null),
        }
    }
}

/// A variant's field as `enum_layout` lays it out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    /// A value of `(size, align)`.
    Plain(usize, usize),
    /// A pointer no value holds null, a word (`Index::never_null`: a borrow that is no view, a
    /// `Box`).
    NonNull,
}

impl Field {
    pub const fn size_align(self) -> (usize, usize) {
        match self {
            Field::Plain(size, align) => (size, align),
            Field::NonNull => (8, 8),
        }
    }
}

/// An enum's natural layout (`enum_layout`), before any declared `align(N)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnumLayout {
    pub tag: Tag,
    /// Where the payload area starts: the tag's end rounded up to `payload_align`.
    pub payload_offset: usize,
    /// The most aligned field's alignment of any variant, 1 when no variant has a field.
    pub payload_align: usize,
    pub size: usize,
    pub align: usize,
}

impl EnumLayout {
    pub const fn size_align(self) -> (usize, usize) {
        (self.size, self.align)
    }
}

/// An enum's variants laid out as Rust lays a `repr(C, u8)` enum [from the Rust Reference,
/// `layout.repr.primitive-c`: the tag, then a union of the variants' fields as C structs], with
/// the tag the smallest unsigned integer numbering the variants (`Tag::numbering`), none stored
/// for one variant or none, which Rust's default representation also elides, and none for a
/// field-less variant beside one holding only a never-null pointer (`Tag::Null`). Each
/// variant's fields from offset 0 of the payload area, each at a multiple of its alignment; the
/// payload area after the tag at a multiple of the most aligned field of any variant; the enum
/// aligned to that field or the tag, and its size a multiple of that, at least one byte (an
/// empty struct's, `struct_layout`). `variants` gives each variant's fields; `at(variant,
/// offset)` takes each field's offset within the payload area. A declared `align(N)` then
/// raises the enum as if it were wrapped (`raise_align`), its payload where this puts it.
pub fn enum_layout<F: IntoIterator<Item = Field>>(
    variants: impl IntoIterator<Item = F>,
    mut at: impl FnMut(usize, usize),
) -> EnumLayout {
    let (mut count, mut bytes, mut payload_align) = (0, 0, 1);
    let (mut fieldless, mut pointer) = (None, false);
    for (v, fields) in variants.into_iter().enumerate() {
        count += 1;
        let (mut off, mut n, mut lone) = (0usize, 0, false);
        for f in fields {
            let (s, a) = f.size_align();
            off = off.next_multiple_of(a);
            at(v, off);
            off += s;
            payload_align = payload_align.max(a);
            n += 1;
            lone = f == Field::NonNull;
        }
        bytes = bytes.max(off);
        match n {
            0 => fieldless = fieldless.or(Some(v)),
            1 => pointer |= lone,
            _ => {}
        }
    }
    let tag = match fieldless {
        Some(v) if count == 2 && pointer => Tag::Null {
            null: u32::try_from(v).expect("one of two variants"),
        },
        _ => Tag::numbering(count),
    };
    let payload_offset = tag.bytes().next_multiple_of(payload_align);
    let align = tag.bytes().max(payload_align);
    EnumLayout {
        tag,
        payload_offset,
        payload_align,
        size: (payload_offset + bytes).max(1).next_multiple_of(align),
        align,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lay(variants: &[&[Field]]) -> EnumLayout {
        enum_layout(variants.iter().map(|v| v.iter().copied()), |_, _| ())
    }

    const WORD: Field = Field::Plain(8, 8);

    /// The runtime's `WeirResult` (rt.c) is a `Result` of a word or `Unit` and an `Int`: a `u8`
    /// tag, the payload word at 8, 16 bytes.
    #[test]
    fn a_word_result_is_the_runtimes() {
        for ok in [WORD, Field::Plain(1, 1)] {
            let l = lay(&[&[ok], &[WORD]]);
            let tag = StoredTag {
                int: TagInt::U8,
                variants: 2,
            };
            assert_eq!(
                (l.tag, l.payload_offset, l.size_align()),
                (Tag::Stored(tag), 8, (16, 8))
            );
        }
    }

    /// One variant stores no tag and none is one byte, as an empty struct; past 256 variants
    /// the tag is a `u16`, past 65536 a `u32`.
    #[test]
    fn tags_take_what_numbers_the_variants() {
        assert_eq!(lay(&[]).size_align(), (1, 1));
        assert_eq!(lay(&[&[]]).size_align(), (1, 1));
        let pair = lay(&[&[WORD, WORD]]);
        assert_eq!(
            (pair.tag, pair.payload_offset, pair.size_align()),
            (Tag::Implied, 0, (16, 8))
        );
        for (n, int) in [(256, TagInt::U8), (257, TagInt::U16), (65537, TagInt::U32)] {
            let l = enum_layout((0..n).map(|_| [Field::Plain(1, 1)]), |_, _| ());
            let Tag::Stored(s) = l.tag else {
                panic!("{n} variants store a tag")
            };
            assert_eq!(
                (s.int, l.payload_offset),
                (int, int.bytes()),
                "{n} variants"
            );
        }
    }

    /// A field-less variant beside one holding only a never-null pointer is that pointer, null
    /// for the field-less one, in either order; a second field, a third variant or a pointer
    /// that may be null keeps a tag.
    #[test]
    fn null_is_the_fieldless_variant_of_a_lone_pointer() {
        let (ptr, none): (&[Field], &[Field]) = (&[Field::NonNull], &[]);
        for (vs, null) in [([ptr, none], 1), ([none, ptr], 0)] {
            let l = lay(&vs);
            assert_eq!((l.tag, l.size_align()), (Tag::Null { null }, (8, 8)));
            assert_eq!((l.tag.value(null), l.tag.value(1 - null)), (1, 0));
        }
        for vs in [
            &[ptr, none, none][..],
            &[&[Field::NonNull, Field::Plain(1, 1)], none],
            &[&[WORD], none],
            &[ptr, &[Field::Plain(1, 1)]],
        ] {
            assert!(matches!(lay(vs).tag, Tag::Stored(_)), "{vs:?}");
        }
    }
}
