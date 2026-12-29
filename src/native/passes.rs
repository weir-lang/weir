//! The closing passes lowering runs over the MIR it made (docs/architecture.md's steps 6, 6b
//! and 6c), in this order, before handing the program on (`lower::lower`'s end; the rewrite
//! of byte arguments into locals, which runs before them, is `lower`'s own): the frame pass,
//! which makes the functions that may suspend step functions over explicit frames and lays
//! those frames out (`frame`); the unwind shapes, which fold the checks of unwinds no call can
//! return and make plain the functions that never unwind (`unwind`); and the shared exits,
//! which give exits running the same code one copy (`tails`).
//!
//! An optimised build's MIR then has its loops made ready for LLVM (`loops`), once the calls
//! that are always inlined are settled (`emit_llvm`).

pub mod frame;
pub mod loops;
pub mod tails;
pub mod unwind;
