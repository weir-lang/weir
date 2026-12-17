//! What the declarations a buffer reaches say, read off lossless trees without the check, so a
//! buffer with syntax errors or in mid-edit still has it: the files it reaches (`units`: those
//! its analysis loaded, its package's and dependencies' modules, `modules`, and std's), what a
//! declaration says (`decl`), and the types they give its expressions (`typing`). Completion and
//! hover read it, inlay hints and signature help read `decl`, `Published` keeps `modules`'
//! listings; nothing here reads a request, a cache or the protocol.

pub(super) mod decl;
pub(super) mod modules;
pub(super) mod names;
pub(super) mod scope;
pub(super) mod ty;
pub(super) mod typing;
pub(super) mod units;
