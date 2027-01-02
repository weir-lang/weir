//! One check per unit and the rounds over them: the declarations check (`declarations`, `consts`,
//! `finite`), each body's check (`bodies`), declared interfaces (`declared`), the memo (`memo`)
//! and the driver that runs rounds to a fixpoint (`driver`), its checks run ahead on worker
//! threads (`workers`). Above the walk, below what publishes.

use super::*;

pub(super) mod bodies;
pub(super) mod consts;
pub(crate) mod ctypes;
pub(super) mod declarations;
pub(super) mod declared;
pub(super) mod driver;
pub(super) mod finite;
pub(crate) mod handles;
pub(super) mod memo;
pub(super) mod workers;
