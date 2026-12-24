//! Name resolution, type checking and typed HIR for pikoc.

pub mod early;
pub mod escape;
pub mod exhaust;
pub mod expansive;
pub mod format;
pub mod hir;
pub mod regex;
pub mod resolve;
mod shared;
pub mod throws;
pub mod ty;
pub mod typeck;
pub mod unassigned;
mod unicode_names;

pub use resolve::{Import, Modules, resolve, resolve_modules};
pub use ty::{FloatTy, IntTy, LitVal, Ty};
pub use typeck::{FnSig, Types, check};
