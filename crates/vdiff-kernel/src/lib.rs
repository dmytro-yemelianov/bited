//! Pure admission and (in later slices) job transitions.
#![no_std]
#![forbid(unsafe_code)]
pub mod admission;
pub mod cleanup;
pub mod cleanup_cells;
pub mod coordinator;
pub mod digest;
pub mod fuel;
pub mod initialization;
pub mod lifecycle;
pub mod workspace;
