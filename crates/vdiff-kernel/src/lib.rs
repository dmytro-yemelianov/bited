//! Pure admission and (in later slices) job transitions.
#![no_std]
#![forbid(unsafe_code)]
pub mod admission;
pub mod coordinator;
pub mod fuel;
pub mod initialization;
pub mod workspace;
