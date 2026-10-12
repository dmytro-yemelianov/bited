#![no_std]
#![forbid(unsafe_code)]
pub mod dp;
pub mod sliced;
pub use dp::{cells, diff};
