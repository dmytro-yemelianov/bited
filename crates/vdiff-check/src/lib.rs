#![no_std]
#![forbid(unsafe_code)]
pub mod apply;
pub mod dp;
pub mod encoding;
pub mod normalize;
pub mod plan;
pub mod vdp1;
pub use apply::apply;
pub use dp::{cells, diff};
pub use normalize::normalize;
