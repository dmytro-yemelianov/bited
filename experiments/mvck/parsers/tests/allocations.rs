//! Allocation observation for composed parsers, including failure and rollback.
use bited::{Cursor, DecodePolicy};
use bited_mvck_parsers::{read_frame, read_record};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

struct CountingAllocator;
thread_local! {
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
    static COUNT: Cell<usize> = const { Cell::new(0) };
}
fn record() {
    ACTIVE.with(|active| {
        if active.get() {
            COUNT.with(|count| count.set(count.get() + 1));
        }
    });
}
// The library forbids unsafe code. Only this test delegates to the system allocator.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record();
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record();
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record();
        unsafe { System.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}
#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

#[test]
fn parsers_allocate_zero_times() {
    COUNT.with(|count| count.set(0));
    ACTIVE.with(|active| active.set(true));
    for input in [
        &[][..],
        &[0][..],
        &[7, 2, 10, 20, 99][..],
        &[128, 0][..],
        &[255; 10][..],
    ] {
        for policy in [DecodePolicy::Canonical, DecodePolicy::BoundedNonCanonical] {
            for limit in [0, 2, u64::MAX] {
                let mut cursor = Cursor::new(black_box(input));
                let _ = black_box(read_frame(&mut cursor, black_box(limit), black_box(policy)));
                let _ = black_box(read_record(
                    &mut cursor,
                    black_box(limit),
                    black_box(policy),
                ));
            }
        }
    }
    ACTIVE.with(|active| active.set(false));
    assert_eq!(COUNT.with(Cell::get), 0);
}
