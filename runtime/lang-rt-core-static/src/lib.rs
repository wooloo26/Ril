#![cfg_attr(unix, no_std)]

pub use lang_rt_core_impl::*;

#[cfg(unix)]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    lang_rt_core_impl::os_abort()
}

#[cfg(unix)]
#[unsafe(no_mangle)]
pub extern "C" fn rust_eh_personality() {}
