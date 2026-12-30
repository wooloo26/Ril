//! Bitflag mask of runtime subsystems required by a compiled MIR program.
//!
//! Shared across all codegen backends (`lang-cgen-c`, `lang-cgen-js`, `lang-cgen-py`) so each
//! backend slices its embedded runtime down to the exact feature set exercised by the program.
//! `lang-abi` is `#![no_std]`, so this module uses zero `std` types.

use core::ops::{BitOr, BitOrAssign};

/// Bitmask of optional runtime subsystems used by a lowered MIR program.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RuntimeFeatures(u32);

impl RuntimeFeatures {
    /// Core runtime always emitted (tagged values, arithmetic, control flow, panic, init/finish).
    pub const CORE: Self = Self(0);
    /// String and byte manipulation helpers (`Str::*`, `Bytes::*`, UTF-8 encode/decode).
    pub const STR_BYTES: Self = Self(1 << 0);
    /// Array, record, tuple, map, sum-tag, indexing, slicing, and clone helpers.
    pub const COLLECTIONS: Self = Self(1 << 1);
    /// Copy-on-write `derive` draft machinery (`DraftBegin`/`Read`/`Commit`/`Abort`).
    pub const DERIVE: Self = Self(1 << 2);
    /// One-shot delimited continuations (`ctl`, `WithCtl*`, `PerformCtl*`, `ResumeCtl`, `AbortCtl`).
    pub const CTL: Self = Self(1 << 3);
    /// Manual zero-GC `Sys::Buffer` allocations and word/element operations.
    pub const SYS_BUF: Self = Self(1 << 4);
    /// Lexical chunked bump arenas (`Sys::Arena::{fixed, frame, scoped, current, in_region}`).
    pub const ARENA: Self = Self(1 << 5);
    /// Standard I/O (`print`, `eprint`, `read_stdin_*`).
    pub const STDIO: Self = Self(1 << 6);
    /// Host OS primitives (`Env::*`, `Fs::*`, `Process::*`, `Sys::fd_*`, `Sys::exit_immediate`).
    pub const OS_HOST: Self = Self(1 << 7);
    /// Host wall/monotonic clocks and sleep (`Time::*`).
    pub const TIME: Self = Self(1 << 8);
    /// TCP/UDP/DNS host networking (`Net::*`).
    pub const NET: Self = Self(1 << 9);
    /// Hardware atomic operations and fences (`Sys::Atomic*`, `SyncFence`).
    pub const ATOMICS: Self = Self(1 << 10);
    /// Fork-join data parallelism and synchronization (`Par::*`, `Mutex`, `Chan`, `SharedCell`).
    pub const PAR_SYNC: Self = Self(1 << 11);
    /// Structured M:N fiber concurrency and deterministic simulation scheduler (`Task::*`).
    pub const CONC: Self = Self(1 << 12);
    /// Zero-copy asynchronous I/O (`Aio::*`).
    pub const AIO: Self = Self(1 << 13);
    /// Transcendental/rounding float math, float/int parsing, and radix formatting.
    pub const MATH_FMT: Self = Self(1 << 14);
    /// Foreign function marshaling, exports, and handle tables (`decl`, `export`, `Ffi::*`).
    pub const FFI: Self = Self(1 << 15);
    /// Browser DevTools custom formatter (`devtools.js`).
    pub const DEVTOOLS: Self = Self(1 << 16);
    /// Asynchronous event-loop trampoline (`asyncio` / `_run_async` in Python).
    pub const ASYNC: Self = Self(1 << 17);
    /// Controlled `.bss` static critical sections and IRQ ring buffers (`Sys::Static`).
    pub const STATIC_IRQ: Self = Self(1 << 18);

    /// Every individual non-core feature bit together with its canonical `@ril-section` name.
    pub const ALL_NAMED: &'static [(&'static str, Self)] = &[
        ("STR_BYTES", Self::STR_BYTES),
        ("COLLECTIONS", Self::COLLECTIONS),
        ("DERIVE", Self::DERIVE),
        ("CTL", Self::CTL),
        ("SYS_BUF", Self::SYS_BUF),
        ("ARENA", Self::ARENA),
        ("STDIO", Self::STDIO),
        ("OS_HOST", Self::OS_HOST),
        ("TIME", Self::TIME),
        ("NET", Self::NET),
        ("ATOMICS", Self::ATOMICS),
        ("PAR_SYNC", Self::PAR_SYNC),
        ("CONC", Self::CONC),
        ("AIO", Self::AIO),
        ("MATH_FMT", Self::MATH_FMT),
        ("FFI", Self::FFI),
        ("DEVTOOLS", Self::DEVTOOLS),
        ("ASYNC", Self::ASYNC),
        ("STATIC_IRQ", Self::STATIC_IRQ),
    ];

    /// Bitmask with every defined feature bit set.
    pub const ALL: Self = Self((1 << 19) - 1);

    /// Returns the raw underlying bitmask.
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Returns `true` when all bits in `other` are set in `self`.
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Returns `true` when at least one bit in `other` is set in `self`.
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Returns the union of `self` and `other`.
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Parses a canonical `@ril-section` feature name.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "CORE" => Some(Self::CORE),
            "STR_BYTES" => Some(Self::STR_BYTES),
            "COLLECTIONS" => Some(Self::COLLECTIONS),
            "DERIVE" => Some(Self::DERIVE),
            "CTL" => Some(Self::CTL),
            "SYS_BUF" => Some(Self::SYS_BUF),
            "ARENA" => Some(Self::ARENA),
            "STDIO" => Some(Self::STDIO),
            "OS_HOST" => Some(Self::OS_HOST),
            "TIME" => Some(Self::TIME),
            "NET" => Some(Self::NET),
            "ATOMICS" => Some(Self::ATOMICS),
            "PAR_SYNC" => Some(Self::PAR_SYNC),
            "CONC" => Some(Self::CONC),
            "AIO" => Some(Self::AIO),
            "MATH_FMT" => Some(Self::MATH_FMT),
            "FFI" => Some(Self::FFI),
            "DEVTOOLS" => Some(Self::DEVTOOLS),
            "ASYNC" => Some(Self::ASYNC),
            "STATIC_IRQ" => Some(Self::STATIC_IRQ),
            _ => None,
        }
    }

    /// Computes the transitive dependency closure across runtime feature sections.
    ///
    /// - `AIO` uses `Sys::Buffer` cleanup (`ril_sys_buf_free`) and host fd I/O headers (`OS_HOST`).
    /// - `CONC` requires the async driver (`ASYNC`) and clock/timer state (`TIME`).
    /// - `DERIVE` wraps mutable collection operations (`COLLECTIONS`).
    pub const fn close_deps(self) -> Self {
        let mut out = self.0;
        if (out & Self::AIO.0) != 0 {
            out |= Self::SYS_BUF.0 | Self::OS_HOST.0;
        }
        if (out & Self::CONC.0) != 0 {
            out |= Self::ASYNC.0 | Self::TIME.0;
        }
        if (out & Self::DERIVE.0) != 0 {
            out |= Self::COLLECTIONS.0;
        }
        Self(out)
    }
}

impl BitOr for RuntimeFeatures {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for RuntimeFeatures {
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn feature_names_roundtrip_and_cover_all_bits() {
        let mut combined = RuntimeFeatures::CORE;
        for &(name, bit) in RuntimeFeatures::ALL_NAMED {
            assert_eq!(RuntimeFeatures::from_name(name), Some(bit));
            assert_eq!(bit.bits().count_ones(), 1, "feature {name} must be 1 bit");
            assert!(
                !combined.intersects(bit),
                "duplicate bit for feature {name}"
            );
            combined |= bit;
        }
        assert_eq!(combined, RuntimeFeatures::ALL);
        assert_eq!(
            RuntimeFeatures::from_name("CORE"),
            Some(RuntimeFeatures::CORE)
        );
        assert_eq!(RuntimeFeatures::from_name("UNKNOWN"), None);
    }

    #[test]
    fn close_deps_is_idempotent_and_satisfies_edges() {
        assert_eq!(
            RuntimeFeatures::AIO.close_deps(),
            RuntimeFeatures::AIO | RuntimeFeatures::SYS_BUF | RuntimeFeatures::OS_HOST
        );
        assert_eq!(
            RuntimeFeatures::CONC.close_deps(),
            RuntimeFeatures::CONC | RuntimeFeatures::ASYNC | RuntimeFeatures::TIME
        );
        assert_eq!(
            RuntimeFeatures::DERIVE.close_deps(),
            RuntimeFeatures::DERIVE | RuntimeFeatures::COLLECTIONS
        );
        for &(_, bit) in RuntimeFeatures::ALL_NAMED {
            let closed = bit.close_deps();
            assert_eq!(closed.close_deps(), closed);
        }
    }
}
