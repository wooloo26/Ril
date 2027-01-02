#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
};

const COMPILER_CRATES: &[&str] = &[
    "lang-abi",
    "lang-session",
    "lang-source",
    "lang-syntax",
    "lang-hir",
    "lang-solver",
    "lang-ty",
    "lang-access",
    "lang-mir",
    "lang-cgen-native",
    "lang-rt",
    "lang-rt-core",
    "lang-driver",
];

struct DualFnv {
    h1: u64,
    h2: u64,
    len: u64,
}

impl DualFnv {
    fn new() -> Self {
        Self {
            h1: 0xcbf2_9ce4_8422_2325,
            h2: 0x1000_0000_01b3_a5c7,
            len: 0,
        }
    }

    fn update(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.h1 ^= u64::from(b);
            self.h1 = self.h1.wrapping_mul(0x0000_0100_0000_01b3);
            self.h2 = self.h2.wrapping_mul(0x9e37_79b1_85eb_ca87);
            self.h2 ^= u64::from(b).wrapping_add(0x517c_c1b7_2722_0a95);
            self.len = self.len.wrapping_add(1);
        }
    }

    fn finish_hex(self) -> String {
        format!("{:016x}{:016x}{:08x}", self.h1, self.h2, self.len)
    }
}

fn hash_dir(
    root: &Path,
    dir: &Path,
    hasher: &mut DualFnv,
) -> Result<(), Box<dyn std::error::Error>> {
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .map(|entry| entry.path())
        .collect();
    entries.sort();

    for path in entries {
        if path.is_dir() {
            hash_dir(root, &path, hasher)?;
            continue;
        }
        if path.extension().and_then(std::ffi::OsStr::to_str) != Some("rs") {
            continue;
        }
        println!("cargo:rerun-if-changed={}", path.display());
        let rel = path.strip_prefix(root)?;
        hasher.update(rel.to_string_lossy().replace('\\', "/").as_bytes());
        hasher.update(&[0]);
        hasher.update(&fs::read(&path)?);
        hasher.update(&[0]);
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let crates_dir = manifest_dir
        .parent()
        .ok_or("missing parent crates directory")?;
    let mut hasher = DualFnv::new();
    hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
    hasher.update(&[0]);

    for &krate in COMPILER_CRATES {
        let crate_dir = crates_dir.join(krate);
        let cargo_toml = crate_dir.join("Cargo.toml");
        if cargo_toml.is_file() {
            println!("cargo:rerun-if-changed={}", cargo_toml.display());
            hasher.update(krate.as_bytes());
            hasher.update(b"/Cargo.toml\0");
            hasher.update(&fs::read(&cargo_toml)?);
            hasher.update(&[0]);
        }
        let src_dir = crate_dir.join("src");
        if src_dir.is_dir() {
            hash_dir(crates_dir, &src_dir, &mut hasher)?;
        }
    }

    println!(
        "cargo:rustc-env=RIL_FMT_COMPILER_FINGERPRINT={}",
        hasher.finish_hex()
    );
    Ok(())
}
