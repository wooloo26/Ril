use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use clap::{Args, Subcommand};
use lang_driver::{
    NativeLinkOptions, build_target_rt, check_target_rt, find_manifest_for, host_target_triple,
};

use crate::common::display;

const TARGET_AFTER_LONG_HELP: &str = "\
Native cross-compilation (`--triple T`):
  Pass `--triple T` for a 64-bit native target. In environment variable names, replace
  hyphens in `T` with underscores (e.g. `CC_aarch64_unknown_linux_gnu`).

  Tool search order:
    Linker    CLI `--linker`, `[target.native].linker`, `CC_T`, target GCC, Clang with
              sysroot, `zig cc`, target Clang. No host-linker fallback.
    Archiver  `AR_T`, target `ar`, `llvm-ar`, `zig ar`, then host `ar` on Linux for
              supported ELF targets.
    Runtime   `RIL_RUNTIME_CORE_ARCHIVE` or `RIL_RUNTIME_ARCHIVE`, `--rt-dir` or manifest,
              `RIL_RT_DIR`, `<T>/` and `../lib/ril/rt/<T>/` beside `ril`, then Cargo cache
              or build.

Examples:
  ril target check-rt --triple aarch64-unknown-linux-gnu
  ril target build-rt --triple aarch64-unknown-linux-gnu --out-dir dist/rt";

#[derive(Args)]
#[command(after_long_help = TARGET_AFTER_LONG_HELP)]
pub(crate) struct TargetArgs {
    #[command(subcommand)]
    pub(crate) command: TargetCommand,
}

#[derive(Subcommand)]
pub(crate) enum TargetCommand {
    /// Inspect runtime archives, linker, and archiver availability for a native target triple.
    CheckRt(CheckRtArgs),
    /// Build and cache native runtime static archives (`liblrt.a` and `liblrt_core.a`).
    BuildRt(BuildRtArgs),
}

#[derive(Args)]
pub(crate) struct CheckRtArgs {
    /// 64-bit target triple (defaults to host or `[target.native].triple`)
    #[arg(long, value_name = "TRIPLE")]
    pub(crate) triple: Option<String>,
    /// Override target linker command
    #[arg(long, value_name = "LINKER")]
    pub(crate) linker: Option<String>,
    /// Target sysroot directory
    #[arg(long, value_name = "DIR")]
    pub(crate) sysroot: Option<PathBuf>,
    /// Directory containing prebuilt runtime archives
    #[arg(long, value_name = "DIR")]
    pub(crate) rt_dir: Option<PathBuf>,
    /// Check only the GC-free core runtime (`liblrt_core.a`)
    #[arg(long)]
    pub(crate) core_only: bool,
}

#[derive(Args)]
pub(crate) struct BuildRtArgs {
    /// 64-bit target triple (defaults to host or `[target.native].triple`)
    #[arg(long, value_name = "TRIPLE")]
    pub(crate) triple: Option<String>,
    /// Build only the GC-free core runtime (`liblrt_core.a`)
    #[arg(long)]
    pub(crate) core_only: bool,
    /// Directory where built static archive(s) are copied
    #[arg(long, value_name = "DIR")]
    pub(crate) out_dir: Option<PathBuf>,
    /// Override target linker command
    #[arg(long, value_name = "LINKER")]
    pub(crate) linker: Option<String>,
    /// Target sysroot directory
    #[arg(long, value_name = "DIR")]
    pub(crate) sysroot: Option<PathBuf>,
}

fn resolve_rel(manifest_dir: Option<&Path>, raw: Option<PathBuf>) -> Option<PathBuf> {
    raw.map(|p| {
        if p.is_absolute() {
            p
        } else if let Some(dir) = manifest_dir {
            dir.join(p)
        } else {
            p
        }
    })
}

fn format_tool(tool: &(String, Vec<String>)) -> String {
    if tool.1.is_empty() {
        tool.0.clone()
    } else {
        format!("{} {}", tool.0, tool.1.join(" "))
    }
}

pub(crate) fn run(args: TargetArgs) -> Result<ExitCode, String> {
    match args.command {
        TargetCommand::CheckRt(cmd) => run_check_rt(cmd),
        TargetCommand::BuildRt(cmd) => run_build_rt(cmd),
    }
}

fn run_check_rt(args: CheckRtArgs) -> Result<ExitCode, String> {
    let cwd = Path::new(".");
    let manifest_info = find_manifest_for(cwd);
    let manifest_dir = manifest_info.as_ref().map(|(d, _)| d.as_path());
    let native_cfg = manifest_info
        .as_ref()
        .and_then(|(_, m)| m.native_target.as_ref());

    let triple = args
        .triple
        .or_else(|| native_cfg.and_then(|c| c.triple.clone()));
    let linker = args
        .linker
        .or_else(|| native_cfg.and_then(|c| c.linker.clone()));
    let sysroot = args
        .sysroot
        .or_else(|| resolve_rel(manifest_dir, native_cfg.and_then(|c| c.sysroot.clone())));
    let rt_dir = args
        .rt_dir
        .or_else(|| resolve_rel(manifest_dir, native_cfg.and_then(|c| c.rt_dir.clone())));
    let ldflags = native_cfg.map_or(&[][..], |c| c.ldflags.as_slice());

    let opts = NativeLinkOptions {
        linker: linker.as_deref(),
        sysroot: sysroot.as_deref(),
        rt_dir: rt_dir.as_deref(),
        ldflags,
    };
    let status = check_target_rt(triple.as_deref(), &opts).map_err(display)?;
    let kind = if status.is_cross { "cross" } else { "host" };
    println!("target:   {} ({kind})", status.triple);
    match &status.linker {
        Ok(tool) => println!("linker:   {} (ok)", format_tool(tool)),
        Err(msg) => println!("linker:   missing ({msg})"),
    }
    match &status.archiver {
        Ok(tool) => println!("archiver: {} (ok)", format_tool(tool)),
        Err(msg) => println!("archiver: missing ({msg})"),
    }
    match &status.core_archive {
        Some(path) => println!("lrt_core: {} (ready)", path.display()),
        None => println!(
            "lrt_core: missing (run `ril target build-rt --triple {} --core-only` or set `--rt-dir` / `RIL_RT_DIR`)",
            status.triple
        ),
    }
    if !args.core_only {
        match &status.managed_archive {
            Some(path) => println!("lrt:      {} (ready)", path.display()),
            None => println!(
                "lrt:      missing (run `ril target build-rt --triple {}` or set `--rt-dir` / `RIL_RT_DIR`)",
                status.triple
            ),
        }
    }
    let ready = status.linker.is_ok()
        && status.core_archive.is_some()
        && (args.core_only || status.managed_archive.is_some());
    Ok(if ready {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn run_build_rt(args: BuildRtArgs) -> Result<ExitCode, String> {
    let cwd = Path::new(".");
    let manifest_info = find_manifest_for(cwd);
    let manifest_dir = manifest_info.as_ref().map(|(d, _)| d.as_path());
    let native_cfg = manifest_info
        .as_ref()
        .and_then(|(_, m)| m.native_target.as_ref());

    let triple = args
        .triple
        .or_else(|| native_cfg.and_then(|c| c.triple.clone()));
    let linker = args
        .linker
        .or_else(|| native_cfg.and_then(|c| c.linker.clone()));
    let sysroot = args
        .sysroot
        .or_else(|| resolve_rel(manifest_dir, native_cfg.and_then(|c| c.sysroot.clone())));
    let ldflags = native_cfg.map_or(&[][..], |c| c.ldflags.as_slice());

    let opts = NativeLinkOptions {
        linker: linker.as_deref(),
        sysroot: sysroot.as_deref(),
        rt_dir: None,
        ldflags,
    };
    let effective_triple = triple.clone().unwrap_or_else(host_target_triple);
    eprintln!("building native runtime archive(s) for {effective_triple}...");
    let built = build_target_rt(
        triple.as_deref(),
        args.core_only,
        args.out_dir.as_deref(),
        &opts,
    )
    .map_err(display)?;
    println!("target:   {}", built.triple);
    println!("lrt_core: {}", built.core_archive.display());
    if let Some(managed) = built.managed_archive {
        println!("lrt:      {}", managed.display());
    }
    Ok(ExitCode::SUCCESS)
}
