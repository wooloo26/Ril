#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    env,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
};

struct StdEntry {
    module_name: String,
    import_key: String,
    virtual_path: String,
    rel_src_path: String,
}

fn to_pascal(segment: &str) -> Result<String, String> {
    let mut out = String::new();
    for part in segment.split('_') {
        let mut chars = part.chars();
        let Some(first) = chars.next() else {
            return Err(format!("invalid empty identifier part in `{segment}`"));
        };
        out.push(first.to_ascii_uppercase());
        out.push_str(chars.as_str());
    }
    if out.is_empty() {
        return Err(format!("invalid empty module segment `{segment}`"));
    }
    Ok(out)
}

fn collect_std_files(
    root: &Path,
    dir: &Path,
    out: &mut Vec<StdEntry>,
    seen_keys: &mut BTreeMap<String, String>,
) -> Result<(), Box<dyn std::error::Error>> {
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut children: Vec<PathBuf> = fs::read_dir(dir)?
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .map(|entry| entry.path())
        .collect();
    children.sort();

    for path in children {
        if path.is_dir() {
            collect_std_files(root, &path, out, seen_keys)?;
            continue;
        }
        let Some(file_name) = path.file_name().and_then(std::ffi::OsStr::to_str) else {
            continue;
        };
        if !file_name.ends_with(".ril") || file_name.ends_with("_test.ril") {
            continue;
        }
        println!("cargo:rerun-if-changed={}", path.display());

        let rel = path.strip_prefix(root)?;
        let rel_src_path = rel.to_string_lossy().replace('\\', "/");
        let Some(no_ext) = rel_src_path.strip_suffix(".ril") else {
            continue;
        };
        let mut segments: Vec<&str> = no_ext.split('/').collect();
        if segments.len() >= 2 && segments.last() == segments.get(segments.len().saturating_sub(2))
        {
            segments.pop();
        }
        let import_key = format!("std/{}", segments.join("/"));
        let virtual_path = format!("std/{rel_src_path}");
        let mut pascal_parts = Vec::with_capacity(segments.len());
        for seg in &segments {
            pascal_parts.push(to_pascal(seg)?);
        }
        let module_name = pascal_parts.join("::");

        if let Some(prev) = seen_keys.insert(import_key.clone(), virtual_path.clone()) {
            return Err(format!(
                "duplicate stdlib import key `{import_key}` for `{prev}` and `{virtual_path}`"
            )
            .into());
        }
        out.push(StdEntry {
            module_name,
            import_key,
            virtual_path,
            rel_src_path,
        });
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let std_src = manifest_dir.join("../../../std/src");
    if !std_src.is_dir() {
        return Err(format!("missing stdlib source directory: {}", std_src.display()).into());
    }

    let mut entries = Vec::new();
    let mut seen_keys = BTreeMap::new();
    collect_std_files(&std_src, &std_src, &mut entries, &mut seen_keys)?;
    entries.sort_by(|a, b| a.import_key.cmp(&b.import_key));

    let mut generated = String::from(
        "/// Embedded stdlib module descriptor `(module_name, import_key, virtual_path, source_text)`.\n\
         pub const STD_SOURCES: &[(&str, &str, &str, &str)] = &[\n",
    );
    for entry in &entries {
        let include_rel = format!("/../../../std/src/{}", entry.rel_src_path);
        writeln!(
            generated,
            "    ({:?}, {:?}, {:?}, include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), {:?}))),",
            entry.module_name, entry.import_key, entry.virtual_path, include_rel
        )?;
    }
    generated.push_str("];\n");

    let out_dir = PathBuf::from(env::var("OUT_DIR")?);
    fs::write(out_dir.join("std_sources.rs"), generated)?;
    Ok(())
}
