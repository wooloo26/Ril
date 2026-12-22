//! Source Map v3 JSON builder with VLQ segment encoding and `x_google_ignoreList`.

use serde::Serialize;

const B64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

#[derive(Default)]
pub(crate) struct SourceMapBuilder {
    sources: Vec<String>,
    source_index: std::collections::HashMap<String, usize>,
    /// Per generated line (0-based): list of `(gen_col, src_idx, src_line, src_col)`.
    lines: Vec<Vec<(u32, usize, u32, u32)>>,
}

impl SourceMapBuilder {
    pub(crate) fn intern_source(&mut self, file: &str) -> usize {
        if let Some(&idx) = self.source_index.get(file) {
            return idx;
        }
        let idx = self.sources.len();
        self.sources.push(file.to_owned());
        self.source_index.insert(file.to_owned(), idx);
        idx
    }

    pub(crate) fn add_mapping(
        &mut self,
        gen_line: u32,
        gen_col: u32,
        src_file: &str,
        src_line_1based: u32,
        src_col_1based: u32,
    ) {
        let src_idx = self.intern_source(src_file);
        let line_idx = gen_line as usize;
        if self.lines.len() <= line_idx {
            self.lines.resize_with(line_idx + 1, Vec::new);
        }
        if let Some(entries) = self.lines.get_mut(line_idx) {
            entries.push((
                gen_col,
                src_idx,
                src_line_1based.saturating_sub(1),
                src_col_1based.saturating_sub(1),
            ));
        }
    }

    pub(crate) fn finish(mut self, file_name: &str) -> String {
        let vm_idx = self.intern_source("@ril/runtime/vm");
        let mut mappings = String::new();
        let mut prev_src: i64 = 0;
        let mut prev_src_line: i64 = 0;
        let mut prev_src_col: i64 = 0;

        for (line_idx, entries) in self.lines.iter().enumerate() {
            if line_idx > 0 {
                mappings.push(';');
            }
            let mut prev_gen_col: i64 = 0;
            for (seg_idx, &(gen_col, src_idx, src_line, src_col)) in entries.iter().enumerate() {
                if seg_idx > 0 {
                    mappings.push(',');
                }
                let gc = i64::from(gen_col);
                let si = i64::try_from(src_idx).unwrap_or(0);
                let sl = i64::from(src_line);
                let sc = i64::from(src_col);
                encode_vlq(gc - prev_gen_col, &mut mappings);
                encode_vlq(si - prev_src, &mut mappings);
                encode_vlq(sl - prev_src_line, &mut mappings);
                encode_vlq(sc - prev_src_col, &mut mappings);
                prev_gen_col = gc;
                prev_src = si;
                prev_src_line = sl;
                prev_src_col = sc;
            }
        }

        #[derive(Serialize)]
        struct SourceMapV3<'a> {
            version: u32,
            file: &'a str,
            sources: Vec<String>,
            names: Vec<String>,
            mappings: String,
            #[serde(rename = "x_google_ignoreList")]
            ignore_list: Vec<usize>,
        }

        let map = SourceMapV3 {
            version: 3,
            file: file_name,
            sources: self.sources,
            names: Vec::new(),
            mappings,
            ignore_list: vec![vm_idx],
        };
        serde_json::to_string(&map).unwrap_or_else(|_| "{}".to_owned())
    }
}

fn encode_vlq(value: i64, out: &mut String) {
    let mut vlq: u64 = if value < 0 {
        (value.unsigned_abs() << 1) | 1
    } else {
        value.unsigned_abs() << 1
    };
    loop {
        let mut digit = (vlq & 0x1f) as usize;
        vlq >>= 5;
        if vlq > 0 {
            digit |= 0x20;
        }
        if let Some(&ch) = B64.get(digit) {
            out.push(char::from(ch));
        }
        if vlq == 0 {
            break;
        }
    }
}
