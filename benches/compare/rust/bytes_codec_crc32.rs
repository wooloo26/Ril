fn crc32_step(mut crc: u32, word: u32) -> u32 {
    for b in 0..4 {
        let byte = (word >> ((3 - b) * 8)) & 0xFF;
        let mut c = crc ^ byte;
        for _ in 0..8 {
            c = if (c & 1) != 0 {
                (c >> 1) ^ 0xEDB8_8320
            } else {
                c >> 1
            };
        }
        crc = c;
    }
    crc
}

fn main() {
    let mut buf = vec![0u8; 1024];
    let mut crc = 0xFFFF_FFFFu32;
    for round in 0u32..1000 {
        for i in 0u32..256 {
            let off = (i as usize) * 4;
            let val = (round * 256 + i + 1).wrapping_mul(2_654_435_761);
            buf[off..off + 4].copy_from_slice(&val.to_be_bytes());
        }
        for i in 0u32..256 {
            let off = (i as usize) * 4;
            let word = u32::from_be_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]]);
            crc = crc32_step(crc, word);
        }
    }
    let final_crc = crc ^ 0xFFFF_FFFF;
    if final_crc == 0 {
        std::process::exit(1);
    }
}
