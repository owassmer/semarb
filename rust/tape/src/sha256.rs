//! One FIPS 180-4 SHA-256 implementation for archival and live commitments.
//! Use the same architecture-dispatched RustCrypto backend as the source fold.
use sha2::Digest;
use std::{
    fs::File,
    io::{self, Read},
    path::Path,
};

#[derive(Default)]
pub struct Sha256(sha2::Sha256);
impl Sha256 {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }
    pub fn finalize(self) -> [u8; 32] {
        self.0.finalize().into()
    }
}

/// Compute `(sha256, byte_len)` of a file on disk using bounded streaming reads.
pub fn hash_file(path: &Path) -> io::Result<([u8; 32], u64)> {
    let mut file = File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    let mut total: u64 = 0;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        let added = u64::try_from(n)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "read size overflow"))?;
        total = total
            .checked_add(added)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "file byte len overflow"))?;
    }
    Ok((hasher.finalize(), total))
}

#[cfg(test)]
mod tests {
    use super::Sha256;

    #[test]
    fn matches_fips_180_4_vectors() {
        let empty = Sha256::new().finalize();
        assert_eq!(
            empty,
            [
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
                0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
                0x78, 0x52, 0xb8, 0x55,
            ]
        );
        let mut h = Sha256::new();
        h.update(b"abc");
        assert_eq!(
            h.finalize(),
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
                0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
                0xf2, 0x00, 0x15, 0xad,
            ]
        );
    }
}
