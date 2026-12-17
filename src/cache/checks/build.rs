//! A checked load can name two different outputs: generic textual IR, or the ordered
//! object keys of a target-specific build. Only the Weir notes travel with either one.

use super::*;

pub(super) const IR: &str = "llvm-";
pub(super) const UNITS: &str = "link-";

pub(crate) enum Product<'a> {
    Llvm,
    Objects {
        isa: &'a str,
        driver: &'a str,
        version: &'a [u8],
    },
}

pub(crate) struct Entry<'a> {
    load: &'a Key,
    prefix: &'static str,
    hash: String,
}

impl<'a> Entry<'a> {
    pub(crate) fn new(load: &'a Key, settings: &str, product: Product<'_>) -> Self {
        let mut h = Sha256::default();
        field(&mut h, load.hash.as_bytes());
        field(&mut h, settings.as_bytes());
        let prefix = match product {
            Product::Llvm => IR,
            Product::Objects {
                isa,
                driver,
                version,
            } => {
                field(&mut h, isa.as_bytes());
                field(&mut h, driver.as_bytes());
                field(&mut h, version);
                UNITS
            }
        };
        field(&mut h, prefix.as_bytes());
        Self {
            load,
            prefix,
            hash: h.hex(),
        }
    }

    /// Keep the large payload in its original buffer. A valid record copied from another
    /// invocation still has to name this exact key.
    pub(crate) fn get(&self) -> Option<(Vec<u8>, Vec<u8>)> {
        let mut bytes = read(&self.load.dir.join(format!("{}{}", self.prefix, self.hash)))?;
        let body = unseal(&bytes)?.strip_suffix(self.hash.as_bytes())?;
        let (data, len) = body.split_last_chunk::<8>()?;
        let end = usize::try_from(u64::from_le_bytes(*len)).ok()?;
        let notes = data.get(end..)?.to_vec();
        bytes.truncate(end);
        Some((bytes, notes))
    }

    pub(crate) fn keep(&self, mut payload: Vec<u8>, notes: &[u8]) {
        let len = payload.len() as u64;
        payload.reserve(notes.len() + 8 + self.hash.len() + 64);
        payload.extend_from_slice(notes);
        payload.extend_from_slice(&len.to_le_bytes());
        payload.extend_from_slice(self.hash.as_bytes());
        if store(&self.load.dir, self.prefix, &self.hash, &seal(payload)) {
            // Object lists are kilobytes; a single IR dump can be tens of MiB.
            let max = if self.prefix == IR { 8 } else { 128 };
            tidy(&self.load.dir, self.load.owner, self.prefix, max);
        }
    }
}
