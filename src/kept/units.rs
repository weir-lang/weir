//! A clean whole-program hit needs no instance records. On a miss, index candidates by
//! the declaration environment, then let the checker validate each body and its reads.

use super::*;
use crate::check::{self, Certificates, Persisted, Prior, Report, Watch};
use crate::syntax::Program;

use crate::cache::UNITS as PREFIX;

fn name(environment: &str) -> Option<String> {
    let mut h = Sha256::default();
    field(&mut h, &FORMAT.to_le_bytes());
    field(&mut h, &binary()?);
    for var in KEY_VARS {
        maybe(
            &mut h,
            std::env::var_os(var).as_ref().map(|s| s.as_encoded_bytes()),
        );
    }
    field(&mut h, environment.as_bytes());
    Some(h.hex())
}

pub(crate) fn report(
    key: &Key,
    prog: &Program,
    reuse: Option<(Prior<'_>, &Report)>,
    opts: LoadOptions,
    watch: Option<Watch<'_>>,
) -> Option<Report> {
    let embedded = embedded(prog, opts);
    let environment = check::certificate_key(prog);
    let file = name(&environment);
    let prior = file.as_ref().and_then(|n| {
        let bytes = read(&key.dir.join(format!("{PREFIX}{n}")))?;
        let body = unseal(&bytes)?.strip_suffix(n.as_bytes())?;
        Certificates::decode(body)
    });
    let persisted = Persisted {
        key: &environment,
        certs: prior.as_ref(),
        embedded: embedded.is_some(),
    };
    let (mut r, certs) = check::report_certified(prog, reuse, &persisted, watch)?;
    if let Some(facts) = embedded {
        // In a rejected program (notably an expansive type use) even std walks can
        // see opaque types. Preserve the check's original diagnostics and discovery order.
        if !r.diags.is_empty() {
            return check::report(prog, reuse, watch);
        }
        r.include_embedded(facts);
    }
    if let Some(n) = file
        && let Some(certs) = certs
        && certs.len() != 0
        && !prior.as_ref().is_some_and(|old| certs.unchanged(old))
    {
        let mut bytes = certs.encode();
        bytes.extend_from_slice(n.as_bytes());
        if write_entry(&key.dir, PREFIX, &n, &seal(bytes)) {
            tidy(&key.dir, key.owner, PREFIX, 128);
        }
    }
    Some(r)
}
