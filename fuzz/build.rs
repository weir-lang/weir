fn main() {
    // AFL++'s runtime object uses dynamic TLS (`__tls_get_addr`, defined in ld.so), but it is
    // linked after libc's as-needed ld.so entry, so the dynamic loader must be named explicitly.
    let var = |k: &str| std::env::var(k).unwrap_or_default();
    if var("CARGO_CFG_TARGET_OS") == "linux"
        && var("CARGO_CFG_TARGET_ENV") == "gnu"
        && var("CARGO_CFG_TARGET_ARCH") == "x86_64"
    {
        println!(
            "cargo:rustc-link-arg-bins=-Wl,--push-state,--no-as-needed,-l:ld-linux-x86-64.so.2,--pop-state"
        );
    }
}
