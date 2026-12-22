//! The Lean backend: the corpus as the checker read it, written as Lean
//! files over Mathlib (`LEAN.md`).
//!
//! The writer reads trees from the checker's record and parses nothing, as
//! the Metamath build does not; clippy denies it the parser's entry points
//! (`clippy.toml`).
#![deny(clippy::disallowed_methods)]

use std::path::Path;
use std::process::Command;

pub mod algebra;
pub mod casts;
pub mod congruence;
pub mod doc;
pub mod export;
pub mod expr;
pub mod items;
pub mod modules;
pub mod names;
pub mod readback;
pub mod reals;
pub mod sets;
pub mod spelling;
pub mod statement;
pub mod tactics;
pub mod templates;
pub mod theorem;

/// `lake` in the Lean project at `project`, Lean on at most `threads`
/// threads (`LEAN_NUM_THREADS`, which Lake's own jobs and each Lean it
/// starts read): where nothing says, Lean takes every core.
pub fn lake(project: &Path, threads: usize) -> Command {
    let mut command = Command::new("lake");
    command
        .current_dir(project)
        .env("LEAN_NUM_THREADS", threads.to_string());
    command
}
