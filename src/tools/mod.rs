//! The stages of the gate that read the corpus against a list of names:
//! the labels set.mm must have, the items something must cite, and the steps
//! `ELABORATION.md` must record.

/// Where the generated files go, under the working tree.
use crate::text;

pub mod assumed;
pub mod build;
pub mod gate;
pub mod labels;
pub mod lean_gate;
pub mod lean_joined;
pub mod renumber;
pub mod restated;
pub mod tested;
pub mod verify;

pub const ELABORATION: &str = "corpus/elaboration";

/// Where a generated file goes: its name under `corpus/elaboration/`, with
/// `.mm`, spelt in ASCII since a Metamath file includes it by that name.
pub fn path_of(name: &str) -> String {
    format!("{ELABORATION}/{}.mm", text::spelt_in_ascii(name))
}

/// A file held in memory: where it goes and what it says.
pub struct FileText {
    /// Its path under the working tree.
    pub path: String,
    pub text: String,
}
