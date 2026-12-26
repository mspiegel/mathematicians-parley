//! Everything about the corpus that must be green before a commit.
//!
//! Whether the tool itself is right is `cargo test`; this is whether the
//! corpus is. Nine stages, in the order they are printed:
//!
//! 1. the checker over the whole corpus;
//! 2. every artifact built afresh in memory and compared with the file in
//!    the tree, so that a broken elaborator with the old files left in place
//!    fails here rather than passing every stage after;
//! 3. every set.mm label the database names;
//! 4. every library item cited by a proof or tested in `tests/stdlib/`;
//! 5. no step taken as stated that `METAMATH.md` does not record;
//! 6. a verifier not written for this project (`metamath-rs`, the verifier
//!    of metamath-knife) over every proof the elaborator has written;
//! 7. every library item with a target restated as a theorem citing it,
//!    built and verified the same way (`restated`), and each item it cannot
//!    restate listed in `METAMATH.md`;
//! 8. every Lean file built afresh in memory and compared with the file in
//!    the tree, as the second stage does for the Metamath files;
//! 9. Lean over every Lean file, and each statement it proved read back
//!    for the types it computes in and Lean's own axioms (`lean_gate`).
//!
//! `parley gate built` leaves out the first, second and eighth
//! (`Tree::JustBuilt`), for `scripts/precommit.sh`, which runs it straight
//! after `parley build all`: that command has checked the corpus, made every
//! file afresh, written each that differed, removed what it no longer makes,
//! and failed where it could not.
//!
//! The verifier stages are the only evidence the elaborator is right rather
//! than consistent. The others read the corpus against itself or
//! against a list of names; a proof that assumes nothing and proves the
//! wrong thing would pass all of them.
//!
//! The fourth is there because an item's statement is written by hand beside
//! the lemma it names, and only a citation that elaborates asks whether the
//! two agree. The fifth is there because a step taken as stated verifies:
//! the verifier reads it as an axiom, so the last stage cannot see one. The
//! build writes none, so the stage guards the files from anything else that
//! writes them.
//!
//! Three stages need set.mm, which belongs to metamath and is not committed:
//! say where it is with `SET_MM`, or leave a copy or a link at the root of
//! the working tree. A gate that skipped them would be saying green about a
//! thing it had not looked at. The ninth needs Lean and Mathlib, which are
//! not committed either, and is red where they are missing for the same
//! reason.

use std::path::Path;
use std::time::{Duration, Instant};

use crate::corpus::corpus;
use crate::metamath::library::where_set_mm;
use crate::said::Said;
use crate::source::{Disk, Source};

use super::build::metamath::{
    artifacts, made_in_waves, reached_by, unmeasured, verified, Artifact, Libraries,
    MadeAs, Shared,
};
use super::{assumed, labels, restated, tested, verify};
use crate::{checker, threads};

/// Where a label missing from a rule table is said to be written.
const TABLES_AT: &str = "src/rules.rs";

/// Every artifact made afresh and compared with its file in the tree.
pub fn as_built(source: &dyn Source, libraries: Option<&Libraries>) -> Said {
    built_as(source, libraries, None)
}

/// What `as_built` says after the files `edited` were changed, for asking
/// whether an edit is reported: only the artifacts an edit to them reaches
/// are made and compared (`build::reached_by`), each from what a whole build
/// makes it from, so what this says of each is what `as_built` says of it.
pub fn as_built_edited(
    source: &dyn Source,
    libraries: Option<&Libraries>,
    edited: &[String],
) -> Said {
    built_as(source, libraries, Some(edited))
}

/// The artifacts made and compared with the tree's: every one, or those an
/// edit to the files `edited` reaches.
fn built_as(
    source: &dyn Source,
    libraries: Option<&Libraries>,
    edited: Option<&[String]>,
) -> Said {
    let mut said = Said::default();
    let Some(libraries) = libraries else {
        said.printed =
            "set.mm not found; say where it is with SET_MM, or leave a copy or a \
                        link at the root of the working tree\n"
                .into();
        said.status = 2;
        return said;
    };
    let checked = match checker::checked(source) {
        Ok(checked) => checked,
        Err(out) => return out,
    };
    let every = artifacts(&checked.corpus);
    let shared = Shared::of(source, &checked, libraries);
    let all: Vec<&Artifact> = match edited {
        Some(edited) => reached_by(&every, edited),
        None => every.iter().collect(),
    };
    let mut differ = 0;
    // Made as the build makes them (`made_in_waves`), and each compared with
    // the file the tree holds.
    let ordered = made_in_waves(&shared, &all, unmeasured, |artifact, made| {
        let path = artifact.path();
        match made {
            MadeAs::Made { text, .. } => match source.read_text(&path) {
                Ok(there) if there == *text => {}
                Ok(_) => {
                    said.printed +=
                        &format!("{path}  differs from what the build makes\n");
                    differ += 1;
                }
                Err(_) => {
                    said.printed += &format!("{path}  is not in the tree\n");
                    differ += 1;
                }
            },
            MadeAs::Failed(problem) => {
                said.printed += &format!("{path}  cannot be built: {problem}\n");
                differ += 1;
            }
            MadeAs::After { on } => {
                said.printed += &format!("{path}  cannot be built: {on} was not\n");
                differ += 1;
            }
        }
        true
    });
    if let Err(problem) = ordered {
        said.complained = format!("{problem}\n");
        said.status = 2;
        return said;
    }
    said.printed += &format!(
        "\n{} artifacts built, {differ} not as the tree has them\n",
        all.len()
    );
    if differ > 0 {
        said.printed += "\nrun parley build metamath\n";
        said.status = 1;
    }
    said
}

/// Every artifact the tree holds, given to the verifier.
pub fn verifies(source: &dyn Source, libraries: Option<&Libraries>) -> Said {
    match corpus(source) {
        Ok(found) => verify::run(source, &verified(&found), libraries),
        Err(problem) => Said {
            printed: String::new(),
            complained: format!("{problem}\n"),
            status: 2,
        },
    }
}

/// `parley evaluate metamath [name …]`: the verifier over every Metamath file
/// of the tree at `root`, or, where `wanted` names theorems, over each one's
/// file and those it includes, in one run. Nothing is written.
pub fn evaluate_metamath(root: &Path, wanted: &[&str]) -> Said {
    let stopped = |why: String| Said {
        printed: String::new(),
        complained: format!("{why}\n"),
        status: 2,
    };
    let source = Disk::new(root.to_path_buf());
    let setmm = where_set_mm(None, root);
    let libraries = match setmm.as_deref().map(Libraries::read).transpose() {
        Ok(libraries) => libraries,
        Err(problem) => return stopped(problem.to_string()),
    };
    let found = match corpus(&source) {
        Ok(found) => found,
        Err(problem) => return stopped(problem.to_string()),
    };
    let built = if wanted.is_empty() {
        verified(&found)
    } else {
        let every = artifacts(&found);
        let mut named = Vec::new();
        for name in wanted {
            let Some(artifact) = every.iter().find(|a| a.name == *name) else {
                return stopped(format!("the Metamath build makes no theorem {name}"));
            };
            named.push(artifact.path());
        }
        // What each is built after is what it includes.
        reached_by(&every, &named)
            .into_iter()
            .map(Artifact::path)
            .collect()
    };
    verify::run(&source, &built, libraries.as_ref())
}

/// What is known of the tree a gate is run over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tree {
    /// Nothing: every stage is run.
    AsFound,
    /// `parley build all` has just ended well over it, so the stages that
    /// check it and build it again are left out.
    JustBuilt,
}

/// One stage of the gate.
struct Stage<'s> {
    what: &'static str,
    /// Whether `parley build all` does what it does (`Tree::JustBuilt`).
    built_again: bool,
    run: Box<dyn Fn() -> Said + Send + Sync + 's>,
}

/// What a stage said, and how long it took beside the others.
struct Ran {
    said: Said,
    took: Duration,
}

/// Run the stages over the tree at `root`: every one, but those a build has
/// just answered for where `tree` says so.
pub fn run(root: &Path, tree: Tree) -> Said {
    let source = Disk::new(root.to_path_buf());
    let setmm = where_set_mm(None, root);
    let setmm = setmm.as_deref();
    // set.mm is read once here, and what it reads as with each `proved.mm`
    // once, for every stage that reads it.
    let libraries = match setmm.map(Libraries::read).transpose() {
        Ok(libraries) => libraries,
        Err(problem) => {
            return Said {
                printed: String::new(),
                complained: format!("{problem}\n"),
                status: 2,
            }
        }
    };
    let libraries = libraries.as_ref();

    let stages = [
        Stage {
            what: "checker",
            built_again: true,
            run: Box::new(|| checker::run(&source)),
        },
        Stage {
            what: "every artifact is what a fresh build makes",
            built_again: true,
            run: Box::new(|| as_built(&source, libraries)),
        },
        Stage {
            what: "set.mm labels",
            built_again: false,
            run: Box::new(|| labels::run(&source, setmm, TABLES_AT)),
        },
        Stage {
            what: "every library item is cited or tested",
            built_again: false,
            run: Box::new(|| tested::run(&source)),
        },
        Stage {
            what: "nothing is taken as stated unrecorded",
            built_again: false,
            run: Box::new(|| assumed::run(&source)),
        },
        Stage {
            what: "the proofs verify",
            built_again: false,
            run: Box::new(|| verifies(&source, libraries)),
        },
        Stage {
            what: "every library item gives its metamath-proof what it asks",
            built_again: false,
            run: Box::new(|| restated::run(&source, libraries)),
        },
        Stage {
            what: "every Lean file is what a fresh build makes",
            built_again: true,
            run: Box::new(|| super::lean_gate::fresh(root)),
        },
        Stage {
            what:
                "Lean accepts every file, and each statement computes as the page does",
            built_again: false,
            run: Box::new(|| super::lean_gate::accepted(root)),
        },
    ];
    let (left_out, stages): (Vec<Stage>, Vec<Stage>) = stages
        .into_iter()
        .partition(|s| tree == Tree::JustBuilt && s.built_again);

    // No stage reads what another writes, so they run side by side, on as
    // many threads as `threads()` gives, and are printed in the order above.
    let results: Vec<Ran> = threads::in_order(
        &stages,
        || (),
        |_, stage| {
            let began = Instant::now();
            let said = (stage.run)();
            Ran {
                said,
                took: began.elapsed(),
            }
        },
    );
    let mut out = Said::default();
    let mut failed = Vec::new();
    for stage in left_out {
        out.printed += &format!("\n=== {}: as parley build all made it\n", stage.what);
    }
    for (stage, Ran { said, took }) in stages.iter().zip(results) {
        out.printed += &format!(
            "\n=== {} ({}s)\n{}{}",
            stage.what,
            took.as_secs(),
            said.printed,
            said.complained
        );
        if !said.green() {
            failed.push(stage.what);
        }
    }
    out.printed.push('\n');
    if failed.is_empty() {
        out.printed += "green\n";
    } else {
        out.printed += &format!("NOT GREEN: {}\n", failed.join(", "));
        out.status = 1;
    }
    out
}
