//! The gate's stages catch things.
//!
//! The checker and the elaborator have planted defects of their own. The
//! gate's other stages each exist to catch one kind of thing, and a stage
//! that had stopped catching it would still say green. So each case below
//! takes the tree, makes one edit that stage exists for, and requires that
//! the stage is red and says so. Before any edit, every stage must be green
//! over the tree as it stands, or a red one proves nothing; the full
//! precommit, which runs the gate first, says so in `GATE_PASSED`.
//!
//! The tree is read into memory once, and each case edits it through an
//! overlay of its own. The stages over the tree as it stands run side by
//! side, and then the cases do (`threads::in_order_slots`), each reading set.mm
//! as it was read once. This reads set.mm, and fails if set.mm cannot be
//! found: a test that skipped would say green about a thing it had not
//! looked at.

use std::path::{Path, PathBuf};
use std::{env, fs, process};

use parley::metamath::where_set_mm;
use parley::said::Said;
use parley::source::{Disk, Memory, Overlay, Source};
use parley::threads::in_order_slots;
use parley::tools::build::Libraries;
use parley::tools::gate::{as_built, as_built_edited, verifies};
use parley::tools::{assumed, labels, lean_gate, restated, tested};

/// The threads the cases are shared among: the slots nextest gives this
/// binary (`threads-required` in `.config/nextest.toml`).
const SLOTS: usize = 8;

/// set.mm, where it is and as it reads, read once for every stage and case.
struct SetMm {
    path: PathBuf,
    libraries: Libraries,
}

/// One of the gate's stages, run over a tree with set.mm.
type Stage = fn(&dyn Source, &SetMm) -> Said;

fn labels_stage(tree: &dyn Source, setmm: &SetMm) -> Said {
    labels::run(tree, Some(&setmm.path), "src/rules.rs")
}

fn tested_stage(tree: &dyn Source, _: &SetMm) -> Said {
    tested::run(tree)
}

fn assumed_stage(tree: &dyn Source, _: &SetMm) -> Said {
    assumed::run(tree)
}

fn as_built_stage(tree: &dyn Source, setmm: &SetMm) -> Said {
    as_built(tree, Some(&setmm.libraries))
}

fn verify_stage(tree: &dyn Source, setmm: &SetMm) -> Said {
    verifies(tree, Some(&setmm.libraries))
}

fn restated_stage(tree: &dyn Source, setmm: &SetMm) -> Said {
    restated::run(tree, Some(&setmm.libraries))
}

fn lean_fresh_stage(tree: &dyn Source, _: &SetMm) -> Said {
    lean_gate::fresh_in(tree)
}

/// A stage as a case asks it, told the files the case edited. A case passes
/// only where its stage says what it should, and a stage that does only
/// the part of its work an edit reaches can only leave something unsaid;
/// so the fresh build and the restatements, whose work an edit reaches in
/// part, do that part, and the others do all of it.
type CaseStage = fn(&dyn Source, &SetMm, &[String]) -> Said;

fn labels_case(tree: &dyn Source, setmm: &SetMm, _: &[String]) -> Said {
    labels_stage(tree, setmm)
}

fn tested_case(tree: &dyn Source, setmm: &SetMm, _: &[String]) -> Said {
    tested_stage(tree, setmm)
}

fn assumed_case(tree: &dyn Source, setmm: &SetMm, _: &[String]) -> Said {
    assumed_stage(tree, setmm)
}

fn as_built_case(tree: &dyn Source, setmm: &SetMm, edited: &[String]) -> Said {
    as_built_edited(tree, Some(&setmm.libraries), edited)
}

fn verify_case(tree: &dyn Source, setmm: &SetMm, _: &[String]) -> Said {
    verify_stage(tree, setmm)
}

fn restated_case(tree: &dyn Source, setmm: &SetMm, edited: &[String]) -> Said {
    restated::run_edited(tree, Some(&setmm.libraries), edited)
}

fn lean_fresh_case(tree: &dyn Source, setmm: &SetMm, _: &[String]) -> Said {
    lean_fresh_stage(tree, setmm)
}

/// Lean over the files a case edited, against what the tree has built: a
/// full `lake build` for each case would take most of an hour.
fn lean_accepted_case(tree: &dyn Source, _: &SetMm, edited: &[String]) -> Said {
    lean_gate::accepted_edited(tree, edited)
}

const STAGES: [(&str, Stage); 7] = [
    ("set.mm labels", labels_stage),
    ("cited or tested", tested_stage),
    ("taken as stated", assumed_stage),
    ("a fresh build", as_built_stage),
    ("the proofs verify", verify_stage),
    ("items restated", restated_stage),
    ("a fresh Lean build", lean_fresh_stage),
];

/// The Lean file the Lean cases edit, and a step of it with its proof.
const RATIONAL_SUM: &str = "lean/Parley/Proofs/Setmm/RationalClosure/RationalSum.lean";
const RATIONAL_SUM_STEP: &str = "linear_combination (norm := (field)) s1b + s2b";

/// One planted defect: the stage that must catch it, the file, the text
/// replaced (its first occurrence), what replaces it, and what the stage
/// must say.
struct Case {
    name: &'static str,
    stage: CaseStage,
    file: &'static str,
    old: &'static str,
    new: &'static str,
    expect: &'static str,
}

/// The built file the cases that change a proof change.
const CANTOR: &str = "corpus/elaboration/proofs/wiedijk/cantor/cantor.mm";
/// Its statement, and the statement with its negation taken away.
const CANTOR_SAYS: &str = "E. m e. ~P A A. x e. A -. ( B ` x ) = m ) $=";
const CANTOR_WRONG: &str = "E. m e. ~P A A. x e. A ( B ` x ) = m ) $=";

fn cases() -> Vec<Case> {
    vec![
        Case {
            name: "a metamath-proof names a label set.mm does not have",
            stage: labels_case,
            file: "corpus/stdlib/numbers.records",
            old: "  metamath-proof nnrecl\n",
            new: "  metamath-proof nnreclzz\n",
            expect: "names nnreclzz, which set.mm does not have",
        },
        // A bridge is written by its full name, so a record says whether it
        // means set.mm's label or the corpus's own lemma.
        Case {
            name: "a metamath-proof names a bridge by its bare label",
            stage: labels_case,
            file: "corpus/stdlib/divisibility.records",
            old: "  metamath-proof metamath-bridges/numbers/gzmodlt\n",
            new: "  metamath-proof gzmodlt\n",
            expect: "names gzmodlt, a Metamath bridge, which is written metamath-bridges/numbers/gzmodlt",
        },
        Case {
            name: "a metamath-proof names a bridge in the wrong group",
            stage: labels_case,
            file: "corpus/stdlib/divisibility.records",
            old: "  metamath-proof metamath-bridges/numbers/gzmodlt\n",
            new: "  metamath-proof metamath-bridges/divisors/gzmodlt\n",
            expect: "names metamath-bridges/divisors/gzmodlt, which is a lemma of metamath-bridges/numbers",
        },
        Case {
            name: "a library item nothing cites",
            stage: tested_case,
            file: "corpus/stdlib/sets.records",
            old: "mundane theorem union-self\n",
            new: "mundane theorem union-self-again\n  then        Y ∪ Y = Y\n  metamath-proof unidm\n  lean-proof  not yet implemented\n\nmundane theorem union-self\n",
            expect: "stdlib/sets/union-self-again is cited by no proof and has no test",
        },
        Case {
            name: "a built proof takes a step as stated that is not recorded",
            stage: assumed_case,
            file: CANTOR,
            old: "\n$}",
            new: "\n  planted $a |- ph $.\n$}",
            expect: "planted is taken as stated, and METAMATH.md does not record it",
        },
        Case {
            name: "a step recorded as taken as stated that no file takes",
            stage: assumed_case,
            file: "docs/METAMATH.md",
            old: "None: every step of every proof and every library test is built.\n",
            new: "- `corpus/elaboration/proofs/wiedijk/cantor/cantor.mm` `ghost`: planted.\n",
            expect: "records ghost in corpus/elaboration/proofs/wiedijk/cantor/cantor.mm, which that file no longer takes as stated",
        },
        Case {
            name: "a built file that is not what the build makes",
            stage: as_built_case,
            file: CANTOR,
            old: CANTOR_SAYS,
            new: CANTOR_WRONG,
            expect: "proofs/wiedijk/cantor/cantor.mm  differs from what the build makes",
        },
        Case {
            name: "a library proof step that does not follow",
            stage: as_built_case,
            file: "corpus/metamath-bridges/divisors.bridge",
            old: "  7 nncn |- ( k e. NN -> k e. CC )\n",
            new: "  7 nncn |- ( k e. NN -> k e. RR )\n",
            expect: "nncn does not prove what the step says",
        },
        // metamath-rs panics on a character outside ASCII, so one in a
        // comment bound for proved.mm is refused where it is written.
        Case {
            name: "a worksheet comment proved.mm would carry outside ASCII",
            stage: as_built_case,
            file: "corpus/metamath-bridges/calculus.bridge",
            old: "$( Calculus: intervals of the real line,",
            new: "$( Calculus: ε, δ and intervals of the real line,",
            expect: "'ε' goes into proved.mm, which is ASCII",
        },
        Case {
            name: "a proof whose statement it does not prove",
            stage: verify_case,
            file: CANTOR,
            old: CANTOR_SAYS,
            new: CANTOR_WRONG,
            expect: "rejected the proofs",
        },
        // Verified together, the files see each other's labels; one file
        // must reach what it uses through its own inclusions.
        Case {
            name: "a proof using a label its file does not include",
            stage: verify_case,
            file: "corpus/elaboration/proofs/halmos/empty-set-unique/empty-set-unique.mm",
            old: "$[ stdlib/proved.mm $]\n",
            new: "",
            expect: "uses gext, which nothing the file includes declares",
        },
        Case {
            name: "an item no proof restates that METAMATH.md does not list",
            stage: restated_case,
            file: "docs/METAMATH.md",
            old: "`stdlib/reasoning/or-right`",
            new: "or-right",
            expect: "stdlib/reasoning/or-right states a schema no proof restates, and METAMATH.md does not list it",
        },
        Case {
            name: "an item listed as not restated that is restated",
            stage: restated_case,
            file: "docs/METAMATH.md",
            old: "`stdlib/counting/count-last-fails`.",
            new: "`stdlib/counting/count-last-fails`, `stdlib/sets/union-self`.",
            expect: "METAMATH.md lists stdlib/sets/union-self as not restated, and it is restated",
        },
        Case {
            name: "a Lean file edited by hand",
            stage: lean_fresh_case,
            file: RATIONAL_SUM,
            old: "  -- 3. algebra, from 1, 2\n",
            new: "  -- 3. algebra, from 1\n",
            expect: "RationalSum.lean differs from what a fresh build makes",
        },
        // A lean-builds form computing subtraction in ℕ, where it stops at
        // 0: the writer refuses to compute it there.
        Case {
            name: "a subtraction template in ℕ",
            stage: lean_fresh_case,
            file: "corpus/db/notation.records",
            old: "α, α → α: _1 - _2",
            new: "ℕ, ℕ → ℕ: _1 - _2",
            expect: "would be computed in ℕ, where subtraction stops at 0",
        },
        // Every theorem of the corpus is built by both backends: one either
        // cannot build is red, never left out.
        Case {
            name: "a theorem the Metamath build cannot make",
            stage: as_built_case,
            file: "corpus/stdlib/sets.records",
            old: "  metamath-proof unidm\n",
            new: "  metamath-proof not yet implemented\n",
            expect: "cannot be built",
        },
        Case {
            name: "a theorem the Lean build cannot write",
            stage: lean_fresh_case,
            file: "corpus/stdlib/sets.records",
            old: "  lean-proof  Set.union_self Y\n",
            new: "  lean-proof  not yet implemented\n",
            expect: "the Lean build cannot write these, which the checker accepts:",
        },
        Case {
            name: "a broken tactic in a Lean file",
            stage: lean_accepted_case,
            file: RATIONAL_SUM,
            old: RATIONAL_SUM_STEP,
            new: "linear_combination (norm := (field)) s1b",
            expect: "rational-sum step 3 (proofs/setmm/rational-closure.proof:",
        },
        Case {
            name: "a sorry in a Lean file",
            stage: lean_accepted_case,
            file: RATIONAL_SUM,
            old: RATIONAL_SUM_STEP,
            new: "sorry",
            expect: "declaration uses `sorry`",
        },
    ]
}

/// The tree as it stands: what the stages read.
fn clean() -> Memory {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    Memory::copy(
        &Disk::new(root),
        &["corpus", "proofs", "tests", "docs", "lean"],
    )
    .unwrap()
}

fn set_mm() -> SetMm {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = where_set_mm(None, root).expect(
        "set.mm not found; say where it is with SET_MM, or leave a copy or a link at the root of the working tree",
    );
    let libraries = Libraries::read_verifying_often(&path).expect("set.mm reads");
    SetMm { path, libraries }
}

/// What one case says, and whether it missed: its edit could not be planted,
/// or the stage stayed green, or said something other than it should.
fn outcome(case: &Case, clean: &Memory, setmm: &SetMm) -> (String, bool) {
    let mut tree = Overlay::new(clean);
    let text = match tree.read_text(case.file) {
        Ok(text) => text,
        Err(e) => return (format!("  SETUP FAILED  {}\n      {e}", case.name), true),
    };
    if !text.contains(case.old) {
        return (
            format!(
                "  SETUP FAILED  {}\n      anchor not found in {}",
                case.name, case.file
            ),
            true,
        );
    }
    tree.write(case.file, text.replacen(case.old, case.new, 1).into_bytes());
    let said = (case.stage)(&tree, setmm, &[case.file.to_string()]);
    let all = format!("{}{}", said.printed, said.complained);
    if !said.green() && all.contains(case.expect) {
        return (format!("  caught        {}", case.name), false);
    }
    let got: String = all
        .lines()
        .collect::<Vec<_>>()
        .join(" | ")
        .chars()
        .take(240)
        .collect();
    (
        format!(
            "  NOT CAUGHT    {}\n      expected a red stage saying {:?}\n      got (status {}): {got}",
            case.name, case.expect, said.status
        ),
        true,
    )
}

#[test]
fn the_gate_catches_every_planted_defect() {
    let clean = clean();
    let setmm = set_mm();
    let cases = cases();
    // Whether every stage over the tree as it stands is green is asked before
    // anything a case says counts, unless what runs this has just run the
    // gate over this tree and it passed (`scripts/precommit.sh`).
    let passed = env::var("GATE_PASSED").is_ok_and(|said| said == "yes");
    let asked: &[(&str, Stage)] = if passed { &[] } else { &STAGES };
    let unplanted: Vec<(&str, Said)> = in_order_slots(
        SLOTS,
        asked,
        || (),
        |_, (name, stage)| (*name, stage(&clean, &setmm)),
    );
    let results = in_order_slots(
        SLOTS,
        &cases,
        || (),
        |_, case| outcome(case, &clean, &setmm),
    );
    for (name, said) in unplanted {
        assert!(
            said.green(),
            "the stage {name} is not green over the tree as it stands, so a planted defect proves nothing:\n{}{}",
            said.printed,
            said.complained
        );
    }
    let missed = results.iter().filter(|(_, missed)| *missed).count();
    let said: Vec<&str> = results.iter().map(|(line, _)| line.as_str()).collect();
    println!("{}", said.join("\n"));
    println!(
        "\n{} caught, {missed} missed, of {} planted defects",
        cases.len() - missed,
        cases.len()
    );
    assert_eq!(missed, 0, "{}", said.join("\n"));
}

/// Mathlib is not committed: over a tree whose Lean project has not
/// downloaded it, the Lean stage is red and says how to, where a stage that
/// skipped would call green what it had not looked at.
#[test]
fn the_lean_stage_is_red_without_mathlib() {
    let root = env::temp_dir().join(format!("parley-no-mathlib-{}", process::id()));
    fs::create_dir_all(root.join("lean")).unwrap();
    let said = lean_gate::accepted(&root);
    let _ = fs::remove_dir_all(&root);
    assert!(!said.green(), "the Lean stage is green with no Mathlib");
    assert!(
        said.complained.contains("Mathlib has not been downloaded")
            || said.complained.contains("lake is not installed"),
        "the Lean stage says {:?}",
        said.complained
    );
}
