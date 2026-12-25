//! The elaborator reports things rather than assuming them.
//!
//! The checker reads the text; the elaborator builds a proof from it, and
//! where it cannot it may take the step as stated instead — the right answer
//! for a method it does not expand, and the wrong one for a defect somebody
//! has to fix. Each case takes the corpus, makes one edit, and requires that
//! elaborating one theorem fails with a message naming where. A case that
//! elaborates cleanly is the failure this is looking for: the defect was
//! swallowed.
//!
//! The corpus is read into memory once and each case edits it through an
//! overlay of its own. set.mm is read once for all of them. A theorem must
//! elaborate before the edit, or its case tests nothing, and that is asked
//! once per theorem.
//!
//! A defect the checker reports never reaches the elaborator: the build
//! refuses what the checker refuses, with the checker's own problem, and
//! those cases are in `planted_check/`. What is here is what only the
//! build can see.

use std::path::Path;

use indexmap::IndexMap;
use parley::metamath::elaborate::Options;
use parley::metamath::Library;
use parley::source::{Disk, Memory, Overlay, Source};
use parley::tools::build::{elaborate_one, library};

struct Case {
    name: &'static str,
    theorem: &'static str,
    file: &'static str,
    old: &'static str,
    new: &'static str,
    expect: &'static str,
    /// Where the message points, named by the text of that line rather than
    /// its number, so that a line added above it moves the case with it.
    at: Option<At>,
}

/// A line of a file, by text the line holds and no other line of the file
/// does, read after the case's edit.
struct At {
    file: &'static str,
    holding: &'static str,
}

impl Case {
    /// The case, its message pointing at the line of `file` holding
    /// `holding`.
    fn at(self, file: &'static str, holding: &'static str) -> Case {
        Case {
            at: Some(At { file, holding }),
            ..self
        }
    }

    /// What the message must contain: `path:line  message` where the case
    /// names a line, its message alone where it does not; or why the line
    /// it names cannot be found.
    fn wanted(&self, tree: &dyn Source) -> Result<String, String> {
        let Some(at) = &self.at else {
            return Ok(self.expect.to_string());
        };
        let text = tree
            .read_text(at.file)
            .map_err(|e| format!("{} does not read: {e}", at.file))?;
        let holding: Vec<usize> = text
            .lines()
            .enumerate()
            .filter(|(_, line)| line.contains(at.holding))
            .map(|(i, _)| i + 1)
            .collect();
        match holding.as_slice() {
            [line] => Ok(format!("{}:{line}  {}", at.file, self.expect)),
            _ => Err(format!(
                "{} lines of {} hold {:?}, where one must",
                holding.len(),
                at.file,
                at.holding
            )),
        }
    }
}

fn case(
    name: &'static str,
    theorem: &'static str,
    file: &'static str,
    old: &'static str,
    new: &'static str,
    expect: &'static str,
) -> Case {
    Case {
        name,
        theorem,
        file,
        old,
        new,
        expect,
        at: None,
    }
}

/// The corpus as it stands, with the files already elaborated, which a
/// theorem citing another reads for the order of what it pushes.
fn clean() -> Memory {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap()
}

/// What elaborating says, or None where it says nothing and builds.
fn run(tree: &dyn Source, theorem: &str, library: &Library) -> Option<String> {
    match elaborate_one(tree, theorem, library, Options::default()) {
        Ok(_) => None,
        Err(problem) => Some(problem.to_string()),
    }
}

#[test]
fn the_elaborator_reports_every_planted_defect() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let library = library(root, None).expect(
        "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
    );
    let clean = clean();
    let planted = cases();
    let mut healthy: IndexMap<&str, Option<String>> = IndexMap::new();
    let mut said = Vec::new();
    let mut missed = 0;
    for case in &planted {
        let before = healthy
            .entry(case.theorem)
            .or_insert_with(|| run(&clean, case.theorem, &library));
        if let Some(why) = before {
            said.push(format!(
                "  SETUP FAILED  {}\n      {} does not elaborate before the edit: {why}",
                case.name, case.theorem
            ));
            missed += 1;
            continue;
        }
        let mut tree = Overlay::new(&clean);
        let text = tree.read_text(case.file).unwrap();
        if !text.contains(case.old) {
            said.push(format!(
                "  SETUP FAILED  {}\n      anchor not found in {}",
                case.name, case.file
            ));
            missed += 1;
            continue;
        }
        let edited = text.replacen(case.old, case.new, 1);
        tree.write(case.file, edited.into_bytes());
        let wanted = match case.wanted(&tree) {
            Ok(wanted) => wanted,
            Err(why) => {
                said.push(format!("  SETUP FAILED  {}\n      {why}", case.name));
                missed += 1;
                continue;
            }
        };
        match run(&tree, case.theorem, &library) {
            None => {
                said.push(format!(
                    "  NOT CAUGHT    {}\n      it elaborated: the defect was taken as stated",
                    case.name
                ));
                missed += 1;
            }
            Some(got) if got.contains(&wanted) => {
                said.push(format!("  caught        {}", case.name));
            }
            Some(got) => {
                let got: String = got.chars().take(160).collect();
                said.push(format!(
                    "  NOT CAUGHT    {}\n      expected {wanted:?}\n      got      {got:?}",
                    case.name
                ));
                missed += 1;
            }
        }
    }
    println!("{}", said.join("\n"));
    println!(
        "\n{} caught, {missed} missed, of {} planted defects",
        planted.len() - missed,
        planted.len()
    );
    assert_eq!(missed, 0, "{}", said.join("\n"));
}

/// A step the checker accepts and the build cannot prove is the build's to
/// fix, and is reported as one: with the route that proves a defined
/// function's type from its rule turned off, the type a-define-filling's
/// step 2 cites value-at-one for is left unproved, and the build says so
/// as a gap rather than as a fault in the page. With the route on, the
/// theorem builds.
#[test]
fn a_step_the_build_cannot_prove_is_a_gap() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let library = library(root, None).expect(
        "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
    );
    let clean = clean();
    let name = "tests/elaborator/a-define-filling-a-cited-function/a-define-filling-a-cited-function";
    let built = elaborate_one(&clean, name, &library, Options::default());
    assert!(built.is_ok(), "{name} does not build with every route on");
    let off = Options {
        map_types_off: true,
        ..Options::default()
    };
    let said = match elaborate_one(&clean, name, &library, off) {
        Ok(_) => panic!("{name} builds without the route that proves its type"),
        Err(problem) => problem.to_string(),
    };
    assert!(
        said.contains("the build cannot yet prove this, which the checker accepts")
            && said.contains("t : ℕ → ℝ"),
        "{said}"
    );
}

/// An obtain takes its "there is" from the group of the cited record the
/// checker found it in. No library record says one in a second group, so
/// this one is planted: a first group that is `subset-self`, and a second
/// that a set of a size above 0 has a member, `hashgt0elex`, which asks
/// that X is a set and that its size is above 0, which a proof obtains
/// from.
#[test]
fn an_obtain_from_a_records_second_group_builds() {
    const RECORD: &str = "
mundane theorem subset-self-then-nonempty
  let X be a set                                                      (H1)
  then        X ⊆ X
  assume |X| > 0                                                      (H2)
  then        there is a ∈ X
  metamath-proof ssid, hashgt0elex with V := X
  metamath-hypotheses hashgt0elex: none, H2
  lean-proof  not yet implemented
";
    const PROOF: &str =
        "import mundane theorem    stdlib/counting/subset-self-then-nonempty

theorem an-obtain-from-a-second-group
  let A be a set                                                      (H1)
  assume |A| = 1                                                      (H2)
  then there is a ∈ A

1.  |A| > 0
    calculation
      |A| = 1     H2
          > 0     arithmetic

2.  a ∈ A
    obtain a: mun:subset-self-then-nonempty X := A, from 1

3.  There is a ∈ A.
    exhibit, from 2
";
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let library = library(root, None).expect(
        "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
    );
    let clean = clean();
    let mut tree = Overlay::new(&clean);
    let records = "corpus/stdlib/counting.records";
    let text = tree.read_text(records).unwrap() + RECORD;
    tree.write(records, text.into_bytes());
    tree.write(
        "tests/elaborator/an-obtain-from-a-second-group.proof",
        PROOF.as_bytes().to_vec(),
    );
    let name =
        "tests/elaborator/an-obtain-from-a-second-group/an-obtain-from-a-second-group";
    match elaborate_one(&tree, name, &library, Options::default()) {
        Ok(built) => assert!(built.text.contains("hashgt0elex"), "{}", built.text),
        Err(problem) => panic!("{name} does not build: {problem}"),
    }
}

fn cases() -> Vec<Case> {
    vec![
        // A gap in the database rather than in the text, reported at the line
        // that wrote the notation.
        case(
            "take away a metamath-builds the corpus writes",
            "proofs/wiedijk/cantor/cantor",
            "corpus/db/notation.records",
            "\n  metamath-builds _1 cpw",
            "",
            "notation 'powerset' has no metamath-builds field",
        ),
        // A database defect rather than a text one, and on an item rather than
        // a notation: the metamath-proof names a lemma that proves the other
        // `then` group, so the step's own group has nothing behind it. The
        // checker reads no set.mm, so the page it accepts is a gap in the
        // build.
        case(
            "name the wrong clause in a definition's metamath-proof",
            "proofs/wiedijk/triangle-inequality/abs-bounds",
            "corpus/stdlib/numbers.records",
            "  metamath-proof absid, absnid\n  metamath-hypotheses absid: H1, premise; absnid: H1, premise\n",
            "  metamath-proof absid, absid\n  metamath-hypotheses absid: H1, premise\n",
            "the build cannot yet prove this, which the checker accepts: absid, which stdlib/numbers/abs names, does not give",
        )
        .at("proofs/wiedijk/triangle-inequality.proof", "2.6.  |x| = −x"),
        // Each part of what the claim asks of the witness is one of the
        // metamath-proof's lemmas, and a part none of them reaches is the
        // metamath-proof failing, not something to take as stated.
        case(
            "leave out the lemma saying the supremum is least",
            "proofs/wiedijk/reals-uncountable/decimal-number",
            "corpus/stdlib/calculus.records",
            "  metamath-proof suprcl, suprub, suprleub with c := sup S\n  metamath-hypotheses suprleub: H1, H2, H3, premise; suprub: H1, H2, H3, premise\n",
            "  metamath-proof suprcl, suprub with c := sup S\n  metamath-hypotheses suprub: H1, H2, H3, premise\n",
            "axi:stdlib/calculus/completeness's metamath-proof names suprcl, suprub, and none of them reaches what step 12 obtains",
        ),
        // A metamath-proof is where the claim lands, and a variable bound to
        // the wrong name makes it land somewhere else. That is reported, not
        // assumed: with the size bound to the set, the lemma asks that the
        // set is in ℕ₀, which the entry for H3 does not give.
        case(
            "bind a metamath-proof variable to the wrong name",
            "proofs/wiedijk/subsets/subsets-count",
            "corpus/stdlib/counting.records",
            "  metamath-proof hashdifsnp1 with V := X, N := a, Y := k",
            "  metamath-proof hashdifsnp1 with V := X, N := a, Y := X",
            "hashdifsnp1 (hashdifsnp1) asks ( s e. _V /\\ t e. s /\\ s e. NN0 ), which",
        ),
        // A definition with no pair for its letter is about the proof's
        // letter of the same name (`SYNTAX.md`). The page has an f, so
        // `def:differentiable-at` with no pair is read of f; the claim is
        // that F is differentiable.
        case(
            "leave out the value a definition is folded of",
            "tests/elaborator/a-define-folded-of-another-letter/differentiable-under-another-name",
            "tests/elaborator/a-define-folded-of-another-letter.proof",
            "    def:differentiable-at f := F, c := x, from H4",
            "    def:differentiable-at c := x, from H4",
            "def:differentiable-at is about f, and the step gives f no value and is about F; write it, as f := F",
        ),
        // A metamath-proof naming a lemma the library as built does not
        // hold, as one added to corpus/metamath-bridges/ before a whole build has
        // written it, is said where the item is cited, and the build goes on.
        case(
            "a metamath-proof naming a lemma the library does not hold",
            "tests/stdlib/sums/sum-empty-range",
            "corpus/stdlib/sums.records",
            "  metamath-proof metamath-bridges/ranges/gfsum0\n",
            "  metamath-proof metamath-bridges/ranges/gfsumnone\n",
            "mun:stdlib/sums/sum-empty-range's metamath-proof names gfsumnone, which neither set.mm nor proved.mm as built holds",
        ),
    ]
}
