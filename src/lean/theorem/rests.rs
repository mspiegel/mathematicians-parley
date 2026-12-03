//! What each proof the writer writes for a step or a requires line rests
//! on, and the check that it is only what the page lets it rest on
//! (`CheckedTheorem::rests_on`), as the Metamath build checks its proofs
//! (`ELABORATION.md`, R1 and R2).

use std::collections::BTreeSet;

use super::super::doc;
use super::Proof;
use crate::checker::record::{requires_label, Resting, Unnamed};
use crate::checker::CheckedTheorem;
use crate::corpus::Theorem;
use crate::outcome::{Checked, Problem};

/// The page lines one proof the writer wrote uses.
pub(super) struct Rested {
    /// The step, by its index.
    step: usize,
    /// The requires line proved, by the page line it is on; None for a
    /// sentence of the step's claim.
    requires: Option<usize>,
    /// Each line it uses.
    used: BTreeSet<UsedLine>,
}

/// A page line a proof uses, by the reference that names it, and the
/// sentence of it; None for a line of one sentence.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct UsedLine {
    line: String,
    sentence: Option<usize>,
}

impl Proof<'_> {
    /// Notes the page lines `proof`, written for step `step`'s claim or for
    /// its requires line on page line `requires`, uses: each line in scope
    /// whose proof the writer recorded (`trees`, `named`) that it writes.
    pub(super) fn note_rested(
        &mut self,
        step: usize,
        requires: Option<usize>,
        proof: &doc::Proof,
    ) {
        let refers = proof.refers();
        let letters: BTreeSet<&str> = refers
            .terms
            .iter()
            .filter_map(|t| match &t.kind {
                doc::TermKind::Letter(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let mut used = BTreeSet::new();
        for (key, sentences) in &self.trees {
            let line = super::kinds::page_line(key);
            let one = sentences.len() == 1 || line != key;
            for s in sentences {
                let named = s.name.as_deref().is_some_and(|n| letters.contains(n));
                if named || refers.terms.iter().any(|t| **t == s.proof) {
                    used.insert(UsedLine {
                        line: line.to_string(),
                        sentence: (!one).then_some(s.at),
                    });
                }
            }
        }
        // A line `trees` holds is read there, by the checker's count of its
        // sentences; `named` counts only those Lean states, and holds the
        // lines that are no sentences in scope, a define's equation.
        for (line, names) in self
            .named
            .iter()
            .filter(|(l, _)| !self.trees.contains_key(*l))
        {
            let one = names.len() == 1;
            for (k, name) in names.iter().enumerate() {
                if letters.contains(name.as_str()) {
                    used.insert(UsedLine {
                        line: line.clone(),
                        sentence: (!one).then_some(k),
                    });
                }
            }
        }
        self.rested.push(Rested {
            step,
            requires,
            used,
        });
    }
}

/// Each proof `rested` notes rests only on what the record lets it: the
/// lines its step or requires line names (`RestsOn::steps`, `requires`),
/// the step's own lines, the theorem's sorts, and what the step rests on
/// without naming it (`RestsOn::unnamed`). One resting on any other line
/// is a defect, as in the Metamath build.
pub(super) fn rests_checked(
    thm: &Theorem,
    rec: &CheckedTheorem,
    rested: &[Rested],
) -> Checked<()> {
    for r in rested {
        let step = &thm.steps[r.step];
        let named = match r.requires {
            Some(line) => rec.rests_on.requires.get(&line),
            None => rec.rests_on.steps.get(r.step),
        };
        let mut whole: BTreeSet<String> = rec.rests_on.sorts.clone();
        whole.extend(step.number.number().map(|n| n.to_string()));
        for resting in named.into_iter().flatten() {
            match resting {
                Resting::Named(line) => {
                    whole.insert(line.clone());
                }
                Resting::Requires(line) => {
                    whole.insert(requires_label(*line));
                }
                Resting::Assumes(number) => whole.extend(
                    thm.steps
                        .iter()
                        .filter(|s| s.number.to_string() == *number)
                        .flat_map(|s| s.openers.iter().map(|o| o.label.clone())),
                ),
                Resting::Unlabelled(_) => {}
            }
        }
        let unnamed = rec.rests_on.unnamed.get(r.step);
        let extra = r
            .used
            .iter()
            .find(|u| !whole.contains(&u.line) && !unnamed_covers(unnamed, u));
        if let Some(extra) = extra {
            let (what, line) = match r.requires {
                Some(line) => ("the requires line".to_string(), line),
                None => (format!("step {}", step.number), step.line),
            };
            return Err(Problem::new(
                &thm.path,
                line,
                format!(
                    "{what}'s Lean proof rests on {}, which it does not name",
                    extra.line
                ),
            ));
        }
    }
    Ok(())
}

/// Whether what a step rests on without naming it holds `used`: the line,
/// or the sentence of it used.
fn unnamed_covers(unnamed: Option<&BTreeSet<Unnamed>>, used: &UsedLine) -> bool {
    unnamed.into_iter().flatten().any(|n| {
        n.line == used.line
            && (n.sentence.is_none()
                || used.sentence.is_none()
                || n.sentence == used.sentence)
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::checker::{checked_where, CheckedCorpus};
    use crate::source::Disk;

    const HERON: &str = "proofs/wiedijk/heron/heron";

    fn read(name: &str) -> CheckedCorpus {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        match checked_where(&Disk::new(root.to_path_buf()), |n| n == name) {
            Ok(read) => read,
            Err(said) => panic!("the corpus does not check:\n{}", said.complained),
        }
    }

    /// Step 3 of Heron's formula, "algebra, from 2", as a proof resting on
    /// the lines `used`.
    fn step_3_resting_on(used: &[&str]) -> Checked<()> {
        let read = read(HERON);
        let thm = read
            .corpus
            .theorems
            .iter()
            .find(|t| t.qualified() == HERON)
            .expect("Heron's formula is in the corpus");
        let step = thm
            .steps
            .iter()
            .position(|s| s.number.to_string() == "3")
            .expect("Heron's formula has a step 3");
        let rested = Rested {
            step,
            requires: None,
            used: used
                .iter()
                .map(|l| UsedLine {
                    line: l.to_string(),
                    sentence: None,
                })
                .collect(),
        };
        rests_checked(thm, &read.theorems[HERON], &[rested])
    }

    #[test]
    fn a_step_resting_on_the_line_it_names_is_accepted() {
        assert!(step_3_resting_on(&["2"]).is_ok());
    }

    #[test]
    fn a_step_resting_on_a_line_it_does_not_name_is_refused() {
        let refused = step_3_resting_on(&["2", "1"]).expect_err("step 3 names only 2");
        assert!(
            refused
                .to_string()
                .contains("rests on 1, which it does not name"),
            "{refused}"
        );
    }
}
