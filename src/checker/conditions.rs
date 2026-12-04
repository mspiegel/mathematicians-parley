//! What each partial operation asks of its holes to have a value: the
//! `condition` field of its notation or function record (`DATABASE.md`),
//! read once for the run as a formula over the holes `_1`, `_2`, ….

use indexmap::IndexMap;

use crate::corpus::records::CONDITION;
use crate::corpus::{Record, RecordKind};
use crate::formula::notation_id::Spelling;
use crate::formula::page::{self, Written};
use crate::formula::{Grammar, Node, Sort, Sorts};
use crate::matching::free_names;
use crate::outcome::Problem;
use crate::targets::split_entries;

/// The entry of a pattern that asks nothing of its holes.
const NONE: &str = "none";

/// Each partial operation's condition, a formula whose free names are the
/// operation's holes, `_1` for the first.
#[derive(Clone, Debug, Default)]
pub struct Conditions {
    /// By the spelling of the pattern that writes the operation: `/` of
    /// the multiplicative notation, and not its `·`.
    pub operations: IndexMap<Spelling, Node>,
    /// By the library function's name: `ln`.
    pub functions: IndexMap<String, Node>,
}

/// The conditions the records state, and a problem for each that does not
/// read: an entry count other than the record's pattern count, a formula
/// that does not read, or one writing a name that is not a hole of its
/// operation.
pub fn read(records: &[Record], g: &Grammar) -> (Conditions, Vec<Problem>) {
    let mut out = Conditions::default();
    let mut problems = Vec::new();
    for r in records {
        let Some(said) = r.field(CONDITION) else {
            continue;
        };
        let line = r.lines.get(CONDITION).copied().unwrap_or(r.line);
        let holes = hole_sorts(r);
        match r.kind {
            RecordKind::Notation => {
                let entries = split_entries(said);
                let patterns: Vec<Spelling> = g
                    .notations
                    .iter()
                    .filter(|n| n.name == r.name)
                    .map(|n| Spelling::new(n.key_id, n.literal_id))
                    .collect();
                if entries.len() != patterns.len() {
                    problems.push(Problem::new(
                        &r.path,
                        line,
                        format!(
                            "notation {} gives {} conditions and has {} patterns",
                            r.name,
                            entries.len(),
                            patterns.len()
                        ),
                    ));
                    continue;
                }
                for (entry, spelling) in entries.into_iter().zip(patterns) {
                    if entry.trim() == NONE {
                        continue;
                    }
                    match one(r, entry, line, &holes, g) {
                        Ok(node) => {
                            out.operations.insert(spelling, node);
                        }
                        Err(p) => problems.push(p),
                    }
                }
            }
            RecordKind::Definition if r.is_function() => {
                match one(r, said, line, &holes, g) {
                    Ok(node) => {
                        out.functions.insert(r.name.clone(), node);
                    }
                    Err(p) => problems.push(p),
                }
            }
            _ => problems.push(Problem::new(
                &r.path,
                line,
                format!(
                    "{} is not an operation, and only an operation's record states a condition",
                    r.name
                ),
            )),
        }
    }
    (out, problems)
}

/// Each hole's name and sort, by the record's `sort` field: `number,
/// number → number` gives `_1` and `_2` numbers.
fn hole_sorts(r: &Record) -> Sorts {
    let Some(sort) = r.field("sort") else {
        return Sorts::new();
    };
    let taken = sort.split_once('→').map_or(sort, |(taken, _)| taken);
    split_entries(taken)
        .into_iter()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .enumerate()
        .map(|(i, s)| (format!("_{}", i + 1), Sort::of(s)))
        .collect()
}

/// One entry read, with every name it writes a hole of the operation.
fn one(
    r: &Record,
    entry: &str,
    line: usize,
    holes: &Sorts,
    g: &Grammar,
) -> Result<Node, Problem> {
    let written = Written::new(entry.trim(), &r.path, line);
    let node = page::condition(&written, g, holes)?;
    let strays: Vec<String> = free_names(&node, &g.binders())
        .into_iter()
        .filter(|name| !holes.contains_key(name))
        .collect();
    if !strays.is_empty() {
        return Err(Problem::new(
            &r.path,
            line,
            format!(
                "{}'s condition {:?} writes {}, which is not one of its holes",
                r.name,
                entry.trim(),
                strays.join(", ")
            ),
        ));
    }
    Ok(node)
}
