//! Many Lean files checked by one run of Lean.
//!
//! Lean loads Mathlib each time it starts, which takes about two seconds,
//! where most of the files the build writes take a fraction of one to check.
//! Here the files are joined into one text, each after those it imports, and
//! Lean reads that text once. Nothing is compiled and nothing is written:
//! what comes back is what Lean refuses. Each file is put in a namespace, so
//! that it declares its theorem beside the compiled one of the same name, and
//! a name it cites is the joined file's where there is one and otherwise the
//! compiled one.
//!
//! The files share one list of imports, so a file that does not import what
//! it uses is not caught here; `lake build` catches it.

use std::collections::BTreeSet;

use super::build::lean::Made;
use crate::lean::names::path_of_module;

/// The namespace every joined file is put in.
const NAMESPACE: &str = "Joined";

/// Where a joined file stands in the text.
struct Place {
    /// The file, by its path from the root of the tree.
    path: String,
    /// The line of the text that is the file's first, from 1.
    first: usize,
}

/// Files of a build joined into one text.
pub struct Joined {
    pub text: String,
    /// Where each file stands, in order.
    places: Vec<Place>,
}

/// The line of a file a line of the joined text is.
pub struct At<'j> {
    pub path: &'j str,
    pub line: usize,
}

impl Joined {
    /// The files `paths` of `made`, joined, `modules` imported beside those
    /// they import.
    pub fn of(
        made: &Made,
        paths: &BTreeSet<String>,
        modules: &BTreeSet<String>,
    ) -> Joined {
        let order = in_import_order(made, paths);
        let mut outside: BTreeSet<&str> = modules.iter().map(String::as_str).collect();
        for path in &order {
            for module in made.imports.get(*path).into_iter().flatten() {
                if !paths.contains(&path_of_module(module)) {
                    outside.insert(module);
                }
            }
        }
        let mut lines: Vec<&str> = vec!["module"];
        let imports: Vec<String> = outside
            .iter()
            .map(|m| format!("public import {m}"))
            .collect();
        lines.extend(imports.iter().map(String::as_str));
        let (open, close) =
            (format!("namespace {NAMESPACE}"), format!("end {NAMESPACE}"));
        let mut places = Vec::new();
        for path in order {
            lines.push(&open);
            places.push(Place {
                path: path.to_string(),
                first: lines.len() + 1,
            });
            // A header's line is left blank, so that each line of the file
            // is as far below its first as it was.
            lines.extend(made.files[path].lines().map(|l| match header_line(l) {
                true => "",
                false => l,
            }));
            // The file's `public section`, which ends where the file does.
            lines.push("end");
            lines.push(&close);
        }
        Joined {
            text: lines.join("\n") + "\n",
            places,
        }
    }

    /// The file and the line of it that `line` of the text is; None for a
    /// line of no file, among the imports.
    pub fn at(&self, line: usize) -> Option<At<'_>> {
        let k = self.places.partition_point(|p| p.first <= line);
        let place = self.places.get(k.checked_sub(1)?)?;
        Some(At {
            path: &place.path,
            line: line - place.first + 1,
        })
    }
}

/// Whether a line of a generated file is of its header: `module`, or an
/// import.
fn header_line(line: &str) -> bool {
    line == "module" || line.starts_with("public import ")
}

/// `paths`, each after those of them it imports.
fn in_import_order<'p>(made: &Made, paths: &'p BTreeSet<String>) -> Vec<&'p String> {
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();
    let mut pending: Vec<&String> = paths.iter().collect();
    while !pending.is_empty() {
        let (ready, waiting): (Vec<&String>, Vec<&String>) =
            pending.iter().partition(|path| {
                made.imports
                    .get(**path)
                    .into_iter()
                    .flatten()
                    .all(|module| {
                        let import = path_of_module(module);
                        !paths.contains(&import) || placed.contains(&import)
                    })
            });
        assert!(
            !ready.is_empty(),
            "Lean files import each other round about"
        );
        placed.extend(ready.iter().map(|p| p.to_string()));
        out.extend(ready);
        pending = waiting;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn made() -> Made {
        let mut made = Made::default();
        for (module, imports, text) in [
            (
                "Parley.A",
                vec!["Mathlib.X", "Parley.B"],
                "module\n\npublic import Mathlib.X\npublic import Parley.B\n\npublic section\n\na\n",
            ),
            (
                "Parley.B",
                vec!["Mathlib.Y", "Parley.C"],
                "module\n\npublic import Mathlib.Y\npublic import Parley.C\n\npublic section\n\nb\n",
            ),
        ] {
            let path = path_of_module(module);
            made.files.insert(path.clone(), text.to_string());
            made.imports
                .insert(path, imports.into_iter().map(String::from).collect());
        }
        made
    }

    #[test]
    fn a_file_stands_after_what_it_imports_and_its_lines_are_found() {
        let made = made();
        let paths: BTreeSet<String> = made.files.keys().cloned().collect();
        let modules = BTreeSet::from(["Mathlib.Z".to_string()]);
        let joined = Joined::of(&made, &paths, &modules);
        assert!(joined.text.contains("public import Mathlib.Z\n"));
        let line_of = |text: &str| {
            joined
                .text
                .lines()
                .position(|l| l == text)
                .map(|k| k + 1)
                .unwrap()
        };
        assert!(line_of("b") < line_of("a"));
        let at = joined.at(line_of("a")).unwrap();
        assert_eq!((at.path, at.line), ("lean/Parley/A.lean", 8));
        let at = joined.at(line_of("b")).unwrap();
        assert_eq!((at.path, at.line), ("lean/Parley/B.lean", 8));
        assert!(joined.at(1).is_none());
        // What a file imports of the others is joined, and not imported.
        assert!(joined.text.contains("public import Parley.C\n"));
        assert!(!joined.text.contains("public import Parley.B\n"));
    }
}
