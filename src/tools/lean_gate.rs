//! The gate's Lean stages.
//!
//! The first asks whether every Lean file in the tree is what a fresh
//! `parley build lean` makes, and needs no Lean. The second asks Lean: it
//! builds `lean/` with `lake build`, and reports each error against the
//! theorem and the step of the page its line was written for. It then
//! reads back what Lean proved, through lean4export: each statement does
//! the page's arithmetic in a type that computes as the page does
//! (`lean::readback`), and each rests on no axiom beyond Lean's own, so a
//! proof left as `sorry` is red. Mathlib is not committed; where it has not
//! been downloaded the second stage is red and says how to download it,
//! since a stage that skipped would call green what it had not looked at.

use std::path::Path;
use std::process::Command;

use super::build::lean::{failures_said, make, Failure, Made};
use super::lean_joined::{At, Joined};
use crate::checker;
use crate::lean::export::{Export, STANDARD_AXIOMS};
use crate::lean::lake;
use crate::lean::modules::{ModuleTable, TABLE};
use crate::lean::names::path_of_module;
use crate::lean::readback::differences;
use crate::lean::theorem::Spot;
use crate::outcome::Problem;
use crate::said::Said;
use crate::source::{Disk, Source};
use crate::threads::threads;
use crate::tools::build::lean::LIBRARY;
use std::collections::BTreeSet;
use std::io::{self, Write};
use std::process::Stdio;
use std::sync::{Mutex, PoisonError};

/// The Lean project, under the root of the tree.
const PROJECT: &str = "lean";

/// One `lake` at a time in the project: two at once contend for the git
/// lock of its packages, and one fails.
static LAKE: Mutex<()> = Mutex::new(());

/// lean4export, as Lake builds it, from the Lean project.
const EXPORTER: &str = ".lake/packages/lean4export/.lake/build/bin/lean4export";

/// A problem that stops the build, as the gate says it.
fn refused(problem: Problem) -> Said {
    Said {
        printed: String::new(),
        complained: format!("{problem}\n"),
        status: 2,
    }
}

/// What the Lean build makes of the tree, or what stops it.
fn made(source: &dyn Source) -> Result<Made, Said> {
    let made = made_as_far_as_the_table(source)?;
    // The gate asks Lean nothing: a module the table lacks would change
    // the files a fresh build writes.
    match unanswered(&made) {
        None => Ok(made),
        Some(why) => Err(refused(Problem::new(TABLE, 1, why))),
    }
}

/// What the Lean build makes of the tree with the table as it stands,
/// whether or not the table answers every lookup.
fn made_as_far_as_the_table(source: &dyn Source) -> Result<Made, Said> {
    let checked = checker::checked(source)?;
    let table = ModuleTable::read(source).map_err(refused)?;
    make(&checked, &table).map_err(refused)
}

/// The first lookup the table does not answer, as what to do; None where
/// it answers all.
fn unanswered(made: &Made) -> Option<String> {
    made.unanswered.first().map(|l| {
        format!(
            "the table has no modules for the {} `{}`: run parley build lean",
            l.kind(),
            l.key()
        )
    })
}

/// Every Lean file in the tree is what a fresh build makes, and nothing the
/// build does not make is left in the generated part of `lean/`.
pub fn fresh(root: &Path) -> Said {
    fresh_in(&Disk::new(root.to_path_buf()))
}

/// `fresh` of a tree a source holds, which a planted-defect test edits in
/// memory.
pub fn fresh_in(source: &dyn Source) -> Said {
    let made = match made_as_far_as_the_table(source) {
        Ok(made) => made,
        Err(said) => return said,
    };
    let mut said = Said::default();
    // A lookup the table does not answer is a file a fresh build writes
    // otherwise, as one that differs is: said with the rest.
    if let Some(why) = unanswered(&made) {
        said.complained += &format!("{}:1  {why}\n", TABLE);
    }
    for (path, text) in &made.files {
        match source.read_text(path) {
            Ok(have) if have == *text => {}
            Ok(_) => {
                said.complained +=
                    &format!("{path} differs from what a fresh build makes\n")
            }
            Err(_) => said.complained += &format!("{path} is not in the tree\n"),
        }
    }
    let generated = source
        .files()
        .into_iter()
        .filter(|f| f.starts_with("lean/Parley/") && f.ends_with(".lean"));
    for path in generated {
        if !made.files.contains_key(&path) {
            said.complained += &format!("{path} is no longer made by the build\n");
        }
    }
    // Every theorem of the corpus is built in Lean, as in Metamath: what
    // fails the build fails the gate.
    said.complained += &failures_said(&made.failures());
    if !said.complained.is_empty() {
        said.printed += "run parley build lean\n";
        said.status = 1;
    }
    said.printed += &format!("{} files\n", made.files.len());
    said
}

/// Whether Lean and Mathlib are where the build needs them; what to do
/// where they are not.
fn ready(project: &Path) -> Result<(), String> {
    let lake = Command::new("lake").arg("--version").output();
    if !lake.is_ok_and(|o| o.status.success()) {
        return Err(
            "lake is not installed: install elan, which installs it".to_string()
        );
    }
    let mathlib =
        project.join(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean");
    if !mathlib.exists() {
        return Err(format!(
            "Mathlib has not been downloaded: run `lake exe cache get` in {}",
            project.display()
        ));
    }
    Ok(())
}

/// Lean accepts every file, and each statement it proved is the page's,
/// on Lean's own axioms.
pub fn accepted(root: &Path) -> Said {
    let mut said = Said::default();
    let project = root.join(PROJECT);
    if let Err(why) = ready(&project) {
        said.complained = format!("{why}\n");
        said.status = 1;
        return said;
    }
    let source = Disk::new(root.to_path_buf());
    let made = match made(&source) {
        Ok(made) => made,
        Err(said) => return said,
    };
    let build = lake(&project, threads()).arg("build").output();
    let build = match build {
        Ok(out) => out,
        Err(e) => {
            said.complained = format!("lake build did not run: {e}\n");
            said.status = 1;
            return said;
        }
    };
    let output = format!(
        "{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let refused = refusals(&output, &made);
    for r in &refused {
        said.complained += &format!("{}\n", r.said);
    }
    if !build.status.success() && refused.is_empty() {
        said.complained += "lake build failed:\n";
        said.complained += &output;
        said.status = 1;
        return said;
    }
    let failed =
        with_dependents(refused.iter().map(|r| r.module.clone()).collect(), &made);
    if failed.is_empty() {
        said.printed += &format!("Lean accepts all {} files\n", made.files.len());
    } else {
        said.printed += &format!(
            "Lean refuses {} of {} files\n",
            failed.len(),
            made.files.len()
        );
        said.status = 1;
    }
    // What Lean accepted is read back, whatever it refused.
    let checked: Vec<&String> = made
        .statements
        .keys()
        .filter(|decl| !failed.contains(module_of_decl(decl)))
        .collect();
    match read_back(&project, &made, &checked, threads()) {
        Ok(lines) if lines.is_empty() => {
            said.printed += &format!(
                "each of {} statements read back does the page's arithmetic, on Lean's own axioms\n",
                checked.len()
            );
        }
        Ok(lines) => {
            for l in lines {
                said.complained += &format!("{l}\n");
            }
            said.status = 1;
        }
        Err(why) => {
            said.complained += &format!("{why}\n");
            said.status = 1;
        }
    }
    said
}

/// `accepted` of the Lean files a planted-defect test edited, each checked
/// against what the tree has built (`lake env lean`, the file read from
/// stdin) and every error and `sorry` said against the page; a full `lake
/// build` of the tree for each case would take most of an hour.
pub fn accepted_edited(source: &dyn Source, edited: &[String]) -> Said {
    let mut said = Said::default();
    let project = source.root().join(PROJECT);
    if let Err(why) = ready(&project) {
        said.complained = format!("{why}\n");
        said.status = 1;
        return said;
    }
    let made = match made(source) {
        Ok(made) => made,
        Err(said) => return said,
    };
    let lean_files: Vec<&String> = edited
        .iter()
        .filter(|f| f.starts_with("lean/Parley/") && f.ends_with(".lean"))
        .collect();
    let mut refused = Vec::new();
    for file in &lean_files {
        let Ok(text) = source.read_text(file) else {
            said.complained += &format!("{file} is not in the tree\n");
            said.status = 1;
            continue;
        };
        let run = match lean_reads(&project, &text, threads()) {
            Ok(run) => run,
            Err(e) => {
                said.complained += &format!("lean did not run on {file}: {e}\n");
                said.status = 1;
                continue;
            }
        };
        let place = |line| Some(At { path: file, line });
        refused.extend(refusals(&as_built_by_lake(&run.output, place), &made));
    }
    for r in &refused {
        said.complained += &format!("{}\n", r.said);
    }
    if refused.is_empty() {
        said.printed +=
            &format!("Lean accepts the {} files edited\n", lean_files.len());
    } else {
        said.status = 1;
    }
    said
}

/// What Lean said of a text, and whether it accepted it.
struct Run {
    output: String,
    accepted: bool,
}

/// Lean over `text`, read from stdin in the project, on `threads` threads,
/// every error of it reported.
fn lean_reads(project: &Path, text: &str, threads: usize) -> io::Result<Run> {
    let _one = LAKE.lock().unwrap_or_else(PoisonError::into_inner);
    let mut child = lake(project, threads)
        .args(["env", "lean", "-DmaxErrors=100000", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(text.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    Ok(Run {
        output: format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
        accepted: out.status.success(),
    })
}

/// What Lean said of files joined into one text.
pub struct JoinedRun {
    /// Each thing it refused, said against the page.
    pub refused: Vec<String>,
    /// The text, and all Lean said of it, which a refusal is read against.
    pub text: String,
    pub output: String,
}

/// Lean over the files `paths` of `made`, joined (`lean_joined`), against
/// what the tree at `root` has compiled (`compiled`), Lean on `threads`
/// threads. `modules` are imported beside those the files import.
pub fn accepted_joined(
    root: &Path,
    made: &Made,
    paths: &BTreeSet<String>,
    modules: &BTreeSet<String>,
    threads: usize,
) -> Result<JoinedRun, String> {
    let joined = Joined::of(made, paths, modules);
    let run = lean_reads(&root.join(PROJECT), &joined.text, threads)
        .map_err(|e| format!("lean did not run: {e}"))?;
    let place = |line| joined.at(line);
    let refused: Vec<String> = refusals(&as_built_by_lake(&run.output, place), made)
        .into_iter()
        .map(|r| r.said)
        .collect();
    if !run.accepted && refused.is_empty() {
        return Err(format!("lean failed and refused no file:\n{}", run.output));
    }
    Ok(JoinedRun {
        refused,
        text: joined.text,
        output: run.output,
    })
}

/// `parley evaluate lean [name …]`: Lean over every Lean file of the tree at
/// `root`, or, where `wanted` names theorems, over each one's file and those
/// it imports, all read in one run, joined (`accepted_joined`), each refusal
/// said against the page. Nothing is written. The tree's files are to be what
/// a build makes, since a refusal is placed on the page by what the build
/// knows of each line.
pub fn evaluate(root: &Path, wanted: &[&str]) -> Said {
    let stopped = |why: String| Said {
        printed: String::new(),
        complained: format!("{why}\n"),
        status: 2,
    };
    let source = Disk::new(root.to_path_buf());
    let made = match made(&source) {
        Ok(made) => made,
        Err(said) => return said,
    };
    let stale = made
        .files
        .iter()
        .find(|(path, text)| source.read_text(path).ok().as_ref() != Some(*text));
    if let Some((path, _)) = stale {
        return stopped(format!(
            "{path} is not what a build makes: run parley build lean"
        ));
    }
    let failures: Vec<Failure> = made
        .failures()
        .into_iter()
        .filter(|f| wanted.is_empty() || wanted.iter().any(|w| *w == f.name))
        .collect();
    let mut paths = BTreeSet::new();
    if wanted.is_empty() {
        // `lean/Parley.lean` states nothing: it imports the rest.
        paths.extend(
            made.files
                .keys()
                .filter(|p| p.starts_with("lean/Parley/"))
                .cloned(),
        );
    }
    for name in wanted {
        match made.origins.iter().find(|(_, o)| o.theorem == *name) {
            Some((path, _)) => paths.extend(with_imports(&made, path)),
            None if failures.iter().any(|f| f.name == *name) => {}
            None => return stopped(format!("the Lean build makes no theorem {name}")),
        }
    }
    if let Err(why) = lake_built(root, &[LIBRARY], threads()) {
        return stopped(why);
    }
    // A file that imports the whole of Mathlib is read apart, or every other
    // would be read with it.
    let (whole, parts): (BTreeSet<String>, BTreeSet<String>) =
        paths.into_iter().partition(|path| {
            made.imports
                .get(path)
                .is_some_and(|i| i.iter().any(|m| m == "Mathlib"))
        });
    let mut refused = Vec::new();
    for read in [&parts, &whole].into_iter().filter(|r| !r.is_empty()) {
        match accepted_joined(root, &made, read, &BTreeSet::new(), threads()) {
            Ok(run) => refused.extend(run.refused),
            Err(why) => return stopped(why),
        }
    }
    let mut said = Said {
        printed: format!(
            "{} Lean files read, {} refusals, {} build failures\n",
            parts.len() + whole.len(),
            refused.len(),
            failures.len()
        ),
        ..Said::default()
    };
    said.complained = failures_said(&failures);
    for r in &refused {
        said.complained += &format!("{r}\n");
    }
    said.status = i32::from(!said.complained.is_empty());
    said
}

/// `path` and every file of the build it imports, through those it imports.
fn with_imports(made: &Made, path: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::from([path.to_string()]);
    let mut pending = vec![path.to_string()];
    while let Some(at) = pending.pop() {
        for module in made.imports.get(&at).into_iter().flatten() {
            let import = path_of_module(module);
            if made.files.contains_key(&import) && out.insert(import.clone()) {
                pending.push(import);
            }
        }
    }
    out
}

/// Every Lean file of the tree at `root` compiled, as a text read against
/// them needs, Lean on `threads` threads.
pub fn compiled(root: &Path, threads: usize) -> Result<(), String> {
    lake_built(root, &[], threads)
}

/// `lake build` of `targets`, or of everything where there are none, Lean
/// on `threads` threads.
pub fn lake_built(root: &Path, targets: &[&str], threads: usize) -> Result<(), String> {
    let project = root.join(PROJECT);
    ready(&project)?;
    let out = lake(&project, threads)
        .arg("build")
        .args(targets)
        .output()
        .map_err(|e| format!("lake build did not run: {e}"))?;
    match out.status.success() {
        true => Ok(()),
        false => Err(format!(
            "lake build failed:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )),
    }
}

/// A message's kind, error or warning, and what follows it: Lean names the
/// kind alone, `error: …`, or with a code, `error(lean.unknownIdentifier):
/// …`. None of a line that is neither.
fn message_kind(message: &str) -> Option<(&'static str, &str)> {
    ["error", "warning"].into_iter().find_map(|kind| {
        let rest = message.strip_prefix(kind)?;
        let (code, said) = rest.split_once(": ")?;
        (code.is_empty() || (code.starts_with('(') && code.ends_with(')')))
            .then_some((kind, said))
    })
}

/// Lean's messages of a text read from stdin, `<stdin>:15:4: error: …`, as
/// `lake build` writes them of a file, `error: Parley/…/X.lean:15:4: …`,
/// which `refusals` reads. `place` gives the file and line that a line of
/// the text is; a message of a line of no file keeps no place.
fn as_built_by_lake<'p>(
    output: &str,
    place: impl Fn(usize) -> Option<At<'p>>,
) -> String {
    let mut out = String::new();
    for line in output.lines() {
        let Some(rest) = line.strip_prefix("<stdin>:") else {
            out.push_str(line);
            out.push('\n');
            continue;
        };
        let mut parts = rest.splitn(3, ':');
        let (Some(at), Some(col), Some(message)) =
            (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let Some((kind, said)) = message_kind(message.trim_start()) else {
            continue;
        };
        match at.parse().ok().and_then(&place) {
            Some(at) => {
                let file = at.path.trim_start_matches(&format!("{PROJECT}/"));
                out.push_str(&format!("{kind}: {file}:{}:{col}: {said}\n", at.line));
            }
            None => out.push_str(&format!("{kind}: {said}\n")),
        }
    }
    out
}

/// The modules refused, with every module that imports one of them, which
/// Lean could not build either.
fn with_dependents(mut failed: BTreeSet<String>, made: &Made) -> BTreeSet<String> {
    // Each file's module, and the modules the build gave it to import.
    let imports: Vec<(String, Vec<String>)> = made
        .imports
        .iter()
        .map(|(path, imported)| {
            let module = path
                .trim_start_matches(&format!("{PROJECT}/"))
                .trim_end_matches(".lean")
                .replace('/', ".");
            (module, imported.clone())
        })
        .collect();
    loop {
        let more: Vec<String> = imports
            .iter()
            .filter(|(m, i)| {
                !failed.contains(m) && i.iter().any(|x| failed.contains(x))
            })
            .map(|(m, _)| m.clone())
            .collect();
        if more.is_empty() {
            return failed;
        }
        failed.extend(more);
    }
}

/// The module a declaration is in: its name without its last part.
fn module_of_decl(decl: &str) -> &str {
    decl.rsplit_once('.').map_or(decl, |(module, _)| module)
}

/// One thing Lean refused: the module, and what it refused said against
/// the page.
struct Refusal {
    module: String,
    said: String,
}

/// Each error and each `sorry` Lean reports, said against the page: the
/// theorem, the step and the line of the proof file its Lean line was
/// written for.
fn refusals(output: &str, made: &Made) -> Vec<Refusal> {
    let mut out = Vec::new();
    for line in output.lines() {
        let (error, rest) = if let Some(rest) = line.strip_prefix("error: ") {
            (true, rest)
        } else if let Some(rest) = line.strip_prefix("warning: ") {
            (false, rest)
        } else {
            continue;
        };
        let sorry = rest.contains("declaration uses `sorry`");
        if !error && !sorry {
            continue;
        }
        // `Parley/Proofs/…/X.lean:15:4: message`.
        let mut parts = rest.splitn(4, ':');
        let (Some(file), Some(at), Some(_col), Some(message)) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            if error && !rest.starts_with("build failed") {
                out.push(Refusal {
                    module: String::new(),
                    said: rest.to_string(),
                });
            }
            continue;
        };
        let path = format!("{PROJECT}/{file}");
        let module = file.trim_end_matches(".lean").replace('/', ".");
        let Ok(at) = at.parse::<usize>() else {
            out.push(Refusal {
                module,
                said: rest.to_string(),
            });
            continue;
        };
        let message = message.trim();
        let said = match made.origins.get(&path) {
            Some(origins) => {
                let origin = origins.lines.iter().rev().find(|o| o.line <= at);
                let (spot, page_line) = match origin {
                    Some(o) => (
                        match &o.spot {
                            Spot::Step(n) => format!("step {n}"),
                            Spot::Statement => "the statement".to_string(),
                        },
                        o.page_line,
                    ),
                    None => ("the statement".to_string(), 0),
                };
                format!(
                    "{} {spot} ({}:{page_line}): the build cannot yet prove this in Lean, which the checker accepts: {message}",
                    origins.theorem, origins.page
                )
            }
            None => format!("{path}:{at}: {message}"),
        };
        out.push(Refusal { module, said });
    }
    out
}

/// Each statement Lean proved, read back through lean4export: what differs
/// from the page's arithmetic, and each axiom beyond Lean's own, said
/// against the declaration.
fn read_back(
    project: &Path,
    made: &Made,
    decls: &[&String],
    threads: usize,
) -> Result<Vec<String>, String> {
    if decls.is_empty() {
        return Ok(Vec::new());
    }
    let export = project.join(EXPORTER);
    if !export.exists() {
        let built = lake(project, threads)
            .args(["build", "lean4export"])
            .output()
            .map_err(|e| format!("lake build lean4export did not run: {e}"))?;
        if !built.status.success() {
            return Err("lake build lean4export failed".to_string());
        }
    }
    // Each module of a declaration read back, and then the declarations.
    let modules: BTreeSet<&str> = decls.iter().map(|d| module_of_decl(d)).collect();
    // lake runs in the project, so the program is named from there.
    let mut args: Vec<String> = vec!["env".to_string(), EXPORTER.to_string()];
    args.extend(modules.iter().map(|m| m.to_string()));
    args.push("--".to_string());
    args.extend(decls.iter().map(|d| d.to_string()));
    let out = lake(project, threads)
        .args(&args)
        .output()
        .map_err(|e| format!("lean4export did not run: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "lean4export failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let read = Export::read(&text)?;
    let mut lines = Vec::new();
    for decl in decls {
        let Some(page) = made.statements.get(*decl) else {
            continue;
        };
        if !read.decls.contains_key(decl.as_str()) {
            lines.push(format!("{decl}: not in what Lean proved"));
            continue;
        }
        for d in differences(page, &read.arithmetic(decl)) {
            lines.push(format!("{decl}: statement differs: {d}"));
        }
        let beyond: Vec<String> = read
            .axioms(decl)
            .into_iter()
            .filter(|a| !STANDARD_AXIOMS.contains(&a.as_str()))
            .collect();
        if !beyond.is_empty() {
            lines.push(format!("{decl}: rests on {}", beyond.join(", ")));
        }
    }
    Ok(lines)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_error_is_read_with_its_code_and_without() {
        let output = "<stdin>:3:1: error: plain\n\
                      <stdin>:4:1: error(lean.unknownIdentifier): coded\n\
                      <stdin>:5:1: warning: warned\n\
                      <stdin>:6:1: info: told\n";
        let path = "lean/Parley/A.lean";
        let read = as_built_by_lake(output, |line| Some(At { path, line }));
        assert_eq!(
            read,
            "error: Parley/A.lean:3:1: plain\n\
             error: Parley/A.lean:4:1: coded\n\
             warning: Parley/A.lean:5:1: warned\n"
        );
    }
}
