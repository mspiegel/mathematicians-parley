use std::io::Write;
use std::path::Path;
use std::process::ExitCode;
use std::{env, io};

#[cfg(feature = "peak-counting")]
use allocation_counter::measure;
use parley::checker;
use parley::said::Said;
use parley::source::Disk;
use parley::tools::build::lean;
#[cfg(feature = "peak-counting")]
use parley::tools::build::{self, metamath};
use parley::tools::gate::Tree;
use parley::tools::renumber::Run;
use parley::tools::{gate, lean_gate, renumber};

#[cfg(feature = "alloc-profile")]
mod alloc_profile;

// Each feature installs an allocator, and a program has one.
#[cfg(all(feature = "peak-counting", feature = "alloc-profile"))]
compile_error!(
    "alloc-profile is built with --no-default-features, without peak-counting"
);

const USAGE: &str = "usage: parley check [name]
       parley build metamath [name …]
       parley build lean [name …]
       parley build all
       parley evaluate metamath [name …]
       parley evaluate lean [name …]
       parley gate [built]
       parley renumber <theorem> <steps> <shift> [--dry-run]
         <steps> is 4.2..4.9, 4.2.. (to the end of its block) or 4.2;
         <shift> is +n or -n, or ^1 to lift the steps under one step
         into its place, a level up

Run from the working tree: the directory holding corpus/ and the proofs.";

fn exit(status: i32) -> ExitCode {
    ExitCode::from(u8::try_from(status).unwrap_or(1))
}

fn say(outcome: Said) -> ExitCode {
    let _ = io::stdout().write_all(outcome.printed.as_bytes());
    let _ = io::stderr().write_all(outcome.complained.as_bytes());
    exit(outcome.status)
}

fn refuse(why: &str) -> ExitCode {
    eprintln!("{why}\n\n{USAGE}");
    ExitCode::from(2)
}

/// `parley renumber <theorem> <steps> <shift> [--dry-run]`.
fn renumber(rest: &[String]) -> ExitCode {
    let dry = rest.iter().any(|a| a == "--dry-run");
    if let Some(option) = rest
        .iter()
        .find(|a| a.starts_with("--") && *a != "--dry-run")
    {
        return refuse(&format!("unknown option {option}"));
    }
    let given: Vec<&String> = rest.iter().filter(|a| !a.starts_with("--")).collect();
    let [name, steps, by] = given.as_slice() else {
        return refuse("renumber takes a theorem, the steps to move and a shift");
    };
    if by.starts_with('^') {
        if by.as_str() != "^1" {
            return refuse(&format!("{by} is not a lift: ^1 lifts one level"));
        }
        return say(renumber::lift(Path::new("."), name, steps, dry));
    }
    let Some(run) = Run::parse(steps) else {
        return refuse(&format!(
            "{steps} is not a run of steps: 4.2..4.9, 4.2.. or 4.2"
        ));
    };
    let Some(by) = renumber::shift(by) else {
        return refuse(&format!("{by} is not a shift: +n or -n"));
    };
    say(renumber::run(Path::new("."), name, &run, by, dry))
}

/// The most `run` held at once, in bytes, on this thread. Only the program
/// links the crate that counts it, which takes the place of the allocator in
/// whatever links it.
#[cfg(feature = "peak-counting")]
fn peak_held(run: &mut dyn FnMut()) -> u64 {
    measure(run).bytes_max
}

/// `parley build metamath [name …]`, which says what each proof held at its
/// peak, so needs the allocator that counts it.
#[cfg(feature = "peak-counting")]
fn build_metamath(root: &Path, names: &[&str]) -> ExitCode {
    say(metamath::run(root, names, peak_held))
}

/// `parley build all`, both backends from one check of the corpus.
#[cfg(feature = "peak-counting")]
fn build_all(root: &Path) -> ExitCode {
    say(build::all(root, peak_held))
}

#[cfg(not(feature = "peak-counting"))]
fn build_all(_root: &Path) -> ExitCode {
    refuse(
        "build all needs the peak-counting feature, which a profiling build leaves out",
    )
}

#[cfg(not(feature = "peak-counting"))]
fn build_metamath(_root: &Path, _names: &[&str]) -> ExitCode {
    refuse("build metamath needs the peak-counting feature, which a profiling build leaves out")
}

#[cfg(feature = "alloc-profile")]
fn main() -> ExitCode {
    if let Err(why) = alloc_profile::start() {
        return refuse(&why);
    }
    let status = command();
    alloc_profile::report();
    status
}

#[cfg(not(feature = "alloc-profile"))]
fn main() -> ExitCode {
    command()
}

fn command() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((sub, rest)) = args.split_first() else {
        return refuse("no command given");
    };
    if sub == "renumber" {
        return renumber(rest);
    }
    // At most this many arguments, for each command.
    let most = match sub.as_str() {
        "gate" | "check" => 1,
        // Every theorem named is read in one run, so any number may be.
        "evaluate" => usize::MAX,
        "build" => usize::MAX,
        other => return refuse(&format!("unknown command {other}")),
    };
    if let Some(option) = rest.iter().find(|a| a.starts_with("--")) {
        return refuse(&format!("unknown option {option}"));
    }
    if rest.len() > most {
        return refuse(&format!("too many arguments: {}", rest[most..].join(" ")));
    }
    // Everything is read from where the command is run.
    let root = Path::new(".");
    match sub.as_str() {
        "check" => say(checker::run_named(
            &Disk::new(root.to_path_buf()),
            rest.first().map(String::as_str),
        )),
        "build" => {
            let names: Vec<&str> = rest.iter().skip(1).map(String::as_str).collect();
            match rest.first().map(String::as_str) {
                Some("metamath") => build_metamath(root, &names),
                Some("lean") => say(lean::run(root, &names)),
                Some("all") if names.is_empty() => build_all(root),
                Some("all") => refuse("build all builds everything, and takes no name"),
                Some(other) => refuse(&format!(
                    "unknown backend {other}: build takes metamath, lean or all"
                )),
                None => refuse("build takes a backend: metamath or lean, or all"),
            }
        }
        "evaluate" => {
            let names: Vec<&str> = rest.iter().skip(1).map(String::as_str).collect();
            match rest.first().map(String::as_str) {
                Some("metamath") => say(gate::evaluate_metamath(root, &names)),
                Some("lean") => say(lean_gate::evaluate(root, &names)),
                Some(other) => refuse(&format!(
                    "unknown backend {other}: evaluate takes metamath or lean"
                )),
                None => refuse("evaluate takes a backend: metamath or lean"),
            }
        }
        _ => match rest.first().map(String::as_str) {
            None => say(gate::run(root, Tree::AsFound)),
            Some("built") => say(gate::run(root, Tree::JustBuilt)),
            Some(other) => refuse(&format!(
                "gate takes nothing, or built after parley build all, and not {other}"
            )),
        },
    }
}
