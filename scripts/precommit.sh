#!/usr/bin/env bash
# What must pass before a commit, with what can run at once run at once.
#
# Two levels:
#
#   scripts/precommit.sh            everything: what must pass before main
#                                   receives a merge.
#   scripts/precommit.sh --branch   what must pass before a commit to a
#                                   branch: the same with the gate and the
#                                   slowest tests left out.
#
# Three lanes run one after another, each with the whole of one budget of
# threads, PRECOMMIT_THREADS (8 where it is not set):
#
#   debug:    cargo clippy                           (target/debug)
#   release:  cargo test --release --no-run, which builds the program and
#             every test, then parley build all, which writes both
#             backends' files, then parley gate, whose last stage runs
#             Lean over every Lean file, as `parley evaluate lean` does,
#             and reads each statement back (src/tools/gate.rs lists its
#             nine stages, of which three make again what the build has
#             just made, and are left out where it ended well); with
#             --branch, no gate, and no Lean is run
#   test:     cargo nextest run --release            (target/release),
#             the planted checks against a clean reading kept with
#             --branch, and against that and a fresh one without;
#             then, at the full level only, the oracle (tests/oracle.rs),
#             which is ignored by default; then, at both levels, the
#             mutation test (tests/mutation.rs), ignored by default too,
#             over 500 mutants with --branch and 5000 without
#
# Every step is held to the budget: cargo compiles with that many jobs, and
# parley runs on that many threads. Lanes side by side would each take the
# whole of it. In the test lane nextest runs that many tests side by side,
# each on one thread (PARLEY_THREADS=1), so that the two do not multiply;
# a test that shares its cases out itself runs on as many threads as
# nextest gives it slots (`threads::in_order_slots`, `.config/nextest.toml`).
#
# With --branch the gate is left out, and `parley check` is not run by
# itself: parley build first checks the whole corpus as it does, and
# fails where that finds a problem. The test lane leaves out invariance's
# sweep, planted_elaborate, planted_gate, coverage and build_failures.
# What the branch level still holds is formatting, lints, every artifact
# built and kernel-checked as it is built (and committed, below), the
# checker over the corpus, and the remaining tests, the planted checks among
# them. What it does not hold is the gate's fresh rebuild compared with the
# tree, its other stages, set.mm's labels and the verifiers among them, the
# respellings of every proof, and the planted defects of the elaborator and
# the gate. The full level runs all of them, so a branch is run at it before
# it is merged.
#
# The tests elaborate proofs and load set.mm, and run several times faster
# built with optimisations. nextest runs the tests of every binary in one
# pool, where cargo test runs the binaries one after another; each binary
# that reads set.mm holds one test, so set.mm is read no more often than with
# cargo test. It is installed with `cargo install cargo-nextest --locked`.
# nextest does not run doc tests, and the crate has none. The release and
# test lanes share a build directory, and the release lane builds the tests
# with the program in one cargo run, so the test lane finds them built: the
# library and the tests are compiled side by side, where two runs would
# compile one after the other. The release profile keeps overflow checks
# for the tests.
#
# Formatting is checked first; it takes a moment and needs no build. A line
# says when each step starts and how it ends, with how long it took. Each
# lane's full output is kept in a log and printed when the lane ends.
#
# Every step runs, whatever failed before it, so that one run reports every
# failure; nextest runs every test past a failure (--no-fail-fast) at both
# levels. The one exception is the release compile, cargo test --release
# --no-run: without it there is no parley and no test binary of this tree,
# and what ran would be an earlier compile's, so every step after it is
# skipped and said to be. A failed parley build is no such stop: the gate
# then runs all nine of its stages, which build afresh and compare, so stale
# files are its failure to report.
# The run ends with what failed and what was skipped.
#
# The tests read the built files, and parley build rewrites any that are out
# of date. A file it changes is one the commit would leave out, so that is
# reported as a failure: rebuilt artifacts are to be committed, and the
# script run again. The tests still run, on the files as rebuilt.
#
# Usage:  scripts/precommit.sh [--branch]   (from anywhere in the working tree)
# Exits non-zero when anything fails.

set -u
cd "$(git rev-parse --show-toplevel)" || exit 2

branch=""
case "${1:-}" in
    "") ;;
    --branch) branch=yes ;;
    *)
        echo "usage: scripts/precommit.sh [--branch]" >&2
        exit 2
        ;;
esac

# The tests the branch level leaves out, the slowest: invariance's sweep of
# every change at every line (its sampled mixes, at the fixed seed, stay),
# four binaries, and the test that checks every planted case twice,
# against the clean corpus read once and read afresh, and asks of the
# second all that the quick test asks of the first.
slow='(binary(invariance) & not test(in_any_mix_of_spellings)) | binary(planted_elaborate) | binary(planted_gate) | binary(coverage) | binary(build_failures) | test(=a_clean_reading_kept_reports_what_a_fresh_one_does)'

# The quick test of the planted cases, against the clean corpus read once.
# The full level leaves it out, as it runs the test above.
quick='test(=the_checker_catches_every_planted_defect)'

# The oracle's test, ignored where tests run by default since it elaborates
# thousands of drawn claims (tests/oracle.rs): the full level runs it alone,
# after the rest.
oracle='a_decision_method_answers_as_its_oracle'

# The mutation test, ignored by default as well (tests/mutation.rs): a
# sample of mutants in the order its fixed seed shuffles them, 500 at the
# branch level and 5000 at the full level.
mutation='a_wrong_proof_is_refused_and_never_verified'
if [ -n "$branch" ]; then
    mutants=500
else
    mutants=5000
fi

threads=${PRECOMMIT_THREADS:-8}

# The program the release compile makes, in the folder cargo writes to: one
# left in another folder is an earlier tree's.
parley=${CARGO_TARGET_DIR:-./target}/release/parley
export CARGO_BUILD_JOBS=$threads

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT

# Progress goes to the terminal as it happens, through descriptor 3, while
# each lane's own output goes to its log.
exec 3>&1

# What failed and what was skipped, each as the summary says it. A lane runs
# in this shell with its output sent to its log, so what it adds is kept.
failed=()
skipped=()

# Run one step of a lane: say on the terminal that it started and how it
# ended, with how long it took, and put what it prints in the lane's log. A
# failure is kept for the summary, and the caller goes on.
step() {
    local lane=$1 name=$2
    shift 2
    echo "[$lane] $name ..." >&3
    echo "=== $name"
    local began=$SECONDS
    if "$@"; then
        echo "[$lane] $name ok ($((SECONDS - began))s)" >&3
    else
        echo "[$lane] $name FAILED ($((SECONDS - began))s)" >&3
        failed+=("$name")
        return 1
    fi
}

# A step that cannot run, and why.
skip() {
    local lane=$1 name=$2 why=$3
    echo "[$lane] $name SKIPPED: $why" >&3
    skipped+=("$name: $why")
}

echo "[start] cargo fmt --check ..."
if cargo fmt --check; then
    echo "[start] cargo fmt --check ok"
else
    echo "[start] cargo fmt --check FAILED (run cargo fmt)"
    failed+=("cargo fmt --check (run cargo fmt)")
fi

# Both backends built from one check of the corpus. The Lean build only
# writes files, and needs no Lean installed. The report is kept apart as
# well, to see whether it changed files.
parley_build() {
    PARLEY_THREADS=$threads "$parley" build all >"$logs/build.out"
    local status=$?
    cat "$logs/build.out"
    return $status
}

debug_lane() {
    step debug "cargo clippy" cargo clippy --all-targets -- -D warnings
}

# Whether the release compile made this tree's parley and test binaries,
# which every later step runs.
compiled=""
no_compile="the release compile failed, so its binaries are an earlier tree's"

# Whether parley build ran to its end, so that its counts of changed files
# are ones to read.
built=""

# Whether parley gate passed. It leaves stages out only where parley build
# has just done their work, so either way every stage is green.
gated=""

release_lane() {
    if step release "cargo test --release --no-run" cargo test --release --no-run; then
        compiled=yes
    fi
    local steps=("parley build all") each
    [ -z "$branch" ] && steps+=("parley gate")
    if [ -z "$compiled" ]; then
        for each in "${steps[@]}"; do
            skip release "$each" "$no_compile"
        done
        return
    fi
    step release "parley build all" parley_build && built=yes
    if [ -z "$branch" ]; then
        # A build that ended well has checked the corpus and written every
        # file afresh, which three stages of the gate would do again.
        step release "parley gate" \
            env PARLEY_THREADS="$threads" "$parley" gate ${built:+built} &&
            gated=yes
    fi
}

# nextest runs $threads tests at once, each on one thread, and every test
# past a failure, so that one run reports all of them.
run_tests() {
    PARLEY_THREADS=1 cargo nextest run --release --no-fail-fast \
        --build-jobs "$threads" --test-threads "$threads" "$@"
}

test_lane() {
    local names each
    if [ -n "$branch" ]; then
        names=("cargo nextest run --release (all but the slowest)")
    else
        names=("cargo nextest run --release" "the decision methods' oracle")
    fi
    names+=("$mutants mutants")
    if [ -z "$compiled" ]; then
        for each in "${names[@]}"; do
            skip test "$each" "$no_compile"
        done
        return
    fi
    if [ -n "$branch" ]; then
        step test "${names[0]}" run_tests -E "not ($slow)"
    else
        # Where the gate passed, every stage is green over this tree, which
        # tests/planted_gate.rs would otherwise ask again before it plants.
        GATE_PASSED=$gated step test "${names[0]}" run_tests -E "not ($quick)"
        step test "${names[1]}" run_tests --run-ignored only -E "test(=$oracle)"
    fi
    step test "$mutants mutants" run_mutants
}

# The mutation test over $mutants mutants, alone, with the whole budget.
run_mutants() {
    MUTANTS=$mutants run_tests --run-ignored only -E "test(=$mutation)"
}

# Run one lane, its log printed once it ends. It runs in this shell, so what
# its steps add to `failed` and `skipped` is kept.
run_lane() {
    local name=$1 lane=$2
    "$lane" >"$logs/$name.log" 2>&1
    cat "$logs/$name.log"
}

run_lane debug-lane debug_lane
run_lane release-lane release_lane

# A build that changed files leaves out of the commit what the tests read.
# The tests still run, on the files as rebuilt.
# Each backend ends its report with a count.
if [ -n "$built" ] && [ "$(grep -c " built, 0 changed$" "$logs/build.out")" -ne 2 ]; then
    echo
    echo "parley build rewrote files: commit them and run this again"
    failed+=("parley build rewrote files (commit them)")
fi

run_lane test-lane test_lane

echo
if [ ${#failed[@]} -gt 0 ] || [ ${#skipped[@]} -gt 0 ]; then
    for f in "${failed[@]}"; do
        echo "FAILED:  $f"
    done
    for s in "${skipped[@]}"; do
        echo "SKIPPED: $s"
    done
    echo
    echo "NOT READY"
    exit 1
fi
if [ -n "$branch" ]; then
    echo "ready to commit to a branch; run scripts/precommit.sh before merging to main"
else
    echo "ready to commit"
fi
