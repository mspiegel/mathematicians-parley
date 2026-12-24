//! A term the elaborator names in a message is said as the page says it.
//!
//! Messages say kernel terms back in the page's notation (`spoken`), and a
//! translation that read back as another term would name the wrong fact.
//! Every theorem is elaborated with each sentence its steps claim said back
//! and read again, and the two terms must agree. This reads set.mm, and fails
//! if set.mm cannot be found.

use std::path::Path;

use indexmap::IndexMap;
use parley::checker::checked_slots;
use parley::corpus::corpus;
use parley::metamath::elaborate::Options;
use parley::metamath::where_set_mm;
use parley::source::{Disk, Memory};
use parley::threads::in_order_slots;
use parley::tools::build::{Libraries, Maker, Shared};

/// The threads the names are shared among: the slots nextest gives this
/// binary's test (`threads-required` in `.config/nextest.toml`).
const SLOTS: usize = 8;

#[test]
fn every_claim_is_said_back_as_itself() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tree = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let names: Vec<String> = corpus(&tree)
        .expect("the corpus reads")
        .theorems
        .iter()
        .map(|t| t.qualified())
        .collect();
    let options = Options {
        say_back: true,
        ..Options::default()
    };
    // set.mm is read once and the corpus checked once, and each thread
    // elaborates with a grammar and a library of its own.
    let set_mm = where_set_mm(None, root).expect(
        "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
    );
    let libraries = Libraries::read(&set_mm).expect("set.mm reads");
    let checked = checked_slots(&tree, SLOTS)
        .unwrap_or_else(|out| panic!("the corpus checks: {}", out.printed));
    let shared = Shared::of(&tree, &checked, &libraries).with_options(options);
    let said = in_order_slots(
        SLOTS,
        &names,
        || Maker::on_thread(&shared, IndexMap::new()).expect("the grammar loads"),
        |maker, name| match maker.theorem(name) {
            Ok(done) => done.said_back,
            Err(p) => vec![format!("{name} fails: {p}")],
        },
    );
    let differ: Vec<String> = said.into_iter().flatten().collect();
    println!("{} theorems said back", names.len());
    assert!(
        differ.is_empty(),
        "{} sentence(s) are said back as something else:\n{}",
        differ.len(),
        differ.join("\n")
    );
}
