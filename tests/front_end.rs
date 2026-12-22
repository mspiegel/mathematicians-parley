//! The one front end from text to formula: a claim is cut into the same
//! sentences however it ends, and a formula a tool makes from trees is the
//! tree the parser reads for the same text.

use std::fs;
use std::path::Path;
use std::sync::Arc;

use parley::corpus::{define_parts, parse_database, DefineParts};
use parley::formula::page::{conjoined, Written};
use parley::formula::symbol::Symbol;
use parley::formula::{Grammar, Node, Sort, Sorts, Whole};
use parley::outcome::{Built, Declined};

fn grammar() -> Arc<Grammar> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/db/notation.records");
    let text = fs::read_to_string(&path).unwrap();
    let records = parse_database("corpus/db/notation.records", &text).unwrap();
    Grammar::load(&records).unwrap()
}

fn read(text: &str, g: &Grammar) -> Vec<Node> {
    let sorts = Sorts::new();
    Written::new(text, "front-end", 0)
        .sentences()
        .iter()
        .map(|s| s.read(g, &sorts).unwrap())
        .collect()
}

#[test]
fn a_closing_full_stop_is_no_part_of_the_formula() {
    let g = grammar();
    for (one, other) in [
        ("x = 1", "x = 1."),
        ("x = 1. y = 2", "x = 1. y = 2."),
        ("x = 1. y = 2", "x = 1.\n    y = 2."),
    ] {
        let a: Vec<String> = read(one, &g)
            .iter()
            .map(|n| n.shape().to_string())
            .collect();
        let b: Vec<String> = read(other, &g)
            .iter()
            .map(|n| n.shape().to_string())
            .collect();
        assert_eq!(a, b, "{one:?} against {other:?}");
    }
}

#[test]
fn a_claim_of_several_sentences_is_their_conjunction_from_the_left() {
    let g = grammar();
    let made = conjoined(&g, read("x = 1. y = 2. z = 3", &g)).unwrap();
    let [written] = read("((x = 1) and (y = 2)) and (z = 3)", &g)
        .try_into()
        .unwrap();
    assert_eq!(made.shape(), written.shape());
}

/// A part that is one formula is one sentence; two is a defect, where a
/// claim of two is their conjunction.
#[test]
fn a_part_that_is_one_formula_refuses_two_sentences() {
    let one = Written::new("x = 1.", "front-end", 0);
    assert!(one.formula().is_ok());
    let two = Written::new("x = 1. y = 2", "front-end", 0);
    let refused = two
        .formula()
        .expect_err("two sentences are not one formula");
    let said = "is 2 sentences where one formula is written";
    assert!(refused.message.contains(said));
    assert_eq!(two.sentences().len(), 2);
}

/// A membership a `let` says in words, `let A = x + 1, a real number`, is
/// made from its term and its set, and is the tree of the membership
/// written out.
#[test]
fn a_membership_made_from_its_parts_is_the_one_written() {
    let g = grammar();
    let made = Written::member(
        Written::new("x + 1", "front-end", 0),
        Written::new("ℝ", "front-end", 0),
        "front-end",
        0,
    )
    .formula()
    .unwrap()
    .read(&g, &Sorts::new())
    .unwrap();
    let [written] = read("(x + 1) ∈ ℝ", &g).try_into().unwrap();
    assert_eq!(made.shape(), written.shape());
}

/// `s(t)` is s applied to t or s times t, and nothing has said which while
/// the sorts are still being found: the reading waits, a value, and is a
/// defect only where the sorts are settled.
#[test]
fn a_reading_that_waits_on_a_sort_declines() {
    let g = grammar();
    let sentence = Written::new("s(t) ≠ t", "front-end", 0).formula().unwrap();
    let Declined(why) = sentence.read_so_far(&g, &Sorts::new()).unwrap() else {
        panic!("s(t) read with nothing saying what s is");
    };
    let problem = sentence.read(&g, &Sorts::new()).unwrap_err();
    assert_eq!(problem.message, why.reason());
}

/// A letter bound earlier in a sentence gives its sort to a set written
/// later in it: in `for all x ∈ aH`, aH is a coset because a ∈ G.
#[test]
fn a_set_reads_with_the_sort_of_a_letter_bound_before_it() {
    let g = grammar();
    let group_set = Whole::read("set of group-element")
        .and_then(Sort::whole)
        .unwrap();
    let sorts: Sorts = [
        (Symbol::of("G"), group_set.clone()),
        (Symbol::of("H"), group_set),
    ]
    .into_iter()
    .collect();
    Written::new("For all a ∈ G, for all x ∈ aH, xH ⊆ aH", "front-end", 0)
        .formula()
        .unwrap()
        .read(&g, &sorts)
        .unwrap();
}

/// A letter a binder names takes its sort from what the binder says it
/// ranges over, with nothing above saying what it is: a part of A, or a
/// member of 𝒫A, is a set of A's sort, and so is a letter `for all sets`
/// names; so `|S|` is S's size, and `|x|` for x in a set of numbers its
/// absolute value.
#[test]
fn a_bound_letter_takes_its_sort_from_its_binder() {
    let g = grammar();
    let numbers = Whole::read("set of number").and_then(Sort::whole).unwrap();
    let sorts: Sorts = [
        (Symbol::of("A"), Sort::of("set")),
        (Symbol::of("R"), numbers),
    ]
    .into_iter()
    .collect();
    let sized = [
        "|{S ∈ 𝒫A : |S| = 1}| = 0",
        "|{S ⊆ A : |S| = 1}| = 0",
        "for all S ⊆ A, |S| ≤ |A|",
        "there is Y ⊆ A with |Y| ≤ |A|",
        "for all sets X, if |X| = 1 then X ≠ ∅",
    ];
    for text in sized {
        let tree = Written::new(text, "front-end", 0)
            .formula()
            .unwrap()
            .read(&g, &sorts)
            .unwrap();
        let shape = tree.shape().to_string();
        assert!(
            shape.contains("cardinality") && !shape.contains("absolute-value"),
            "{text}: {shape}"
        );
    }
    let tree = Written::new("for all x ∈ R, |x| ≥ 0", "front-end", 0)
        .formula()
        .unwrap()
        .read(&g, &sorts)
        .unwrap();
    let shape = tree.shape().to_string();
    assert!(
        shape.contains("absolute-value") && !shape.contains("cardinality"),
        "{shape}"
    );
}

/// A letter a binder names takes its sort from the set it ranges over
/// however that set is written: the parts of a range, `𝒫{1, …, n}`, and the
/// value of a function that gives sets of sets, `U(k)`, are read as terms,
/// so `|S|` is S's size.
#[test]
fn a_bound_letter_takes_its_sort_from_a_set_written_out() {
    let g = grammar();
    let parts = Whole::read("set of set of number")
        .and_then(Sort::whole)
        .unwrap();
    let runs = Whole::Function(
        Arc::new(Whole::read("number").unwrap()),
        Arc::new(Whole::read("set of set of number").unwrap()),
    );
    let sorts: Sorts = [
        (Symbol::of("n"), Sort::of("number")),
        (Symbol::of("k"), Sort::of("number")),
        (Symbol::of("P"), parts),
        (Symbol::of("U"), Sort::whole(runs).unwrap()),
    ]
    .into_iter()
    .collect();
    let sized = [
        "for all S ∈ 𝒫{1, …, n}, |S| ≤ n",
        "3 ∈ {|S| : S ∈ 𝒫{1, …, n}}",
        "3 ∈ {|S| : S ∈ U(k)}",
        "there is S ∈ U(k) with 3 = |S|",
        "for all S ∈ P ∪ U(k), |S| ≤ n",
    ];
    for text in sized {
        let tree = Written::new(text, "front-end", 0)
            .formula()
            .unwrap()
            .read(&g, &sorts)
            .unwrap();
        let shape = tree.shape().to_string();
        assert!(
            shape.contains("cardinality") && !shape.contains("absolute-value"),
            "{text}: {shape}"
        );
    }
}

/// The one formula `text` reads as, or what is said of it where it does
/// not read.
fn read_one(text: &str, g: &Grammar) -> Result<Node, String> {
    Written::new(text, "front-end", 0)
        .formula()
        .and_then(|s| s.read(g, &Sorts::new()))
        .map_err(|p| p.message)
}

/// A chain of inequalities is the inequalities between neighbours joined by
/// `and` from the left, the tree of the conjunction written out
/// (`GRAMMAR.md`, "A chain of inequalities"); wherever it stands it is that
/// conjunction in brackets.
#[test]
fn a_chain_of_inequalities_is_its_conjunction_written_out() {
    let g = grammar();
    for (chain, written) in [
        ("0 < |x − a| < δ", "0 < |x − a| and |x − a| < δ"),
        ("a ≤ x < b ≤ c", "a ≤ x and x < b and b ≤ c"),
        (
            "c > x ≥ 2·y + 1 > 0",
            "c > x and x ≥ 2·y + 1 and 2·y + 1 > 0",
        ),
        ("P and 0 < x < 1", "P and (0 < x and x < 1)"),
        ("x = 0 or 0 < x < 1", "x = 0 or (0 < x and x < 1)"),
        ("P and 0 < x < 1 < 2", "P and (0 < x and x < 1 and 1 < 2)"),
        ("P and 0 < x < 1 and Q", "P and (0 < x and x < 1) and Q"),
        ("(0 < x < 1) and P", "(0 < x and x < 1) and P"),
        ("0 < x < 1 and P", "0 < x and x < 1 and P"),
        ("not (0 < x < 1)", "not (0 < x and x < 1)"),
        ("for all x ∈ ℝ, 0 < x < 1", "for all x ∈ ℝ, 0 < x and x < 1"),
        ("if 0 < x < 1 then x² < 1", "if 0 < x and x < 1 then x² < 1"),
        (
            "x² < ε for all x ∈ ℝ with 0 < x < δ",
            "x² < ε for all x ∈ ℝ with (0 < x and x < δ)",
        ),
    ] {
        let chained = read_one(chain, &g).unwrap();
        let out = read_one(written, &g).unwrap();
        assert_eq!(chained.shape(), out.shape(), "{chain} against {written}");
    }
    // The chain is whole beside what stands before it, and not joined to
    // the run written out.
    let closed = read_one("P and 0 < x < 1", &g).unwrap();
    let run = read_one("P and 0 < x and x < 1", &g).unwrap();
    assert_ne!(closed.shape(), run.shape());
}

/// The middle term of a chain stands in both inequalities, read once from
/// its one place in the sentence.
#[test]
fn a_chains_middle_term_is_read_from_its_one_place() {
    let g = grammar();
    let text = "0 < x + 1 < 2";
    let chained = read_one(text, &g).unwrap();
    let [first, second] = chained.children() else {
        panic!("{text} is no conjunction: {}", chained.shape());
    };
    assert_eq!(first.written(text).as_deref(), Some("0 < x + 1"));
    assert_eq!(second.written(text).as_deref(), Some("x + 1 < 2"));
    assert_eq!(first.children()[1].span(), second.children()[0].span());
    assert_eq!(chained.written(text).as_deref(), Some(text));
}

/// Signs going two ways, or an equation after an inequality, make no chain,
/// and a chain under `not` takes brackets: each is told so in words of its
/// own.
#[test]
fn a_chain_turned_or_denied_is_refused() {
    let g = grammar();
    let turned = "turns the chain: inequalities chain going one way";
    for (text, said) in [
        ("a < b > c", turned),
        ("a ≤ b = c", turned),
        ("a < b ≠ c", turned),
        ("a ≥ b ≤ c", turned),
        ("P and a < b > c", turned),
        ("not 0 < x < 1", "under `not` it is written in brackets"),
    ] {
        let message = read_one(text, &g).expect_err(text);
        assert!(message.contains(said), "{text}: {message}");
    }
    // A chain of equations is its own notation, untouched.
    let equations = read_one("a = b = c", &g).unwrap();
    assert!(
        equations.shape().contains("equal-chain"),
        "{}",
        equations.shape()
    );
}

/// A phrase binding a letter writes the letter in two holes of its pattern,
/// and its node holds only its slots, so the letter drops out of what it
/// says (`SYNTAX.md`, "A phrase may bind a letter"); its negation writes
/// `≠` for its `=`.
#[test]
fn a_phrase_binding_a_letter_holds_only_its_slots() {
    let text = "define limit: lim(x → a) f(x) = L means\n       f(a) = L,\n       where f is a function from numbers to numbers    (D1)";
    let Built(DefineParts::Phrase(p)) = define_parts(text) else {
        panic!("the define does not read as a phrase");
    };
    assert_eq!(p.pattern(), "lim(_ → _) _(_) = _");
    assert_eq!(p.negated_pattern().as_deref(), Some("lim(_ → _) _(_) ≠ _"));
    assert_eq!(p.slots(), vec!["a", "f", "L"]);
    assert_eq!(p.places(), Some(vec![2, 3, 5]));
    assert_eq!(p.written(), "lim(x → a) f(x) = L");
    // A phrase binding no letter holds every hole it writes.
    let worded = "define exceeds: x exceeds y means y < x    (D2)";
    let Built(DefineParts::Phrase(p)) = define_parts(worded) else {
        panic!("the define does not read as a phrase");
    };
    assert_eq!(p.places(), None);
}

/// The limit's meaning as the define writes it, its sentences after it,
/// read with its slots' sorts and its ranges.
fn limit_meaning(text: &str, g: &Grammar) -> Result<Node, String> {
    let Built(DefineParts::Phrase(p)) = define_parts(text) else {
        return Err("the define does not read as a phrase".to_string());
    };
    let function = Whole::Function(
        Arc::new(Whole::read("number").unwrap()),
        Arc::new(Whole::read("number").unwrap()),
    );
    let mut sorts: Sorts = [
        (Symbol::of("f"), Sort::whole(function).unwrap()),
        (Symbol::of("a"), Sort::of("number")),
        (Symbol::of("L"), Sort::of("number")),
    ]
    .into_iter()
    .collect();
    sorts.ranges = Arc::new(
        p.ranges
            .iter()
            .flat_map(|r| r.letters.iter().map(|l| (l.clone(), r.set.clone())))
            .collect(),
    );
    p.meaning_written("front-end", 0)
        .formula()
        .and_then(|s| s.read(g, &sorts))
        .map_err(|p| p.message)
}

/// A long meaning followed by sentences is the meaning written out in full
/// (`SYNTAX.md`, "A long meaning may be followed by sentences"): x, which
/// no quantifier binds, is bound around the smallest statement holding
/// every x, and the condition δ is also chosen with is put after δ's bound.
#[test]
fn a_meaning_followed_by_sentences_is_the_meaning_written_out() {
    let g = grammar();
    let sentences = "define limit: lim(x → a) f(x) = L means\n       for all ε > 0, there exists δ > 0 such that if 0 < |x − a| < δ then |f(x) − L| < ε.\n       ε, δ and x range over ℝ.\n       δ is also chosen with (a − δ, a + δ) ∖ {a} ⊆ the domain of f.\n       f is a function from numbers to numbers.                         (D1)";
    let written = "define limit: lim(x → a) f(x) = L means\n       for all ε > 0, there exists δ > 0 such that (a − δ, a + δ) ∖ {a} ⊆ the domain of f and (for all x ∈ ℝ, if 0 < |x − a| < δ then |f(x) − L| < ε),\n       where f is a function from numbers to numbers, ε, δ range over ℝ    (D1)";
    let read = limit_meaning(sentences, &g).unwrap();
    let out = limit_meaning(written, &g).unwrap();
    assert_eq!(read.shape(), out.shape());
    assert_eq!(g.print(&read), g.print(&out));
    let sorted = |n: &Node| -> Vec<String> {
        n.walk()
            .iter()
            .filter(|m| m.is_name())
            .map(|m| format!("{} {:?}", m.text(), m.sort()))
            .collect()
    };
    assert_eq!(sorted(&read), sorted(&out));
    // The sentence saying what f is says what the `where` part says.
    let (Built(DefineParts::Phrase(said)), Built(DefineParts::Phrase(wrote))) =
        (define_parts(sentences), define_parts(written))
    else {
        panic!("a define does not read as a phrase");
    };
    assert_eq!(said.kinds, wrote.kinds);
}

/// `q is also a B` after `there is q … with P` is one claim with it, the
/// tree of `there is q … with (q is a B and P)` (`SYNTAX.md`): of the
/// claim's own letter, of one nested straight in it, and said twice. A
/// sentence without the "also" is a claim of its own, and one following no
/// "there is" of its letter is a defect.
#[test]
fn a_claim_followed_by_is_also_is_the_claim_written_out() {
    let g = grammar();
    let one = |text: &str| {
        let read = read(text, &g);
        assert_eq!(read.len(), 1, "{text}");
        g.print(&read[0])
    };
    for (sentences, written) in [
        (
            "There is P ∈ S with P = A. P is also a point.",
            "there is P ∈ S with (P is a point and P = A)",
        ),
        (
            "There are P ∈ S and Q ∈ T with P = Q. Q is also a point.",
            "there is P ∈ S with there is Q ∈ T with (Q is a point and P = Q)",
        ),
        (
            "There are P ∈ S and Q ∈ T with P = Q. P is also a point. Q is also a point.",
            "there is P ∈ S with (P is a point and there is Q ∈ T with (Q is a point and P = Q))",
        ),
    ] {
        assert_eq!(one(sentences), one(written));
    }
    assert_eq!(read("A = B. A is a point. B = A.", &g).len(), 3);
    for text in [
        "P is also a point.",
        "A = B. A is also a point.",
        "There is P ∈ S with P = A. A is also a point.",
        "not (there is P ∈ S with P = A). P is also a point.",
    ] {
        let sentences = Written::new(text, "front-end", 0).sentences();
        let why = sentences[0].read(&g, &Sorts::new()).unwrap_err();
        assert!(why.message.contains("and none stands before it"), "{text}");
    }
}

/// The sentences after a meaning name letters it writes, give each letter
/// one range, and add a condition only to a `there exists`.
#[test]
fn a_meanings_sentences_are_held_to_what_it_writes() {
    let g = grammar();
    let define = |sentences: &str| {
        format!("define limit: lim(x → a) f(x) = L means\n       for all ε > 0, there exists δ > 0 such that if 0 < |x − a| < δ then |f(x) − L| < ε.\n{sentences}\n       f is a function from numbers to numbers.                         (D1)")
    };
    let unwritten = define("       ε, δ, x and y range over ℝ.");
    let message = limit_meaning(&unwritten, &g).unwrap_err();
    assert!(
        message.contains("names y, which the meaning does not write"),
        "{message}"
    );
    let unbound =
        define("       ε, δ and x range over ℝ.\n       ε is also chosen with ε < 1.");
    let message = limit_meaning(&unbound, &g).unwrap_err();
    assert!(
        message.contains("names ε, which no `there exists` of the meaning introduces"),
        "{message}"
    );
    let twice = define("       ε, δ and x range over ℝ.\n       δ ranges over ℚ.");
    let Declined(why) = define_parts(&twice) else {
        panic!("a range given twice reads");
    };
    let why = why.reason();
    assert!(why.contains("says what δ ranges over twice"), "{why}");
}

/// A part of a set written in braces, a range {1, …, n}, is a set of
/// numbers as surely as a set named by one letter: the letter a binder
/// makes a part of it is a set, so `|d|` is d's size. So is a member of the
/// power set of one, or of a set in brackets, as a printed claim writes it.
#[test]
fn a_part_of_a_range_is_a_set() {
    let g = grammar();
    let sorts: Sorts = [
        (Symbol::of("n"), Sort::of("number")),
        (Symbol::of("X"), Sort::of("set")),
        (Symbol::of("a"), Sort::of("number")),
    ]
    .into_iter()
    .collect();
    for text in [
        "|{d ⊆ {1, …, n} : |d| = 1}| = 0",
        "for all d ⊆ {1, …, n + 1}, |d| ≤ n + 1",
        "|{d ∈ 𝒫{1, …, n} : |d| = 1}| = 0",
        "|{S ∈ 𝒫(X ∖ {a}) : |S| = 1}| = 0",
    ] {
        let tree = Written::new(text, "front-end", 0)
            .formula()
            .unwrap()
            .read(&g, &sorts)
            .unwrap();
        let shape = tree.shape().to_string();
        assert!(
            shape.contains("cardinality") && !shape.contains("absolute-value"),
            "{text}: {shape}"
        );
    }
}
