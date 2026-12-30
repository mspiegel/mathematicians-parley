//! The lines of a proof: introductions, reasons, methods and steps.

use std::collections::BTreeSet;

use super::*;
use crate::sorts;

/// How a line introduces what it introduces.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Intro {
    Let,
    Assume,
    Suppose,
}

impl Intro {
    pub fn parse(word: &str) -> Option<Intro> {
        Some(match word {
            "let" => Intro::Let,
            "assume" => Intro::Assume,
            "suppose" => Intro::Suppose,
            _ => return None,
        })
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Intro::Let => "let",
            Intro::Assume => "assume",
            Intro::Suppose => "suppose",
        }
    }
}

impl fmt::Display for Intro {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A `let` or `assume` line of a statement.
///
/// In a record the text is what follows the keyword; in a proof file it is
/// the whole line, keyword and label included, as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hypothesis {
    pub kind: Intro,
    pub text: String,
    pub label: Option<String>,
    pub line: usize,
    /// The requires lines under an `assume` of a proof's statement: the
    /// conditions the operations it writes ask, each shown by a reason that
    /// rests on nothing below the line (`GRAMMAR.md`, requires lines). A
    /// record's hypotheses carry none.
    pub requires: Vec<Requires>,
}

impl Hypothesis {
    /// What the line says after its keyword, its label taken off: the
    /// formula of an `assume`, the introduction of a `let`. `path` is the
    /// file the line is in.
    pub fn body(&self, path: &str) -> Written {
        Written::new(body_text(self.kind, &self.text), path, self.line)
    }

    /// An `assume` of a proof's statement read as the step it would be, to
    /// ask the conditions of the operations it writes: its formula, resting
    /// on `above`, the labels of the statement's lines above it, with its
    /// requires lines the step's, standing where `after`, the proof's first
    /// step, stands. What it says is assumed, and is not checked as a step
    /// is.
    pub fn as_step(
        &self,
        above: &[String],
        after: &Step,
        path: &str,
        names: &Arc<Names>,
    ) -> Option<Step> {
        let label = self.label.clone()?;
        Some(Step {
            claim: self.body(path),
            just: Justification::lines(above.to_vec(), self.line, names),
            requires: self.requires.clone(),
            requires_within: Vec::new(),
            parts: Vec::new(),
            openers: Vec::new(),
            note: None,
            part_notes: IndexMap::new(),
            by_lines: Vec::new(),
            impossible: false,
            under_claim: None,
            reason_of: Some(ReadAs::Assume(label)),
            label: None,
            ..after.clone()
        })
    }
}

/// The line a step read from a let or a statement's `assume` is read from
/// (`Step::reason_of`), by its label.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadAs {
    /// A naming let, its reason or its rule.
    Let(String),
    /// An `assume` of the statement.
    Assume(String),
}

impl Opener {
    /// What the line says after its keyword, its label taken off
    /// (`Hypothesis::body`).
    pub fn body(&self, path: &str) -> Written {
        Written::new(body_text(self.kind, &self.text), path, self.line)
    }
}

/// A `let`, `assume` or `suppose` line after its keyword, without its label.
/// A record's hypothesis is kept without its keyword, and a proof file's
/// with it.
pub(super) fn body_text(kind: Intro, text: &str) -> String {
    let rest = match text.strip_prefix(kind.as_str()) {
        Some(rest) if rest.starts_with(char::is_whitespace) => rest,
        _ => text,
    };
    str::trim(&sorts::unlabel(rest)).to_string()
}

/// A statement's `ε, δ range over ℝ`: the set each of those letters belongs
/// to wherever a quantifier in the theorem writes a bound in place of the
/// set, "for all ε > 0". It introduces nothing and is not a hypothesis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Range {
    pub names: Vec<String>,
    pub set: String,
    /// The line as written, for a restatement to copy.
    pub text: String,
    pub line: usize,
}

impl Range {
    /// The line read as a range (`skeleton::range_line`), or None where it
    /// is some other line.
    pub fn read(text: &str, line: usize) -> Option<Range> {
        let said = skeleton::range_line(text)?;
        Some(Range {
            names: said.letters.iter().map(|l| l.to_string()).collect(),
            set: said.set.to_string(),
            text: text.to_string(),
            line,
        })
    }
}

/// A line opening a block: `suppose`, `let` or `assume`, with its label and
/// the part of the block it opens, where the block has parts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opener {
    pub kind: Intro,
    pub text: String,
    pub label: String,
    pub line: usize,
    pub part: Option<usize>,
    /// The line says `, which is the claim`: a case whose assumption is what
    /// the block claims, and which has no steps. The words are not in `text`.
    pub is_claim: bool,
    /// The line says `step N is true for k, the induction hypothesis`: the
    /// step part of induction N assumes N's statement at k, which is what
    /// the tree of N's claim "for all k ∈ X, …" says after the comma. The
    /// line writes no formula of its own; `text` holds its words.
    pub is_hypothesis: bool,
    /// The letter the induction hypothesis says it is for, the k of `true
    /// for k`; None for any other line.
    pub hypothesis_for: Option<String>,
    /// The line stands after its part's `by` line (`PartBy`): it opens the
    /// block of the method `by` names, not the part itself.
    pub after_by: bool,
}

/// A `by <method>` line in a part of a block, after the part's own openers
/// and before its first step: the part's steps prove what the part owes by
/// the block of that method, whose openers follow the line (`SYNTAX.md`,
/// Blocks). The method is `proof` or `contradiction`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartBy {
    /// The part, as `Opener::part` numbers it; None for a block with no
    /// parts.
    pub part: Option<usize>,
    pub method: Method,
    pub line: usize,
}

/// The openers of one part of a block, split at the part's `by` line.
pub struct PartOpening<'a> {
    /// The part's own openers, those its owner's method asks for.
    pub own: Vec<&'a Opener>,
    /// The part's `by` line, if it has one.
    pub by: Option<&'a PartBy>,
    /// The openers after the `by` line, which open its method's block.
    pub inner: Vec<&'a Opener>,
}

/// A `define` or naming `let` line as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefineLine {
    pub text: String,
    pub label: String,
    /// The file the line is written in.
    pub path: String,
    pub line: usize,
    /// For a let that says what kind of number its name is, the line under
    /// it giving the reason the term it names is one.
    pub reason: Option<Reason>,
    /// The requires lines under a naming let: what its reason's item asks
    /// for, and the conditions its rule needs (`GRAMMAR.md`, a naming let).
    /// A let with a reason is read as a requires line of the step below it
    /// with these above it (`Reason::under`); a function's speak of its
    /// parameter, a member of its domain.
    pub requires: Vec<Requires>,
}

/// The reason under a let that says a kind of number: a method or an item,
/// as a requires line's reason is written, and the line it is on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reason {
    /// The reason as written, for a message.
    pub how: String,
    pub line: usize,
    /// The reason as the skeleton reader cut it, as a requires line's is
    /// (`Requires::by`).
    pub by: Checked<Justification>,
}

impl Reason {
    /// The item the reason heads with, as a requires line's
    /// (`Requires::cited_item`).
    pub fn cited_item(&self) -> Option<(String, ItemKind)> {
        match &self.by {
            Ok(by) => by.head_item(),
            Err(_) => None,
        }
    }

    /// The lines and labels its `from` slot names, as a requires line's
    /// (`Requires::lines`).
    pub fn lines(&self) -> &[String] {
        match &self.by {
            Ok(by) => &by.from,
            Err(_) => &[],
        }
    }

    /// The values it gives what it cites, as a requires line's
    /// (`Requires::values`).
    pub fn values(&self) -> &Values {
        static NONE: Values = Values::NONE;
        match &self.by {
            Ok(by) => &by.values,
            Err(_) => &NONE,
        }
    }

    /// The reason as a requires line's, with no fact of its own written:
    /// what `fact` says it shows.
    pub fn shown(&self, fact: Written) -> Requires {
        Requires {
            fact,
            how: self.how.clone(),
            line: self.line,
            by: self.by.clone(),
        }
    }

    /// The step the reason of the let `d` is read under: `after`, the step
    /// below the let, with the let's requires lines and then the reason,
    /// showing `fact`, as its requires lines.
    pub fn under(&self, d: &DefineLine, after: &Step, fact: Written) -> Step {
        let mut requires = d.requires.clone();
        requires.push(self.shown(fact));
        Step {
            requires,
            reason_of: Some(ReadAs::Let(d.label.clone())),
            ..after.clone()
        }
    }
}

/// A requires line, `requires <fact>: <reason>`, cut into its fact and its
/// reason. The fact ends at the first colon written against the word before
/// it; a colon inside a fact stands apart, as in `g : [a, b] → ℝ` and
/// `{x ∈ ℕ : x > 1}`.
pub(super) fn requires_line(
    t: &str,
    path: &str,
    no: usize,
    names: &Arc<Names>,
) -> Checked<Requires> {
    let body = str::trim(&t["requires".len()..]);
    let chars: Vec<(usize, char)> = body.char_indices().collect();
    let split = chars.iter().enumerate().find_map(|(i, &(at, c))| {
        (c == ':' && i > 0 && !chars[i - 1].1.is_whitespace())
            .then(|| (&body[..at], &body[at + 1..]))
    });
    let Some((fact, how)) = split else {
        return Err(Problem::new(path, no, "requires line has no justification"));
    };
    Ok(Requires {
        fact: Written::new(str::trim(fact), path, no),
        how: str::trim(how).to_string(),
        line: no,
        by: cut_reason(how, path, no).map(|slots| {
            Justification::of(slots, no, names).shifted(skeleton::offset(t, how))
        }),
    })
}

/// A let that says what kind of number its name is, read with the sets the
/// notation records name a member of (`Grammar::members`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kinded {
    pub label: String,
    pub name: String,
    /// The set its kind is the members of, as a formula writes it: ℕ.
    pub set: String,
    /// What its reason shows, the term the let names in that set, as a
    /// requires line says it: `gcd(s, w) ∈ ℕ`.
    pub shown: Requires,
}

impl DefineLine {
    /// A part of the line that is formula text, its rule or a domain, as
    /// the skeleton reader cut it out (`define_parts`).
    pub fn formula(&self, part: &str) -> Written {
        Written::new(part, &self.path, self.line)
    }

    /// A rule of the line, one term or a term by cases, as the formula it
    /// is: a rule by cases is made from each case's value and condition.
    pub fn rule(&self, rule: &RuleText) -> Written {
        rule.written(&self.path, self.line)
    }

    /// The set an argument of the line runs over, as the formula it is:
    /// the set written, or for `X ⊆ A` the parts of A, made from A.
    pub fn domain(&self, p: &Param) -> Written {
        p.domain_written(&self.path, self.line)
    }

    /// The step the let would be, standing where `after`, the first step
    /// below it, stands (`GRAMMAR.md`, a naming let): it claims what the let
    /// says, `name = rule`, of every member of a function's domain, `for
    /// all x ∈ D, g(x) = rule`, so that its requires lines speak of that
    /// member; it cites the let's reason where it has one and the let
    /// otherwise; and the let's requires lines are its requires lines. None
    /// for a recursion or a phrase, which name no one term, and for a reason
    /// that does not cut, which `check_citations` reports.
    pub fn as_step(&self, after: &Step, names: &Arc<Names>) -> Option<Step> {
        let Built(DefineParts::One(one)) = define_parts(&self.text) else {
            return None;
        };
        let at = |text: &str| Written::new(text, &self.path, self.line);
        let mut claim = Written::let_says(
            at(&one.head),
            self.rule(&one.body),
            &self.path,
            self.line,
        );
        for p in one.params.iter().rev() {
            claim = Written::every_member(
                at(&p.name),
                self.domain(p),
                claim,
                &self.path,
                self.line,
            );
        }
        let mut just = match &self.reason {
            Some(reason) => reason.by.clone().ok()?,
            None => {
                let labels = skeleton::Labels {
                    defines: vec![self.label.clone()],
                    phrases: Vec::new(),
                };
                let cut =
                    skeleton::cut(&self.label, &self.path, self.line, &labels).ok()?;
                Justification::of(cut, self.line, names)
            }
        };
        just.line = self.line;
        Some(Step {
            claim,
            just,
            requires: self.requires.clone(),
            parts: Vec::new(),
            openers: Vec::new(),
            line: after.line,
            note: None,
            part_notes: IndexMap::new(),
            by_lines: Vec::new(),
            impossible: false,
            under_claim: None,
            reason_of: Some(ReadAs::Let(self.label.clone())),
            label: None,
            ..after.clone()
        })
    }

    /// The let read with its kind of number, where it says one; None where
    /// it says none. A kind no record names a member of is a defect.
    pub fn kinded(
        &self,
        path: &str,
        members: &IndexMap<String, String>,
    ) -> Checked<Option<Kinded>> {
        let Built(DefineParts::One(one)) = define_parts(&self.text) else {
            return Ok(None);
        };
        let (Some(kind), Some(reason)) = (&one.kind, &self.reason) else {
            return Ok(None);
        };
        let Some(set) = members.get(kind) else {
            let known: Vec<&str> = members.keys().map(String::as_str).collect();
            return Err(Problem::new(
                path,
                self.line,
                format!(
                    "let {} says its name is {}, and the kinds of number are {}",
                    self.label,
                    repr(kind),
                    known.join("; ")
                ),
            ));
        };
        // A function's define says no kind: the numbers its values are
        // among are its rule's, and a later line says any other, wider or
        // narrower, with its own reason (`SYNTAX.md`).
        if !one.params.is_empty() {
            return Err(Problem::new(
                path,
                self.line,
                format!(
                    "let {} says a kind of number of a function; a function's define says none, and a line below it says which numbers its values are among, as `for all x ∈ D, {}(x) ∈ ℤ` or `{} : D → ℝ`",
                    self.label, one.name, one.name
                ),
            ));
        }
        let shown = Written::member(
            self.rule(&one.body),
            Written::new(set, path, self.line),
            path,
            reason.line,
        );
        Ok(Some(Kinded {
            label: self.label.clone(),
            name: one.name.clone(),
            set: set.clone(),
            shown: reason.shown(shown),
        }))
    }
}

/// An import of a define from a proof file: `import definition
/// proofs/tri/T as U (D1)`. Its label is what a line of the importing file
/// cites it by, as it cites a define of its own, and a file that never
/// writes the define out gives none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub module: String,
    pub name: String,
    pub alias: String,
    pub line: usize,
    pub label: Option<String>,
}

/// An import of a library function the file applies, by its name, from the
/// library file that declares it: `import definition
/// stdlib/divisibility/gcd`. Its words are read as any item's are, and it
/// is a function because the
/// definition it names has `sort` and `metamath-builds` lines
/// (`link_functions`). It
/// takes no `as`, since the library's name for it is the one every formula
/// reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionImport {
    /// The kind its keyword says.
    pub kind: ItemKind,
    pub module: String,
    pub name: String,
    pub line: usize,
}

/// An import of an item a step cites by its prefix and name: a library
/// axiom, theorem or definition, marked mundane or not, or a theorem of a
/// proof file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemImport {
    /// What a citation of it writes, which its keywords say: `mun:` where
    /// they open with `mundane`, and the kind's prefix otherwise.
    pub kind: ItemKind,
    /// Its keywords as one text, which is the header of the record it names
    /// before the name: `mundane theorem`, `axiom`.
    pub said: String,
    pub module: String,
    pub name: String,
    /// The name the file cites it by: its own, or the one after `as`.
    pub alias: String,
    pub line: usize,
    /// `module/name`, interned once where the import is read: what the
    /// item is known by everywhere, asked for at every theorem the file
    /// reads.
    full: Symbol,
}

impl ItemImport {
    pub fn new(
        kind: ItemKind,
        said: String,
        module: &str,
        name: &str,
        alias: &str,
        line: usize,
    ) -> ItemImport {
        ItemImport {
            kind,
            said,
            module: module.to_string(),
            name: name.to_string(),
            alias: alias.to_string(),
            line,
            full: Symbol::of(&format!("{module}/{name}")),
        }
    }

    pub fn full(&self) -> Symbol {
        self.full
    }
}

/// A `forbid` line: an item the file does not import, named as an import of
/// it would name it, `forbid theorem stdlib/geometry/law-of-cosines`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forbid {
    /// Its keywords as one text, which is the header of the record it names
    /// before the name: `mundane theorem`, `axiom`.
    pub said: String,
    pub module: String,
    pub name: String,
    pub line: usize,
}

impl Forbid {
    pub fn full(&self) -> String {
        format!("{}/{}", self.module, self.name)
    }
}

/// What each name a proof file cites stands for.
///
/// An import says where an item comes from, so a citation writes only its
/// name: `thm:prime-factor` is the item imported under that name, and a name
/// no import gives is a theorem of the citing file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Names {
    pub module: String,
    /// Each imported item, by the name the file cites it by, with its full
    /// name. Where two imports give one name the first is kept, and the
    /// checker is what says there are two.
    pub imported: IndexMap<String, String>,
}

impl Names {
    /// The full name a citation written in the file means, `thm:x` or bare.
    /// Whether anything has that name is the caller's to ask.
    pub fn full(&self, cited: &str) -> String {
        let name = cited_name(cited);
        match self.imported.get(name) {
            Some(full) => full.clone(),
            None => format!("{}/{name}", self.module),
        }
    }
}

/// A `requires` line: the fact, and how it is justified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Requires {
    pub fact: Written,
    /// The reason as written, for a message.
    pub how: String,
    pub line: usize,
    /// The reason as the skeleton reader cut it (`skeleton::cut_reason`):
    /// a justification as a step's, or the lines it rests on; a defect
    /// where it is neither, which the checker reports (`check_reason`).
    pub by: Checked<Justification>,
}

impl Requires {
    /// The item the reason heads with, `mun:x`, and the kind its prefix
    /// says; None for a reason that is a method or its lines, and for one
    /// the reader could not cut, which the checker reports.
    pub fn cited_item(&self) -> Option<(String, ItemKind)> {
        match &self.by {
            Ok(by) => by.head_item(),
            Err(_) => None,
        }
    }

    /// The reason, or the defect it is.
    pub fn by(&self) -> Checked<&Justification> {
        self.by.as_ref().map_err(Clone::clone)
    }

    /// The lines and labels the reason's `from` slot names, in order; none
    /// for a reason the reader could not cut, which the checker reports.
    pub fn lines(&self) -> &[String] {
        match &self.by {
            Ok(by) => &by.from,
            Err(_) => &[],
        }
    }

    /// Whether the reason names a line inside the block of `step`, as a
    /// `proof` step's condition shown at its block's `let` does
    /// (`Step::requires_within`). The theorem's step, proved `by` a method
    /// in the header, holds every numbered step; the suffices line's holds
    /// none.
    pub fn cites_within(&self, step: &StepPlace) -> bool {
        self.lines()
            .iter()
            .filter_map(|r| StepNo::parse(r))
            .any(|r| {
                let r = StepPlace::Step(r);
                r != *step && step.contains(&r)
            })
    }

    /// Everything the reason cites (`Justification::refs`); none for a
    /// reason the reader could not cut.
    pub fn refs(&self) -> &[String] {
        match &self.by {
            Ok(by) => &by.refs,
            Err(_) => &[],
        }
    }

    /// Whether the reason is the method `method`.
    pub fn is(&self, method: Method) -> bool {
        self.by.as_ref().is_ok_and(|by| by.head.is(method))
    }

    /// Whether the reason names lines and nothing else, `from 8`.
    pub fn is_lines(&self) -> bool {
        self.by.as_ref().is_ok_and(|by| by.head == Head::Lines)
    }

    /// The values the reason gives what it cites; none for a reason the
    /// reader could not cut.
    pub fn values(&self) -> &Values {
        static NONE: Values = Values::NONE;
        match &self.by {
            Ok(by) => &by.values,
            Err(_) => &NONE,
        }
    }
}

/// A step's number, as the text writes it: 3.1.2. It has at least one
/// part, which `StepNo::new` holds, so its first and last parts are always
/// there to read; the step a theorem proved `by` a method is has no number,
/// and is `StepPlace::Theorem`, not a `StepNo`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StepNo(Vec<u32>);

impl StepNo {
    /// The number with these parts; None where there are none.
    pub fn new(parts: Vec<u32>) -> Option<StepNo> {
        (!parts.is_empty()).then_some(StepNo(parts))
    }

    /// A step at the top level, numbered `n`.
    pub fn top(n: u32) -> StepNo {
        StepNo(vec![n])
    }

    /// Step `n` in this step's block: 3.1 of 3.
    pub fn child(&self, n: u32) -> StepNo {
        self.joined(&[n])
    }

    /// This number with `rest` after it: 3.1.2 of 3 and [1, 2].
    pub fn joined(&self, rest: &[u32]) -> StepNo {
        let mut parts = self.0.clone();
        parts.extend_from_slice(rest);
        StepNo(parts)
    }

    pub fn parts(&self) -> &[u32] {
        &self.0
    }

    /// This number with its part `at` set to `value`: 4.5.1 of 4.2.1 for
    /// at = 1, value = 5.
    pub fn with(&self, at: usize, value: u32) -> StepNo {
        let mut parts = self.0.clone();
        parts[at] = value;
        StepNo(parts)
    }

    /// The place of the step whose block this one is in: the theorem's own
    /// step for a step at the top level.
    pub fn parent(&self) -> StepPlace {
        match StepNo::new(self.0[..self.0.len() - 1].to_vec()) {
            Some(number) => StepPlace::Step(number),
            None => StepPlace::Theorem,
        }
    }

    /// The first `k` parts, at least one: 3.1 of 3.1.2 for k = 2.
    pub fn prefix(&self, k: usize) -> StepNo {
        StepNo(self.0[..k.clamp(1, self.0.len())].to_vec())
    }

    /// How many parts the number has: 1 for a top-level step.
    pub fn depth(&self) -> usize {
        self.0.len()
    }

    /// The top-level step this one is in, or is: 3 of 3.1.2.
    pub fn first(&self) -> u32 {
        self.0[0]
    }

    pub fn last(&self) -> u32 {
        self.0[self.0.len() - 1]
    }

    /// Whether this number is `other` or a step in its block, at any depth.
    pub fn starts_with(&self, other: &StepNo) -> bool {
        self.0.starts_with(&other.0)
    }

    /// Parsed from a reference such as `3.1`; None where `text` is not a
    /// step number (`skeleton::is_number`).
    pub fn parse(text: &str) -> Option<StepNo> {
        if !skeleton::is_number(text) {
            return None;
        }
        let parts: Option<Vec<u32>> = text.split('.').map(|x| x.parse().ok()).collect();
        StepNo::new(parts?)
    }
}

impl fmt::Display for StepNo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, n) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            write!(f, "{n}")?;
        }
        Ok(())
    }
}

/// A step number written as the text writes it.
pub fn fmt(number: &StepNo) -> String {
    number.to_string()
}

/// Where a step stands: the step a theorem proved `by` a method is, which
/// the page gives no number, a numbered step, or the justification of a
/// `suffices` line, read as a step claiming the `then` line. The theorem's
/// step comes before every numbered one, and every top-level step is in its
/// block. The `suffices` line's step comes after them all, beside the
/// theorem's step and in no block, as a step 2 citing a step 1 holding the
/// proof would.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum StepPlace {
    Theorem,
    Step(StepNo),
    Closing,
}

impl StepPlace {
    /// The step's number; None for the theorem's own step and the
    /// `suffices` line's.
    pub fn number(&self) -> Option<&StepNo> {
        match self {
            StepPlace::Step(number) => Some(number),
            StepPlace::Theorem | StepPlace::Closing => None,
        }
    }

    pub fn is_theorem(&self) -> bool {
        matches!(self, StepPlace::Theorem)
    }

    /// Whether this is the step a `suffices` line's justification is.
    pub fn is_closing(&self) -> bool {
        matches!(self, StepPlace::Closing)
    }

    /// How deep the step stands: 0 for the theorem's own step and for the
    /// `suffices` line's, which stands beside it outside its block, and 1
    /// for a top-level step.
    pub fn depth(&self) -> usize {
        self.number().map_or(0, StepNo::depth)
    }

    /// The place `k` levels down the way to this step: the theorem's own
    /// step for k = 0, the top-level step for k = 1. The `suffices` line's
    /// step is in no block, and is its own place at every level.
    pub fn prefix(&self, k: usize) -> StepPlace {
        match self {
            StepPlace::Step(number) if k > 0 => StepPlace::Step(number.prefix(k)),
            StepPlace::Closing => StepPlace::Closing,
            _ => StepPlace::Theorem,
        }
    }

    /// The place of the step whose block this one is in; the theorem's own
    /// step and the `suffices` line's are in no block, and are given their
    /// own place again.
    pub fn parent(&self) -> StepPlace {
        match self {
            StepPlace::Theorem => StepPlace::Theorem,
            StepPlace::Step(number) => number.parent(),
            StepPlace::Closing => StepPlace::Closing,
        }
    }

    /// Step `n` in this step's block: step `n` at the top level for the
    /// theorem's own step, and for the `suffices` line's, which opens none.
    pub fn child(&self, n: u32) -> StepNo {
        match self {
            StepPlace::Step(number) => number.child(n),
            StepPlace::Theorem | StepPlace::Closing => StepNo::top(n),
        }
    }

    /// Whether the step at `other` is this one or in its block, at any depth:
    /// every numbered step is in the theorem's, and the `suffices` line's
    /// is in none.
    pub fn contains(&self, other: &StepPlace) -> bool {
        match (self, other) {
            (StepPlace::Closing, StepPlace::Closing) => true,
            (StepPlace::Theorem, StepPlace::Closing) | (StepPlace::Closing, _) => false,
            (StepPlace::Theorem, _) => true,
            (StepPlace::Step(_), StepPlace::Theorem | StepPlace::Closing) => false,
            (StepPlace::Step(mine), StepPlace::Step(theirs)) => {
                theirs.starts_with(mine)
            }
        }
    }
}

impl PartialEq<StepNo> for StepPlace {
    fn eq(&self, other: &StepNo) -> bool {
        self.number() == Some(other)
    }
}

impl From<StepNo> for StepPlace {
    fn from(number: StepNo) -> StepPlace {
        StepPlace::Step(number)
    }
}

/// A numbered step as its number; the theorem's own step, which the page
/// gives none, as `the theorem`, and a `suffices` line's as `the suffices
/// line`.
impl fmt::Display for StepPlace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StepPlace::Theorem => f.write_str("the theorem"),
            StepPlace::Step(number) => number.fmt(f),
            StepPlace::Closing => f.write_str("the suffices line"),
        }
    }
}

/// What a citation's prefix or an import's keyword says of the item it names:
/// that a proof takes it for granted, `mun:`, or otherwise its kind. Only a
/// theorem or a lemma is ever taken for granted, so `mun:` names one of
/// those. A lemma is cited `lem:` and a theorem `thm:`, and neither prefix
/// names the other.
///
/// The elaborator reads whether a step unfolds what it cites from the
/// record, not from this (`DATABASE.md`, "Record kinds").
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ItemKind {
    Axiom,
    Theorem,
    Lemma,
    Mundane,
    Definition,
}

pub const ITEM_KINDS: [ItemKind; 5] = [
    ItemKind::Axiom,
    ItemKind::Theorem,
    ItemKind::Lemma,
    ItemKind::Mundane,
    ItemKind::Definition,
];

impl ItemKind {
    /// What a citation writes before the item's name.
    pub fn prefix(self) -> &'static str {
        match self {
            ItemKind::Axiom => "axi",
            ItemKind::Theorem => "thm",
            ItemKind::Lemma => "lem",
            ItemKind::Mundane => "mun",
            ItemKind::Definition => "def",
        }
    }

    pub fn from_prefix(prefix: &str) -> Option<ItemKind> {
        ITEM_KINDS.into_iter().find(|k| k.prefix() == prefix)
    }

    /// What a citation of an item of `kind` writes: `mun:` where its header
    /// is marked mundane, and its kind's prefix otherwise.
    pub fn of(kind: RecordKind, mundane: bool) -> ItemKind {
        if mundane {
            return ItemKind::Mundane;
        }
        match kind {
            RecordKind::Axiom => ItemKind::Axiom,
            RecordKind::Definition => ItemKind::Definition,
            RecordKind::Lemma => ItemKind::Lemma,
            _ => ItemKind::Theorem,
        }
    }

    /// What a citation of a library record writes.
    pub fn of_record(r: &Record) -> ItemKind {
        ItemKind::of(r.kind, r.mundane)
    }
}

/// The methods a justification may open with, in the order a line is tried
/// against them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Method {
    Obtain,
    Exhibit,
    Substitute,
    Instantiate,
    Algebra,
    GroupAlgebra,
    RingAlgebra,
    Arithmetic,
    RealArithmetic,
    Inequalities,
    Transitivity,
    Antisymmetry,
    Membership,
    Inspection,
    Join,
    /// `join` of one line (`SYNTAX.md`): read as `join` reads it.
    Restate,
    Contradiction,
    Proof,
    Induction,
    Cases,
    BothDirections,
    Calculation,
}

pub const METHODS: [Method; 22] = [
    Method::Obtain,
    Method::Exhibit,
    Method::Substitute,
    Method::Instantiate,
    Method::Algebra,
    Method::GroupAlgebra,
    Method::RingAlgebra,
    Method::Arithmetic,
    Method::RealArithmetic,
    Method::Inequalities,
    Method::Transitivity,
    Method::Antisymmetry,
    Method::Membership,
    Method::Inspection,
    Method::Join,
    Method::Restate,
    Method::Contradiction,
    Method::Proof,
    Method::Induction,
    Method::Cases,
    Method::BothDirections,
    Method::Calculation,
];

impl Method {
    pub fn as_str(self) -> &'static str {
        match self {
            Method::Obtain => "obtain",
            Method::Exhibit => "exhibit",
            Method::Substitute => "substitute",
            Method::Instantiate => "instantiate",
            Method::Algebra => "algebra",
            Method::GroupAlgebra => "group algebra",
            Method::RingAlgebra => "ring algebra",
            Method::Arithmetic => "arithmetic",
            Method::RealArithmetic => "real arithmetic",
            Method::Inequalities => "inequalities",
            Method::Transitivity => "transitivity",
            Method::Antisymmetry => "antisymmetry",
            Method::Membership => "membership",
            Method::Inspection => "inspection",
            Method::Join => "join",
            Method::Restate => "restate",
            Method::Contradiction => "contradiction",
            Method::Proof => "proof",
            Method::Induction => "induction",
            Method::Cases => "cases",
            Method::BothDirections => "both directions",
            Method::Calculation => "calculation",
        }
    }

    /// Whether this method opens a block of steps.
    pub fn takes_block(self) -> bool {
        matches!(
            self,
            Method::Contradiction
                | Method::Proof
                | Method::Induction
                | Method::Cases
                | Method::BothDirections
                | Method::Calculation
        )
    }
}

/// What a justification opens with.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    /// An item, with the name as the citation writes it.
    Item {
        kind: ItemKind,
        cited: String,
    },
    Method(Method),
    /// A define, cited by its label.
    Define,
    /// A requires line's reason that names lines and nothing else, `from 8`:
    /// the fact is one of them, or what they say together.
    Lines,
    /// A requires line's reason that names one manipulation of the one line
    /// it cites, `weakening, from 2.1` (`METHODS.md`, inequalities, Rows).
    Manipulation(Manipulation),
}

/// A manipulation of one relation, as a requires line names it: what a row
/// of an `inequalities` step's rows names (`RowReason`), but for the line it
/// writes out. The term `adding` and `multiplying by` write is kept as
/// written, and read where the line is checked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Manipulation {
    Adding(String),
    Multiplying(String),
    Restate,
    Weakening,
}

impl Manipulation {
    /// The manipulation a reason opens with, and the rest of it after the
    /// words: `weakening, from 2.1` is weakening and `, from 2.1`. None for
    /// a reason that opens otherwise.
    pub fn opening(reason: &str) -> Option<(Manipulation, &str)> {
        let reason = str::trim(reason);
        // `algebra, from L` is the method, which rewrites an equation's or a
        // disequality's sides itself.
        for (word, made) in [
            ("restate", Manipulation::Restate),
            ("weakening", Manipulation::Weakening),
        ] {
            if let Some(rest) = reason.strip_prefix(word) {
                if rest.is_empty() || rest.starts_with(',') {
                    return Some((made, rest));
                }
            }
        }
        for word in ["adding ", "multiplying by "] {
            let Some(rest) = reason.strip_prefix(word) else {
                continue;
            };
            let (term, after) = match rest.find(", from") {
                Some(at) => (&rest[..at], &rest[at..]),
                None => (rest, ""),
            };
            let term = str::trim(term).to_string();
            let made = if word == "adding " {
                Manipulation::Adding(term)
            } else {
                Manipulation::Multiplying(term)
            };
            return Some((made, after));
        }
        None
    }

    /// The row reason this is, its term read at `path`'s `line`.
    pub fn as_row(&self, path: &str, line: usize) -> RowReason {
        match self {
            Manipulation::Adding(t) => RowReason::Adding(Written::new(t, path, line)),
            Manipulation::Multiplying(c) => {
                RowReason::Multiplying(Written::new(c, path, line))
            }
            Manipulation::Restate => RowReason::Restate,
            Manipulation::Weakening => RowReason::Weakening,
        }
    }
}

impl fmt::Display for Manipulation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Manipulation::Adding(t) => write!(f, "adding {t}"),
            Manipulation::Multiplying(c) => write!(f, "multiplying by {c}"),
            Manipulation::Restate => f.write_str("restate"),
            Manipulation::Weakening => f.write_str("weakening"),
        }
    }
}

impl Head {
    pub fn is_item(&self) -> bool {
        matches!(self, Head::Item { .. })
    }

    pub fn is(&self, method: Method) -> bool {
        *self == Head::Method(method)
    }

    pub fn method(&self) -> Option<Method> {
        match self {
            Head::Method(m) => Some(*m),
            _ => None,
        }
    }

    /// Whether this head opens a block of steps.
    pub fn takes_block(&self) -> bool {
        self.method().is_some_and(Method::takes_block)
    }
}

impl fmt::Display for Head {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Head::Item { kind, cited } => write!(f, "{}:{cited}", kind.prefix()),
            Head::Method(m) => f.write_str(m.as_str()),
            Head::Define => f.write_str("define"),
            Head::Lines => f.write_str("from"),
            Head::Manipulation(m) => write!(f, "{m}"),
        }
    }
}

/// A step's justification, or a requires line's reason, as the skeleton
/// reader cut it (`skeleton::cut`): its head and the slots it fills.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Justification {
    pub head: Head,
    /// The text cut, for a message.
    pub text: String,
    pub line: usize,
    /// Everything cited, in order (`Slots::refs`), and each line a
    /// calculation's chain cites.
    pub refs: Vec<String>,
    /// An instantiate's `in …`.
    pub target: Option<String>,
    /// The values the justification gives what it cites.
    pub values: Values,
    /// Each line of a calculation's chain, with the line it is on.
    pub chain: Vec<(String, usize)>,
    /// Each row of an `inequalities` step with no `from`, with the line it
    /// is on (`GRAMMAR.md`, inequality rows).
    pub rows: Vec<(String, usize)>,
    /// What the names its file cites stand for.
    pub names: Arc<Names>,
    /// The define's label, where the head is a define.
    pub defined: Option<String>,
    /// The line this step's claim is the opposite of, `contradicting 3.6`,
    /// which closes a contradiction block or ends a case that cannot occur.
    pub contradicting: Option<String>,
    /// What an `obtain` names, in order.
    pub obtained: Vec<String>,
    /// The item an `obtain` takes its objects from, `thm:x`.
    pub obtained_from: Option<String>,
    /// The `from` slot's lines and labels, in order.
    pub from: Vec<String>,
    /// A substitute's equation, as written.
    pub equation: Option<Written>,
    /// Where a substitute takes its equation from.
    pub source: Option<Source>,
    /// The line or label a substitute puts its equation into.
    pub into: Option<Place>,
    /// The letter an induction is on.
    pub on: Option<String>,
    /// Where an induction starts, `starting at m`.
    pub start: Option<String>,
    /// Why the justification matches no production of `GRAMMAR.md`; None
    /// where it matches one. Both tools read a justification only once it
    /// matches, so each refuses the same text in the same words.
    pub unproduced: Option<String>,
    /// Every line and label it names, `contradicting`'s among them, each
    /// with where it is written in the text the reader was given: the
    /// step's line, from `line` on, or a requires line's reason.
    pub cited: Vec<Cite>,
}

impl Justification {
    /// A justification as the skeleton reader cut it, read in a file whose
    /// citations mean what `names` says.
    pub fn of(slots: Slots, line: usize, names: &Arc<Names>) -> Justification {
        Justification {
            refs: slots.refs(),
            cited: slots.cited,
            values: Values::of(&slots.values),
            head: slots.head,
            text: slots.text,
            line,
            target: slots.target,
            chain: Vec::new(),
            rows: Vec::new(),
            names: names.clone(),
            defined: slots.defined,
            contradicting: slots.contradicting,
            obtained: slots.obtained,
            obtained_from: slots.obtained_from,
            from: slots.from,
            equation: slots.equation,
            source: slots.source,
            into: slots.into,
            on: slots.on,
            start: slots.start,
            unproduced: slots.unproduced,
        }
    }

    /// A justification the page does not write, naming `from` and nothing
    /// else (`Head::Lines`): what a line read as a step rests on.
    pub fn lines(from: Vec<String>, line: usize, names: &Arc<Names>) -> Justification {
        Justification {
            head: Head::Lines,
            text: String::new(),
            line,
            refs: from.clone(),
            target: None,
            values: Values::NONE,
            chain: Vec::new(),
            rows: Vec::new(),
            names: names.clone(),
            defined: None,
            contradicting: None,
            obtained: Vec::new(),
            obtained_from: None,
            from,
            equation: None,
            source: None,
            into: None,
            on: None,
            start: None,
            unproduced: None,
            cited: Vec::new(),
        }
    }

    /// The justification read from text that starts `by` bytes into its
    /// line, with what it cites placed in the line.
    pub fn shifted(mut self, by: usize) -> Justification {
        for c in &mut self.cited {
            c.at += by;
        }
        self
    }

    /// Each line and label the justification cites, once, in the order it
    /// first cites them (`refs`): its own, the line it substitutes into, and
    /// those its chain's lines and rows cite.
    pub fn cited_once(&self) -> Vec<String> {
        let mut seen = BTreeSet::new();
        self.refs
            .iter()
            .filter(|r| seen.insert(r.as_str()))
            .cloned()
            .collect()
    }

    /// Whether the justification is written only with a `from`: one naming
    /// lines and nothing else, a manipulation of the one it names, a method
    /// that puts its lines together (`skeleton::needs_from`), or an
    /// `obtain` from a line.
    pub fn needs_from(&self) -> bool {
        match &self.head {
            Head::Lines | Head::Manipulation(_) => true,
            Head::Method(Method::Obtain) => self.obtained_from.is_none(),
            Head::Method(method) => skeleton::needs_from(*method),
            _ => false,
        }
    }

    /// The full name a citation written in this justification's file means.
    pub fn item(&self, cited: &str) -> String {
        self.names.full(cited)
    }

    /// The item the justification cites, as `thm:x` or another prefix:
    /// either the head is the item, or the step obtains from one. `obtain
    /// c: axi:completeness S := S, from 5, 2, 7` owes the item's hypotheses
    /// as surely as a step headed by it does.
    pub fn cited_item(&self) -> Option<String> {
        match &self.head {
            Head::Item { .. } => Some(self.head.to_string()),
            _ => self.obtained_from.clone(),
        }
    }

    /// The item a reason heads with, `mun:x`, and the kind its prefix says;
    /// None for a reason that is a method or its lines.
    pub fn head_item(&self) -> Option<(String, ItemKind)> {
        match &self.head {
            Head::Item { kind, .. } => Some((self.head.to_string(), *kind)),
            _ => None,
        }
    }
}

/// One step of a proof: a numbered one, or the step a theorem proved `by` a
/// method is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub number: StepPlace,
    pub claim: Written,
    pub just: Justification,
    pub requires: Vec<Requires>,
    /// The requires lines that name a line inside the step's own block
    /// (`Requires::cites_within`): a `proof` step's conditions, shown by
    /// lines its block proves at the block's `let` (`SYNTAX.md`). They are
    /// read at the end of the block, not before the step, so the checker
    /// checks them on their own and no backend proves them as the step's.
    pub requires_within: Vec<Requires>,
    /// The part markers of the block it owns, with their lines.
    pub parts: Vec<(String, usize)>,
    pub openers: Vec<Opener>,
    pub line: usize,
    /// Which part of its parent's block this step sits in.
    pub part: Option<usize>,
    /// What the block it opens does, with the line it is said on.
    pub note: Option<(String, usize)>,
    /// What each part of its block does, by the part's index.
    pub part_notes: IndexMap<usize, (String, usize)>,
    /// The `by` lines of its block's parts, at most one a part.
    pub by_lines: Vec<PartBy>,
    /// The claim says `, which is impossible`: a closed fact `arithmetic`
    /// shows false, which ends a contradiction block on this step.
    pub impossible: bool,
    /// The line this is read from as the step it would be, so that a message
    /// names that line: a let's reason (`Reason::under`) or rule
    /// (`DefineLine::as_step`), or an `assume` of the statement
    /// (`Hypothesis::as_step`). None for a step the proof writes.
    pub reason_of: Option<ReadAs>,
    /// Of a reason read as the step it would be (`reason_as_step`), the
    /// claim of the step it stands under: a step said of every member in one
    /// line has its requires lines and its chain's lines speak of that member
    /// (`SYNTAX.md`), and so does the reason read as a step. None for a step
    /// the proof writes, which speaks of its own claim's.
    pub under_claim: Option<Written>,
    /// The label of the goal a `suffices` line names, on the theorem's own
    /// step, which claims that goal: the line's justification cites the
    /// step by it. None for every other step, which is cited by its number.
    pub label: Option<String>,
}

impl Step {
    pub fn claim_text(&self) -> String {
        self.claim.text().to_string()
    }

    /// The claim whose member the step's lines speak of: the claim of the
    /// step a reason read as a step stands under (`under_claim`), or the
    /// step's own.
    pub fn member_claim(&self) -> &Written {
        self.under_claim.as_ref().unwrap_or(&self.claim)
    }

    /// The step as a message names it: `step 4`, `let D1` for a let's
    /// reason read as a step, or `the theorem` for the step a theorem proved
    /// `by` a method is (`proves_theorem`).
    pub fn called(&self) -> String {
        match &self.reason_of {
            Some(ReadAs::Let(label)) => format!("let {label}"),
            Some(ReadAs::Assume(label)) => format!("hypothesis {label}"),
            None if self.proves_theorem() || self.number.is_closing() => {
                self.number.to_string()
            }
            None => format!("step {}", self.number),
        }
    }

    /// What a citation of the step writes: its number, or the label of the
    /// goal it claims where a `suffices` line names one (`label`).
    pub fn reference(&self) -> String {
        match &self.label {
            Some(label) => label.clone(),
            None => self.number.to_string(),
        }
    }

    /// What a citation of the step writes, where one may cite it: a
    /// numbered step's number, or the label of a `suffices` line's goal.
    /// None for the theorem's step with no such goal, and for the line's
    /// own step, which nothing cites.
    pub fn cited_as(&self) -> Option<String> {
        match (self.number.number(), &self.label) {
            (Some(n), _) => Some(n.to_string()),
            (None, Some(label)) => Some(label.clone()),
            (None, None) => None,
        }
    }

    /// The openers of `part` of its block (None for a block with no parts),
    /// split at the part's `by` line.
    pub fn opening(&self, part: Option<usize>) -> PartOpening<'_> {
        let (inner, own) = self
            .openers
            .iter()
            .filter(|o| o.part == part)
            .partition(|o| o.after_by);
        PartOpening {
            own,
            by: self.by_lines.iter().find(|b| b.part == part),
            inner,
        }
    }

    /// A part of its block as a message names it: `case 2 of step 4`, `the
    /// step part of step 3`, `direction 1 of the theorem`; for a block with
    /// no parts, `the proof block of step 4`, or the step itself.
    pub fn part_called(&self, part: Option<usize>) -> String {
        let called = self.called();
        let Some(index) = part else {
            return if self.just.head.is(Method::Proof) {
                format!("the proof block of {called}")
            } else {
                called
            };
        };
        let Some((marker, _)) = self.parts.get(index) else {
            return called;
        };
        let nth = self.parts[..=index]
            .iter()
            .filter(|(m, _)| m == marker)
            .count();
        match marker.as_str() {
            "case" | "direction" => format!("{marker} {nth} of {called}"),
            _ => format!("the {marker} part of {called}"),
        }
    }

    /// The method whose block `part` of its block ends: the part's `by`
    /// method, or else the step's own.
    pub fn closing(&self, part: Option<usize>) -> Option<Method> {
        match self.by_lines.iter().find(|b| b.part == part) {
            Some(by) => Some(by.method),
            None => self.just.head.method(),
        }
    }

    /// Whether this is the step a theorem proved `by` a method is: at
    /// `StepPlace::Theorem`, its claim the theorem's conclusion, and every
    /// step of the proof in its block.
    pub fn proves_theorem(&self) -> bool {
        self.number.is_theorem() && self.reason_of.is_none()
    }

    /// What the step is, in a message: `step`, `let` or `hypothesis`.
    pub fn kind_word(&self) -> &'static str {
        match self.reason_of {
            Some(ReadAs::Let(_)) => "let",
            Some(ReadAs::Assume(_)) => "hypothesis",
            None => "step",
        }
    }

    /// The requires lines the reason on `line` rests on besides what it
    /// names. A requires line rests on none (`SYNTAX.md`). A chain line's
    /// reason is no requires line, and rests on all of its step's, as the
    /// step does (`ChainLine::reason`). A let's reason, read as a step
    /// (`Reason::under`), rests on the let's requires lines, which stand
    /// under it on the page: it is the line above them all.
    pub fn requires_under(&self, line: usize) -> impl Iterator<Item = &Requires> {
        let chain_line = !self.requires.iter().any(|o| o.line == line);
        let reason = chain_line
            || (matches!(self.reason_of, Some(ReadAs::Let(_)))
                && self.requires.iter().all(|o| o.line >= line));
        self.requires
            .iter()
            .filter(move |o| reason && o.line != line)
    }
}
