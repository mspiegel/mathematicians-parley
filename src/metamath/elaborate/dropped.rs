//! The formulas a reason reads with its identity elements dropped, as the
//! checker records them (`CheckedTheorem::identities_dropped`): each drop
//! is proved by the operation's identity law, where the record places it,
//! and what it leaves is a number as the record says it is shown
//! (`IdentityDropped::shown`).

use super::*;
use crate::checker::record::{DefineAt, DroppedIn, IdentityDropped, ReadWithout};
use crate::matching::{Meeting, Tree};
use crate::metamath::matcher::Reads;
use crate::metamath::state::{Assumed, PlacedDrops};
use crate::metamath::tables::Row;
use crate::notations::FUNCTION_TYPE;
use crate::rules::System;

/// The place of a function type's domain among its parts: D of f : D → E.
const FUNCTION_DOMAIN: usize = 1;

/// Whether `read` is a line the reason holds as a fact: a line it cites, a
/// requires line, a case's assumption, or a fact the membership rule took.
fn read_from_a_fact(read: &ReadWithout) -> bool {
    matches!(
        read.read,
        DroppedIn::Cited { .. }
            | DroppedIn::Requires { .. }
            | DroppedIn::Case { .. }
            | DroppedIn::Fact
    )
}

/// A line a reason cites, as the reason reads it with its identity elements
/// dropped (`Elaborator::know_read_without`).
pub(super) struct CitedRead {
    /// The reference that names the line.
    pub reference: String,
    /// What the line says as read, with its proof.
    pub line: Line,
}

/// A membership in hand as the reason being built reads it, with the
/// identity elements the record says it drops dropped
/// (`Elaborator::member_as_read`).
pub(in crate::metamath) struct MemberRead {
    /// The set the member is in as read.
    pub set: Rpn,
    /// ( scope -> member e. set ).
    pub proof: Proof,
}

/// A case's assumption of one line and the side of that line it meets
/// spelt otherwise (`Elaborator::case_from_side`).
struct CaseSide<'a> {
    assumed: &'a Assumed,
    /// The assumption as the page writes it.
    written: &'a Rpn,
    /// The record's reading of it with an identity element dropped, where
    /// it has one.
    read: Option<&'a ReadWithout>,
    /// The side the line's "or" takes.
    side: &'a Rpn,
    /// How the assumption as read meets the side (`CasesSplit::met`).
    met: &'a Meeting,
}

/// A letter bound in a drop's formula, named while what the drop leaves is
/// spelt (`Elaborator::with_bound`).
pub(in crate::metamath) struct BoundLetter {
    /// The letter as the page writes it.
    name: String,
    /// The setvar its binder stands for, as a class.
    spelt: Rpn,
}

/// One drop the record places, with the step whose reason reads it
/// (`Elaborator::recorded_drop`).
pub(in crate::metamath) struct PlacedDrop {
    pub step: Step,
    pub drop: IdentityDropped,
    /// The letters of what it leaves that are bound where the build meets
    /// it, as spelt there.
    pub bound: Vec<BoundLetter>,
}

/// That what an identity element's drop leaves is a number, as the record
/// shows it (`Elaborator::drop_shown`).
pub(in crate::metamath) struct DropShown {
    /// left e. CC.
    pub claim: Rpn,
    /// ( scope -> left e. CC ).
    pub proof: Proof,
}

/// A step's claim as its reason reads it, with the identity elements the
/// record says it drops dropped (`DroppedIn::Claim`).
pub(super) struct ClaimRead {
    /// The claim as read.
    pub node: Node,
    /// The same, as set.mm spells it.
    pub term: Rpn,
    /// Each element dropped from the claim as written.
    drops: Vec<IdentityDropped>,
}

impl<'a> Elaborator<'a> {
    /// `read`'s formula with each element the record says it drops dropped
    /// (`ReadWithout::without`), read by the reason on page line `line`. A
    /// drop the record places at no part of its formula is the checker's
    /// defect.
    fn read_bare(&self, read: &ReadWithout, line: usize) -> Checked<Node> {
        read.without().ok_or_else(|| {
            self.unreached(
                line,
                "the record drops an element at no part of its formula",
            )
        })
    }

    /// The claim `term` of the reason on page line `line` as the record
    /// says the reason reads it, where it drops an element of it. None where
    /// the record drops none from the claim, or reads a claim other than
    /// `term`.
    pub(super) fn claim_read_without(
        &mut self,
        line: usize,
        term: &Rpn,
    ) -> Checked<Option<ClaimRead>> {
        let read = self
            .checked
            .identities_dropped
            .get(&line)
            .into_iter()
            .flatten()
            .find(|r| r.read == DroppedIn::Claim)
            .cloned();
        let Some(read) = read else {
            return Ok(None);
        };
        if self.term(&read.formula)? != *term {
            return Ok(None);
        }
        let node = self.read_bare(&read, line)?;
        let bare = self.term(&node)?;
        Ok(Some(ClaimRead {
            node,
            term: bare,
            drops: read.drops,
        }))
    }

    /// A term of the calculation link on page line `line`, the one it
    /// starts from where `from` and otherwise the one it reaches, as the
    /// record says the link reads it (`DroppedIn::Link`): that term read
    /// and ( scope -> term = read ). None where the record drops nothing
    /// from it, or reads a term other than `term`.
    pub(super) fn link_term_read(
        &mut self,
        step: &Step,
        line: usize,
        from: bool,
        term: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<ChainLink>> {
        let read = [line, step.just.line]
            .iter()
            .filter_map(|l| self.checked.identities_dropped.get(l))
            .flatten()
            .find(|r| r.read == DroppedIn::Link { line, from })
            .cloned();
        let Some(read) = read else {
            return Ok(None);
        };
        let written = self.rpn(term);
        if self.term(&read.formula)? != written {
            return Ok(None);
        }
        let bare = self.term(&self.read_bare(&read, line)?)?;
        let proof =
            self.read_across(step, &written, &bare, &read.drops, scope, facts)?;
        Ok(Some(ChainLink {
            from: term.clone(),
            to: self.to_term(&bare),
            proof,
        }))
    }

    /// A side of the equation a calculation link, a chain's link or a step
    /// citing a define claims, `side`, in the tree `tree` of the meeting
    /// `met` of its sides, the equation the record keeps as `equation`,
    /// carried to what the record
    /// says the meeting read it as with its identity elements dropped
    /// (`DroppedIn::DefineEquation`): for each such reading in turn, the
    /// side carried to the reading's formula with the defines read out
    /// where `met` reads them, and the formula to itself with the elements
    /// dropped by their identity laws. `h(x)` of `h(x) = 2·x`, h the map
    /// sending y to 2·y + 0, read out as `2·x + 0` and that as `2·x`. Empty
    /// where the record drops nothing from the side.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn define_side_read(
        &mut self,
        step: &Step,
        equation: DefineAt,
        tree: Tree,
        side: &Term,
        met: &Meeting,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Vec<ChainLink>>> {
        let read = DroppedIn::DefineEquation {
            at: equation,
            right: tree == Tree::Second,
        };
        // A link's drops are kept under its step's reason line, and a
        // step's under its own.
        let reads: Vec<ReadWithout> = self
            .checked
            .identities_dropped
            .get(&step.just.line)
            .into_iter()
            .flatten()
            .filter(|r| r.read == read)
            .cloned()
            .collect();
        let mut links = Vec::new();
        let mut at = side.clone();
        for reading in reads {
            let spelt = self.term(&reading.formula)?;
            let formula = self.to_term(&spelt);
            if self.rpn(&at) != self.rpn(&formula) {
                let reads = Reads::Met { met, said_in: tree };
                let proof =
                    take!(self.written_out_read(&at, &formula, reads, scope, facts)?);
                links.push(ChainLink {
                    from: at,
                    to: formula.clone(),
                    proof,
                });
            }
            let (written, bare) = (
                self.rpn(&formula),
                self.term(&self.read_bare(&reading, step.line)?)?,
            );
            let proof =
                self.read_across(step, &written, &bare, &reading.drops, scope, facts)?;
            at = self.to_term(&bare);
            links.push(ChainLink {
                from: formula,
                to: at.clone(),
                proof,
            });
        }
        Ok(Built(links))
    }

    /// What the line `reference` that `step` cites says, `written` as the
    /// page writes it, as the step's reason reads it: with the identity
    /// elements the record says it drops dropped (`DroppedIn::Cited`), and
    /// as written where it drops none.
    pub(in crate::metamath) fn cited_as_read(
        &mut self,
        step: &Step,
        reference: &str,
        written: &Node,
    ) -> Checked<Rpn> {
        let at = step.just.line;
        let read = self.recorded_reading(
            at,
            |r| matches!(&r.read, DroppedIn::Cited { line } if line == reference),
            written,
        )?;
        match read {
            Some(read) => self.term(&self.read_bare(&read, at)?),
            None => self.term(written),
        }
    }

    /// What the line `reference` says, `written` as the page writes it, as
    /// the reason being built (`reason_line`) reads it where it cites the
    /// line with identity elements dropped (`DroppedIn::Cited`), and as
    /// written where it drops none.
    pub(in crate::metamath) fn cited_read_here(
        &mut self,
        reference: &str,
        written: &Node,
    ) -> Checked<Rpn> {
        let Some(at) = self.reason_line else {
            return self.term(written);
        };
        let read = self.recorded_reading(
            at,
            |r| matches!(&r.read, DroppedIn::Cited { line } if line == reference),
            written,
        )?;
        match read {
            Some(read) => self.term(&self.read_bare(&read, at)?),
            None => self.term(written),
        }
    }

    /// A line a membership's derivation states (`Shown::Stated`), as the
    /// reason being built reads it (`reason_line`): with the identity
    /// elements the record says it drops dropped, x ∈ {1, …, n} of the
    /// cited x ∈ {0 + 1, …, n}, and as written where it drops none.
    pub(in crate::metamath) fn stated_as_read(&mut self, line: &Node) -> Checked<Rpn> {
        let Some(at) = self.reason_line else {
            return self.term(line);
        };
        let read = self.recorded_reading(at, read_from_a_fact, line)?;
        match read {
            Some(read) => self.term(&self.read_bare(&read, at)?),
            None => self.term(line),
        }
    }

    /// The record's reading on page line `line` that `which` picks and
    /// whose formula is `written`, the two compared as set.mm spells them:
    /// the record holds a formula in its standard form, 0^2 for the page's
    /// 0², and the page's own form is what a caller has. None where the
    /// record drops nothing from it there.
    fn recorded_reading(
        &mut self,
        line: usize,
        which: impl Fn(&ReadWithout) -> bool,
        written: &Node,
    ) -> Checked<Option<ReadWithout>> {
        let reads: Vec<ReadWithout> = self
            .checked
            .identities_dropped
            .get(&line)
            .into_iter()
            .flatten()
            .filter(|r| which(r))
            .cloned()
            .collect();
        if reads.is_empty() {
            return Ok(None);
        }
        let spelt = self.term(written)?;
        for read in reads {
            if self.term(&read.formula)? == spelt {
                return Ok(Some(read));
            }
        }
        Ok(None)
    }

    /// A row of a step, `row` as set.mm spells it, as the record says the
    /// rows on page lines `lines` read it, with its identity elements
    /// dropped (`DroppedIn::Row`): the row read and ( scope -> ( row <->
    /// read ) ). None where the record drops nothing from that row.
    pub(in crate::metamath) fn row_read(
        &mut self,
        step: &Step,
        lines: &[usize],
        row: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<ChainLink>> {
        let reads: Vec<ReadWithout> = lines
            .iter()
            .chain([&step.just.line])
            .filter_map(|l| self.checked.identities_dropped.get(l))
            .flatten()
            .filter(|r| matches!(r.read, DroppedIn::Row { .. }))
            .cloned()
            .collect();
        for read in reads {
            if self.term(&read.formula)? != *row {
                continue;
            }
            let bare = self.term(&self.read_bare(&read, step.line)?)?;
            let proof =
                self.read_across(step, row, &bare, &read.drops, scope, facts)?;
            return Ok(Some(ChainLink {
                from: self.to_term(row),
                to: self.to_term(&bare),
                proof,
            }));
        }
        Ok(None)
    }

    /// ( scope -> term ), the claim as written, from `proof` of it as its
    /// reason reads it (`claim_read_without`), by the identity laws at the
    /// places the record gives.
    pub(super) fn claim_carried(
        &mut self,
        step: &Step,
        read: &ClaimRead,
        term: &Rpn,
        proof: Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let across =
            self.read_across(step, term, &read.term, &read.drops, scope, facts)?;
        Ok(pf!(self.b; scope, term, read.term, proof, across, "mpbird"))
    }

    /// ( scope -> ( written <-> bare ) ), `bare` being `written` with
    /// `drops` dropped, each by its identity law, its operand a number as
    /// the record shows it (`drops_shown`). A defect where the laws do not
    /// carry the one to the other.
    fn read_across(
        &mut self,
        step: &Step,
        written: &Rpn,
        bare: &Rpn,
        drops: &[IdentityDropped],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let known = self.drops_shown(step, drops, scope, facts)?;
        let placed = PlacedDrops {
            step: step.clone(),
            drops: drops.to_vec(),
        };
        let kept = self.drops_placed.replace(placed);
        let across = self.congruence(
            &self.to_term(written),
            &self.to_term(bare),
            scope,
            &known,
            Some(step),
            &Leaf::Rows(vec![Row::Identity]),
        );
        self.drops_placed = kept;
        let across = across?;
        match across {
            Built(p) => Ok(p),
            Declined(_) => Err(self.defect(
                step.line,
                format!(
                    "{} is not carried to {} by the identity laws at the places the record gives",
                    self.render(written),
                    self.render(bare)
                ),
            )),
        }
    }

    /// What the record drops where the step whose reason is on `line` ends
    /// a block, a part of one or the proof (`DroppedIn::Ended`), placed for
    /// the identity laws carrying its end to what it owes. None where it
    /// drops nothing there.
    pub(in crate::metamath) fn ended_drops(&self, line: usize) -> Option<PlacedDrops> {
        let step = self.thm.steps.iter().find(|s| s.just.line == line)?;
        let drops: Vec<IdentityDropped> = self
            .checked
            .identities_dropped
            .get(&line)?
            .iter()
            .filter(|r| matches!(r.read, DroppedIn::Ended { .. }))
            .flat_map(|r| r.drops.iter().cloned())
            .collect();
        (!drops.is_empty()).then(|| PlacedDrops {
            step: step.clone(),
            drops,
        })
    }

    /// The drop the record places that leaves `kept`, with the step whose
    /// reason reads it: among the drops of a formula being carried to its
    /// reading (`drops_placed`), and otherwise among what the reason being
    /// built reads (`reason_line`). None where the record places none
    /// there. What a drop leaves is compared as the build spells it here, a
    /// letter bound in the drop's formula, n of |a(n)| under "for all n", by
    /// the setvar its binder stands for (`letters_bound_in`).
    pub(in crate::metamath) fn recorded_drop(
        &mut self,
        kept: &Term,
    ) -> Checked<Option<PlacedDrop>> {
        let thm = self.thm;
        let (step, drops) = match &self.drops_placed {
            Some(placed) => (placed.step.clone(), placed.drops.clone()),
            None => {
                let (Some(line), Some(step)) = (
                    self.reason_line,
                    self.step_now.and_then(|i| thm.steps.get(i)),
                ) else {
                    return Ok(None);
                };
                // Rows, links and cases are keyed by the step's reason
                // line, and read while their own line is the reason's.
                let mut keys = vec![line];
                if step.just.line != line {
                    keys.push(step.just.line);
                }
                let drops = keys
                    .iter()
                    .filter_map(|l| self.checked.identities_dropped.get(l))
                    .flatten()
                    .flat_map(|read| read.drops.iter().cloned())
                    .collect();
                (step.clone(), drops)
            }
        };
        let kept = self.rpn(kept);
        for d in drops {
            // The formula stands under its binder, or is read at the letter
            // a block let for it, which then is the proof's.
            for under in [&d.bound, &BTreeSet::new()] {
                let Some(bound) = self.letters_bound_in(&d.left, under) else {
                    continue;
                };
                if self.with_bound(&bound, |me| me.term(&d.left))? == kept {
                    let drop = d.clone();
                    return Ok(Some(PlacedDrop { step, drop, bound }));
                }
            }
        }
        Ok(None)
    }

    /// Whether what `drop` leaves names a letter bound in its formula, or one
    /// the proof does not name.
    fn names_bound(&self, drop: &IdentityDropped) -> bool {
        let mut letters = Vec::new();
        self.letters_of(&drop.left, &mut letters);
        letters.iter().any(|n| {
            drop.bound.contains(n.as_str())
                || !self.names.contains_key(n.as_str())
                    && !self.from_outside.contains_key(n.as_str())
        })
    }

    /// The letters of `left` bound in its drop's formula, each with the
    /// setvar its binder stands for (`bound_as`): one of `under`, though the
    /// proof names its own letter alike, or one the proof does not name.
    /// None where a letter is neither named by the proof nor bound so.
    fn letters_bound_in(
        &self,
        left: &Node,
        under: &BTreeSet<String>,
    ) -> Option<Vec<BoundLetter>> {
        let mut bound = Vec::new();
        let mut letters = Vec::new();
        self.letters_of(left, &mut letters);
        for n in &letters {
            let n = n.as_str();
            let named = self.names.contains_key(n) || self.from_outside.contains_key(n);
            if named && !under.contains(n) {
                continue;
            }
            let var = Rpn::read(self.bound_as.get(n)?);
            // A walk under the binder may have moved its letter to one
            // nothing holds (`letters_moved`), and the leftover is spelt
            // over the letter the walk has it at.
            let var = self.letters_moved.iter().fold(var, |v, m| {
                if v == m.from {
                    m.to.clone()
                } else {
                    v
                }
            });
            bound.push(BoundLetter {
                name: n.to_string(),
                spelt: t!(var, "cv"),
            });
        }
        Some(bound)
    }

    /// The letters `node` writes, each once: a library function applied, C
    /// of C(N, k), is its arguments' letters and not a letter of its own
    /// (`library_application`).
    fn letters_of(&self, node: &Node, out: &mut Vec<String>) {
        if node.is_name() {
            let name = node.text().to_string();
            if !out.contains(&name) {
                out.push(name);
            }
            return;
        }
        if let Some((_, arguments)) = self.library_application(node) {
            for a in arguments {
                self.letters_of(a, out);
            }
            return;
        }
        for child in node.children() {
            self.letters_of(child, out);
        }
    }

    /// `f` run with each of `bound` named as its setvar.
    fn with_bound<T>(
        &mut self,
        bound: &[BoundLetter],
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let mut kept = Vec::new();
        for b in bound {
            kept.push(self.names.insert(b.name.clone(), b.spelt.clone()));
        }
        let made = f(self);
        for (b, was) in bound.iter().zip(kept) {
            match was {
                Some(was) => self.names.insert(b.name.clone(), was),
                None => self.names.shift_remove(&b.name),
            };
        }
        made
    }

    /// Where the record reads a cited item's hypothesis, a function's type
    /// over `domain`, with identity elements of the domain dropped
    /// (`DroppedIn::Hypothesis`): the rule's letter `x`, held in `domain`
    /// in `scope`, held too in the domain as read, x ∈ {0, …, 1} beside
    /// x ∈ {0, …, 0 + 1}.
    pub(in crate::metamath) fn know_domain_read(
        &mut self,
        step: &Step,
        x: &Term,
        domain: &Node,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<()> {
        // The function types the record reads so, their domains compared
        // with `domain` as set.mm spells them.
        let typed: Vec<ReadWithout> = self
            .checked
            .identities_dropped
            .get(&step.just.line)
            .into_iter()
            .flatten()
            .filter(|r| {
                matches!(r.read, DroppedIn::Hypothesis { .. })
                    && r.formula.notation() == FUNCTION_TYPE
            })
            .cloned()
            .collect();
        let spelt = self.term(domain)?;
        let mut found = None;
        for r in typed {
            let Some(d) = r.formula.children().get(FUNCTION_DOMAIN) else {
                continue;
            };
            if self.term(d)? == spelt {
                found = Some(r);
                break;
            }
        }
        let Some(read) = found else {
            return Ok(());
        };
        let drops: Vec<IdentityDropped> = read
            .drops
            .iter()
            .filter(|d| d.at.first() == Some(&FUNCTION_DOMAIN))
            .cloned()
            .collect();
        let read_as = self.read_bare(&read, step.just.line)?;
        let x = self.rpn(x);
        let written = t!(&x, "cv", self.term(domain)?, "wcel");
        let bare = t!(
            &x,
            "cv",
            self.term(&read_as.children()[FUNCTION_DOMAIN])?,
            "wcel"
        );
        if drops.is_empty() || written == bare {
            return Ok(());
        }
        let Some(held) = self.held(facts, &written, scope)? else {
            return Err(self.defect(
                step.line,
                format!(
                    "{} is not held where the rule is read",
                    self.render(&written)
                ),
            ));
        };
        let across = self.read_across(step, &written, &bare, &drops, scope, facts)?;
        let made = pf!(self.b; scope, written, bare, held, across, "mpbid");
        self.know(facts, bare, made);
        Ok(())
    }

    /// `facts` with what each of `drops` leaves held in ℂ, each by the
    /// derivation the record gives (`IdentityDropped::shown`), as an
    /// identity law asks of its operand. A leftover naming a letter its
    /// formula binds, |a(n)| under "for all n ∈ ℕ", is a number only under
    /// that binder, where the law proves it (`identity_law`), and is not
    /// held here. A defect where the derivation does not give it.
    pub(in crate::metamath) fn drops_shown(
        &mut self,
        step: &Step,
        drops: &[IdentityDropped],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Facts> {
        let known = facts.copy();
        for d in drops {
            if self.names_bound(d) {
                continue;
            }
            let bound = self.letters_bound_in(&d.left, &d.bound).unwrap_or_default();
            let shown = self.drop_shown(step, d, &bound, scope, facts)?;
            self.know(&known, shown.claim, shown.proof);
        }
        Ok(known)
    }

    /// ( scope -> left e. CC ) for what `drop` leaves, derived as the
    /// record shows it a number (`IdentityDropped::shown`). That it does
    /// not give it is a defect.
    pub(in crate::metamath) fn drop_shown(
        &mut self,
        step: &Step,
        drop: &IdentityDropped,
        bound: &[BoundLetter],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<DropShown> {
        // A leftover naming a letter bound in its formula is spelt and
        // shown with that letter named as its setvar, a member of the set
        // the scope under its binder puts it in, as a `let` letter is of
        // its line's set: the checker reads a bound letter so
        // (`membership::bound_systems`).
        let (left, shown) = self.with_bound(bound, |me| -> Checked<_> {
            let conjuncts = conjuncts_of(&me.to_term(scope));
            let mut kept = Vec::new();
            for b in bound {
                let member = conjuncts.iter().find_map(|c| match c.children() {
                    [said, set]
                        if c.label() == Some("wcel") && me.rpn(said) == b.spelt =>
                    {
                        Some(me.rpn(set))
                    }
                    _ => None,
                });
                let Some(set) = member else {
                    continue;
                };
                // A set no number system holds, D of x ∈ D, is put inside one
                // by the fact the record names, D ⊆ ℝ, and the letter is a
                // member of that system by it; a named fact that does not
                // put it there is a defect.
                let inside = drop.bound_inside.iter().find(|i| i.letter == b.name);
                let set = match (me.set_system(&set)?, inside) {
                    (None, Some(inside)) => {
                        match me.member_inside(
                            &b.spelt,
                            &set,
                            &inside.fact,
                            scope,
                            facts,
                        )? {
                            Built(system) => system,
                            Declined(why) => {
                                return Err(why.into_problem(&me.thm.path, step.line))
                            }
                        }
                    }
                    _ => set,
                };
                kept.push((b.name.clone(), me.sets.get(&b.name).cloned()));
                me.let_into(b.name.clone(), set)?;
            }
            let made = me.term(&drop.left).and_then(|left| {
                let shown = me.derived_membership(
                    Some(step),
                    &drop.left,
                    System::C,
                    &drop.shown,
                    scope,
                    facts,
                )?;
                Ok((left, shown))
            });
            for (name, was) in kept {
                match was {
                    Some(was) => me.sets.insert(name, was),
                    None => me.sets.shift_remove(&name),
                };
            }
            made
        })?;
        let Some(proof) = shown else {
            return Err(self.defect(
                step.line,
                format!(
                    "what the checker recorded as showing {} is a number does not give it",
                    self.render(&left)
                ),
            ));
        };
        Ok(DropShown {
            claim: t!(left, "cc", "wcel"),
            proof,
        })
    }

    /// `member` ∈ S known in `facts`, from `member` ∈ `set` and `fact`,
    /// `set` ⊆ S, both held under `scope` (`sseldd`): x ∈ ℝ under the
    /// binder of "for all x ∈ D" from `D ⊆ ℝ`. S, or None where either is
    /// not held or `fact` is no `⊆` of `set`.
    fn member_inside(
        &mut self,
        member: &Rpn,
        set: &Rpn,
        fact: &Node,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Rpn>> {
        let said = self.term(fact)?;
        let Some(proof) = self.held(facts, &said, scope)? else {
            return Ok(Route::no("the fact the record names is not in hand"));
        };
        let Some(inside) = self.subset_said(&said, &proof, scope) else {
            return Ok(Route::no("the fact the record names is no subset"));
        };
        if inside.part != *set {
            return Ok(Route::no(
                "the fact the record names is of another set than the letter's",
            ));
        }
        let Some(held) = self.held(facts, &t!(member, set, "wcel"), scope)? else {
            return Ok(Route::no(
                "the letter is not in hand as a member of its set",
            ));
        };
        let big = inside.whole;
        let made = pf!(self.b; scope, set, big, member, inside.inside, held, "sseldd");
        self.know(facts, t!(member, big, "wcel"), made);
        Ok(Built(big))
    }

    /// Each fact in hand that the reason on page line `line` reads with
    /// identity elements dropped, held as it reads it too: f(j) ≤ c beside
    /// the cited f(j + 0) ≤ c, carried by the identity law at each place
    /// the record gives, its operand a number as the record shows it. Each
    /// cited line so read is handed back as the reason reads it, under the
    /// reference that names it, for a method that reads its cited lines by
    /// reference.
    pub(super) fn know_read_without(
        &mut self,
        step: &Step,
        line: usize,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Vec<CitedRead>> {
        let reads = self
            .checked
            .identities_dropped
            .get(&line)
            .cloned()
            .unwrap_or_default();
        let mut cited = Vec::new();
        for read in reads.iter().filter(|r| read_from_a_fact(r)) {
            // A fact of a letter the claim binds, k ∈ {0 + 1, …, n} under
            // "for all k ∈ {0 + 1, …, n}", holds only under that binder,
            // and is read there (`member_as_read`).
            if !self.in_scope_here(&read.formula, &mut Vec::new()) {
                continue;
            }
            let written = self.term(&read.formula)?;
            let node = self.read_bare(read, line)?;
            let bare = self.term(&node)?;
            if bare == written {
                continue;
            }
            let Some(proof) = self.line_in_hand(&written, scope, facts)? else {
                continue;
            };
            let across =
                self.read_across(step, &written, &bare, &read.drops, scope, facts)?;
            let made = pf!(self.b; scope, written, bare, proof, across, "mpbid");
            self.know(facts, bare.clone(), made.clone());
            if let DroppedIn::Cited { line: reference } = &read.read {
                cited.push(CitedRead {
                    reference: reference.clone(),
                    line: Line::new(bare, made, vec![node]),
                });
            }
        }
        Ok(cited)
    }

    /// `member` e. `set`, a fact the reason being built (`reason_line`)
    /// reads with identity elements dropped, as it reads it: A in the n × n
    /// matrices of `let A be an (n + 0) × n matrix`, carried from `proof`,
    /// ( scope -> member e. set ), by the identity law at each place the
    /// record gives. None where the record drops nothing from that
    /// membership.
    pub(in crate::metamath) fn member_as_read(
        &mut self,
        member: &Rpn,
        set: &Rpn,
        proof: &Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<MemberRead>> {
        let thm = self.thm;
        let (Some(line), Some(step)) = (
            self.reason_line,
            self.step_now.and_then(|i| thm.steps.get(i)),
        ) else {
            return Ok(None);
        };
        let written = t!(member, set, "wcel");
        let reads: Vec<ReadWithout> = self
            .checked
            .identities_dropped
            .get(&line)
            .into_iter()
            .flatten()
            .filter(|r| read_from_a_fact(r))
            .cloned()
            .collect();
        for read in reads {
            if self.term(&read.formula)? != written {
                continue;
            }
            let bare = self.term(&self.read_bare(&read, line)?)?;
            let across =
                self.read_across(step, &written, &bare, &read.drops, scope, facts)?;
            let proof = pf!(self.b; scope, written, bare, proof, across, "mpbid");
            let as_read = self.to_term(&bare);
            let [_, set] = as_read.children() else {
                return Ok(None);
            };
            let set = self.rpn(set);
            return Ok(Some(MemberRead { set, proof }));
        }
        Ok(None)
    }

    /// The record's reading of `assumed`, an assumption of a case of the
    /// `cases` step `step`, where the step reads it with an identity
    /// element dropped (`DroppedIn::Case`): the reading of its `assume`
    /// line, compared as set.mm spells them.
    fn case_read(
        &mut self,
        step: &Step,
        assumed: &Assumed,
    ) -> Checked<Option<ReadWithout>> {
        let at = assumed.line;
        self.recorded_reading(
            step.just.line,
            |r| r.read == DroppedIn::Case { line: at },
            &assumed.node,
        )
    }

    /// `assumed`, an assumption of a case of the `cases` step `step`, as
    /// the step reads it: x = 1 of `assume x = 0 + 1`, and as written where
    /// the record drops nothing from it.
    pub(in crate::metamath) fn case_as_read(
        &mut self,
        step: &Step,
        assumed: &Assumed,
    ) -> Checked<Node> {
        match self.case_read(step, assumed)? {
            Some(read) => self.read_bare(&read, assumed.line),
            None => Ok(assumed.node.clone()),
        }
    }

    /// ( read -> claim ) from `proof`, ( written -> claim ), where
    /// `written` is `scope` with the assumptions of one case of the `cases`
    /// step `step` conjoined from the left as the page writes them, and
    /// `read` the same with each as the side its line's "or" takes, so that
    /// the case joins the others over it. Each assumption the record drops
    /// an element from is carried by its identity laws (`biimpar`); one the
    /// record meets with its side spelt otherwise, `1 = x` with `x = 1`
    /// (`CasesSplit::met`, given in `met` beside `sides`), is carried from
    /// the side as they met; the rest are taken as they stand.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn case_carried(
        &mut self,
        step: &Step,
        scope: &Rpn,
        facts: &Facts,
        assumed: &[Assumed],
        sides: &[Rpn],
        met: &[Option<Meeting>],
        proof: Proof,
        claim: &Rpn,
    ) -> Checked<Proof> {
        let mut reads: Vec<Option<ReadWithout>> = Vec::new();
        for a in assumed {
            reads.push(self.case_read(step, a)?);
        }
        if reads.iter().all(Option::is_none) && met.iter().all(Option::is_none) {
            return Ok(proof);
        }
        let mut written_under = scope.clone();
        let mut read_under = scope.clone();
        // ( read_under -> written_under ) and ( read_under -> scope ).
        let mut onto = pf!(self.b; scope, "id");
        let mut to_scope = onto.clone();
        for (j, (a, read)) in assumed.iter().zip(&reads).enumerate() {
            let written = self.term(&a.node)?;
            let (bare, this) = match (read, met.get(j).and_then(Option::as_ref)) {
                (_, Some(how)) => {
                    let side = sides[j].clone();
                    let this = self.case_from_side(
                        step,
                        CaseSide {
                            assumed: a,
                            written: &written,
                            read: read.as_ref(),
                            side: &side,
                            met: how,
                        },
                        &read_under,
                        &to_scope,
                        scope,
                        facts,
                    )?;
                    (side, this)
                }
                (None, None) => {
                    let this = self.b.ap(
                        "simpr",
                        &binds! {"ph" => &read_under, "ps" => &written},
                        &[],
                    );
                    (written.clone(), this)
                }
                (Some(read), None) => {
                    let bare = self.term(&self.read_bare(read, a.line)?)?;
                    let across = self.read_across(
                        step,
                        &written,
                        &bare,
                        &read.drops,
                        scope,
                        facts,
                    )?;
                    let here = self.b.ap(
                        "syl",
                        &binds! {"ph" => &read_under, "ps" => scope, "ch" => t!(&written, &bare, "wb")},
                        &[&to_scope, &across],
                    );
                    let this = self.b.ap(
                        "biimpar",
                        &binds! {"ph" => &read_under, "ps" => &written, "ch" => &bare},
                        &[&here],
                    );
                    (bare, this)
                }
            };
            let next_read = t!(&read_under, &bare, "wa");
            let kept = self.b.ap(
                "adantr",
                &binds! {"ph" => &read_under, "ps" => &written_under, "ch" => &bare},
                &[&onto],
            );
            onto = self.b.ap(
                "jca",
                &binds! {"ph" => &next_read, "ps" => &written_under, "ch" => &written},
                &[&kept, &this],
            );
            to_scope = self.b.ap(
                "adantr",
                &binds! {"ph" => &read_under, "ps" => scope, "ch" => &bare},
                &[&to_scope],
            );
            written_under = t!(&written_under, &written, "wa");
            read_under = next_read;
        }
        Ok(self.b.ap(
            "syl",
            &binds! {"ph" => &read_under, "ps" => &written_under, "ch" => claim},
            &[&onto, &proof],
        ))
    }

    /// ( ( under /\ side ) -> written ): a case's assumption as the page
    /// writes it, from the side its line's "or" takes, carried as the record
    /// met the two (`CasesSplit::met`, the assumption as read the first
    /// tree) and then, where the record drops an element from it, across
    /// its identity laws. `to_scope` is ( under -> scope ).
    fn case_from_side(
        &mut self,
        step: &Step,
        at: CaseSide<'_>,
        under: &Rpn,
        to_scope: &Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let CaseSide {
            assumed,
            written,
            read,
            side,
            met,
        } = at;
        let bare = match read {
            Some(read) => self.term(&self.read_bare(read, assumed.line)?)?,
            None => written.clone(),
        };
        let with_side = t!(under, side, "wa");
        let held = self
            .b
            .ap("simpr", &binds! {"ph" => under, "ps" => side}, &[]);
        let Some(to_bare) =
            self.met_carried(side, held, &bare, met, Tree::Second, &with_side, facts)?
        else {
            return Err(self.unreached(
                assumed.line,
                "a case's assumption does not reach the side its line's \"or\" takes as the record met them",
            ));
        };
        let Some(read) = read else {
            return Ok(to_bare);
        };
        let across =
            self.read_across(step, written, &bare, &read.drops, scope, facts)?;
        let iff = t!(written, &bare, "wb");
        let here = self.b.ap(
            "syl",
            &binds! {"ph" => under, "ps" => scope, "ch" => &iff},
            &[to_scope, &across],
        );
        let here = self.b.ap(
            "adantr",
            &binds! {"ph" => under, "ps" => &iff, "ch" => side},
            &[&here],
        );
        Ok(self.b.ap(
            "mpbird",
            &binds! {"ph" => &with_side, "ps" => written, "ch" => &bare},
            &[&to_bare, &here],
        ))
    }

    /// `lines` with each line of `cited` put under its reference: a copy
    /// where there are any, and `lines` itself where there are none.
    pub(super) fn lines_read(&self, lines: Lines, cited: Vec<CitedRead>) -> Lines {
        if cited.is_empty() {
            return lines;
        }
        let read = lines.copy();
        for c in cited {
            read.set(c.reference, c.line);
        }
        read
    }
}
