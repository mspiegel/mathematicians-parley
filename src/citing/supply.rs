//! Whether a citation's facts supply the patterns an item asks for.

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::iter;
use std::sync::atomic::{AtomicUsize, Ordering};

use indexmap::{IndexMap, IndexSet};

use crate::formula::symbol::Symbol;
use crate::formula::{ByShape, Node, NodeId};
use crate::matching::{
    alike, match_every_way, match_tree, spelt_standardized, standard, substitute_apart,
    Binding, Context, Rewrite,
};
use crate::methods::pairs::{self, Coordinate};
use crate::methods::reals;
use crate::methods::surds::Verdict;
use crate::methods::terms::{term_of_node, Targets};
use crate::notations::{
    DEGREES, DISJUNCTION, EULER, FOR_ALL, FUNCTIONS_FROM, FUNCTION_TYPE,
    IMAGINARY_UNIT, INTEGER_RANGE, LOGICAL_NOT, NAME, NUMBER_SYSTEMS, NUMERAL, PI,
    PROPERTY_OF, REAL_POWER, ROOT, SQUARE_ROOT, THERE_IS_GROUP,
};
use crate::outcome::Built;
use crate::rules;

use super::library::{either_way, Cite, Library};

/// The places in a pattern where a binder applies a property or a function to
/// what it binds, which decide what the property or function stands for
/// (`matching::binding_sites`).
pub type Sites = IndexSet<NodeId>;

/// Every name the trees use.
pub fn names_of(trees: &[Node]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for t in trees {
        out.extend(t.names());
    }
    out
}

/// Every hypothesis is stated by one of the facts.
///
/// A hypothesis that is a "there is" may instead be stated by a fact giving
/// its body with some value in place of the bound variable, which is the
/// move `SYNTAX.md` describes for exhibit: the cited line determines the
/// value and the text never writes it. `there is s ∈ S`, which says only
/// that S has a member, is stated by any fact putting something in S.
pub fn supply(
    patterns: &[Node],
    facts: &[Node],
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
    reuse: bool,
) -> Option<Binding> {
    let mut used = vec![false; facts.len()];
    search(
        patterns, facts, &mut used, binding, variables, library, sites, reuse, false,
        None,
    )
}

/// The fact that states `pattern` under `binding`, the first one that does
/// in the facts' order, as the search takes it; None where none does, or
/// where the pattern needs no line.
pub fn supplier<'f>(
    pattern: &Node,
    facts: &'f [Node],
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
) -> Option<&'f Node> {
    let used = vec![false; facts.len()];
    fits(
        pattern, facts, &used, binding, variables, library, sites, true, false,
    )
    .into_iter()
    .find_map(|fit| fit.fact)
    .map(|i| &facts[i])
}

/// A search asked for every way the facts supply the hypotheses, rather
/// than the first: the facts the attempt in hand has taken, by index, and
/// what to do with each way once it is complete, given the facts it took
/// and the binding it supplied them under.
pub struct Ways<'v> {
    pub path: Vec<usize>,
    pub found: &'v mut dyn FnMut(&[usize], &Binding),
}

/// `supply` over one list of facts, leaving out those `used` marks.
///
/// A fact taken by one hypothesis is marked for the hypotheses after it and
/// unmarked when the search backs out, so the facts are never copied: the
/// search is most of what a check costs, and copying the list at every step
/// of it was a large part of the search.
///
/// Given `ways`, it does not stop at the first way that works: each is
/// handed to `ways.found` with the facts it took, and the search goes on, so
/// it gives back None having tried everything.
///
/// `as_written` takes only a fact that states its hypothesis as the
/// hypothesis reads at the binding, spelt alike: no equation turned, no
/// notation's places swapped (`fits`).
#[allow(clippy::too_many_arguments)]
pub fn search(
    patterns: &[Node],
    facts: &[Node],
    used: &mut Vec<bool>,
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
    reuse: bool,
    as_written: bool,
    ways: Option<&mut Ways>,
) -> Option<Binding> {
    let patterns: Vec<&Node> = patterns.iter().collect();
    let mut asked = 0;
    let out = searched(
        &patterns, facts, used, binding, variables, library, sites, reuse, as_written,
        ways, &mut asked,
    );
    LARGEST.fetch_max(asked, Ordering::Relaxed);
    out
}

/// The most hypotheses one search has tried to supply, counting each time
/// one is asked again under another binding, over every search this process
/// has made.
static LARGEST: AtomicUsize = AtomicUsize::new(0);

/// The size of the largest search this process has made: how many times it
/// asked a hypothesis of the facts.
pub fn largest_search() -> usize {
    LARGEST.load(Ordering::Relaxed)
}

/// A candidate the search has tried for one hypothesis: the fact it takes,
/// by its shape, and the binding it leaves, each value by its shape.
#[derive(PartialEq)]
struct Tried {
    fact: Option<ByShape>,
    binding: Vec<(Symbol, ByShape)>,
}

/// `search` over the hypotheses still to supply, counting in `asked` each
/// one it takes up.
///
/// It takes up the hypothesis the fewest facts fit, as the binding stands.
/// A hypothesis asked while its letters are open fits every fact of its
/// shape, `k ∈ ℕ` every fact putting a number in ℕ, and taken first it
/// multiplies the search by those facts, while one that nothing fits is
/// found out only after every arrangement of them: a step citing the wrong
/// line for six letters ran for hours in written order. Taken last, the
/// open hypothesis is a closed fact, looked up, and the one nothing fits
/// ends the search at once.
///
/// That a hypothesis nothing fits ends the search holds where fixing more
/// letters only narrows what fits it (`settled`). One that can be fitted
/// more ways once letters are fixed is taken up only when no other is left,
/// in written order.
#[allow(clippy::too_many_arguments)]
fn searched(
    patterns: &[&Node],
    facts: &[Node],
    used: &mut Vec<bool>,
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
    reuse: bool,
    as_written: bool,
    mut ways: Option<&mut Ways>,
    asked: &mut usize,
) -> Option<Binding> {
    if patterns.is_empty() {
        if let Some(ways) = ways {
            (ways.found)(&ways.path, binding);
            return None;
        }
        return Some(binding.clone());
    }
    *asked += 1;
    let fitting = |p: &Node, used: &[bool]| {
        fits(
            p, facts, used, binding, variables, library, sites, reuse, as_written,
        )
    };
    let mut fewest: Option<(usize, Vec<Fit>)> = None;
    // A hypothesis no line fits that numerals may decide once its letters
    // are fixed, (a, b) ≠ (c, d) with A = (a, b) still to supply, waits for
    // the hypotheses that fix them. One of a kind numerals never decide, "f
    // is one-to-one", ends the search as any other nothing fits.
    let mut waiting: Vec<usize> = Vec::new();
    for (at, p) in patterns.iter().enumerate() {
        if !settled(p, binding, variables, library) {
            continue;
        }
        let these = fitting(p, used);
        if these.is_empty() {
            if numerals_once_fixed(p, variables, binding)
                && may_need_no_line(p, variables, &library.library.targets)
            {
                waiting.push(at);
                continue;
            }
            return None;
        }
        if fewest.as_ref().is_none_or(|(_, f)| these.len() < f.len()) {
            fewest = Some((at, these));
        }
    }
    let (at, these) = match fewest {
        Some(f) => f,
        None => {
            let next = (0..patterns.len())
                .find(|i| !waiting.contains(i))
                .unwrap_or(0);
            (next, fitting(patterns[next], used))
        }
    };
    let rest: Vec<&Node> = patterns
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != at)
        .map(|(_, p)| *p)
        .collect();
    // A fact stated twice among the facts, by a line and by the parts of
    // another, fits as two candidates that bind alike; the search below
    // each is the same, and a way is told by the facts it takes, so only
    // the first is tried. Thirty hypotheses with two copies each are 2^30
    // ways otherwise, which a graph given in full asks.
    let mut tried: Vec<Tried> = Vec::new();
    for fit in these {
        let key = Tried {
            fact: fit.fact.map(|i| facts[i].by_shape()),
            binding: fit
                .binding
                .iter()
                .map(|(k, v)| (*k, v.by_shape()))
                .collect(),
        };
        if tried.contains(&key) {
            continue;
        }
        tried.push(key);
        if let (true, Some(i)) = (fit.takes, fit.fact) {
            used[i] = true;
        }
        // A fact that supplies a hypothesis is one the way uses, taken for
        // the hypotheses after it or not.
        if let (Some(ways), Some(i)) = (ways.as_deref_mut(), fit.fact) {
            ways.path.push(i);
        }
        let done = searched(
            &rest,
            facts,
            used,
            &fit.binding,
            variables,
            library,
            sites,
            reuse,
            as_written,
            ways.as_deref_mut(),
            asked,
        );
        if let (Some(ways), Some(_)) = (ways.as_deref_mut(), fit.fact) {
            ways.path.pop();
        }
        if let (true, Some(i)) = (fit.takes, fit.fact) {
            used[i] = false;
        }
        if done.is_some() {
            return done;
        }
    }
    None
}

/// Whether fixing more letters can only narrow what fits a hypothesis, so
/// that one nothing fits now is one nothing will.
///
/// Three readings widen as letters are fixed. A property applied, `P(a)`,
/// is the formula P stands for once another hypothesis has said what that
/// is, and the formula may be a "there is" an instance gives. A "for all"
/// is read over a smaller domain once its letters are fixed (`narrowed`).
/// A "there is" whose body is an equation is met by no line once one side
/// is closed (`self_evident`), unless one side is closed already
/// (`read_off_already`). A hypothesis with none of these, or with
/// every letter fixed, is matched as it is written.
fn settled(
    pattern: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
) -> bool {
    if all_bound(pattern, variables, binding) {
        return true;
    }
    let applied = library.ctx.props.contains_key(&pattern.notation())
        && pattern.children().len() == 2
        && pattern.children()[0].is_name();
    !(applied
        || pattern.notation() == FOR_ALL
        || (library.ctx.existences.contains(&pattern.notation())
            && !read_off_already(pattern, binding, variables, library)))
}

/// Whether a "there is" whose body is an equation has one side naming no
/// letter still open, the c of `there is m ∈ {0, 1} with c = a^i·b^m`, and
/// runs over sets naming none. The values it takes with no line are read off
/// the other side against that one (`self_evident`), i open or not, so where
/// that gives none now, none is given once i is fixed.
fn read_off_already(
    exists: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
) -> bool {
    let sets = existential_levels(exists, library).letters;
    if !over_sets(exists, library)
        || !sets.iter().all(|l| all_bound(l.domain, variables, binding))
    {
        return false;
    }
    let BodyReading { body, inside, seen } =
        body_reading(exists, binding, variables, library);
    library.ctx.equations.contains(&body.notation())
        && body.children().iter().any(|s| all_bound(s, &seen, &inside))
}

/// One way a fact supplies a hypothesis: the binding it is supplied under,
/// the fact by its index (none where the hypothesis needs no line), and
/// whether the fact is taken from the hypotheses after it.
struct Fit {
    fact: Option<usize>,
    binding: Binding,
    takes: bool,
}

/// Every way the facts `used` does not mark supply one hypothesis under the
/// binding, in the order they are tried. `as_written` keeps only a fact
/// matched with the hypothesis as the item writes it and spelt alike with
/// it at the binding (`search`).
#[allow(clippy::too_many_arguments)]
fn fits(
    first: &Node,
    facts: &[Node],
    used: &[bool],
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
    reuse: bool,
    as_written: bool,
) -> Vec<Fit> {
    let mut out = Vec::new();
    let ctx = library.reading();
    let mut first = first.clone();
    // A property already bound stands for a formula, so what it asks of the
    // facts is that formula rather than the application. Filling it in first
    // is what lets the rules below see it: `P(a)` may turn out to be a
    // "there is", and then a fact giving an instance of it supplies it.
    let mut open_names: Cow<BTreeSet<String>> = Cow::Borrowed(variables);
    if ctx.props.contains_key(&first.notation())
        && first.children().len() == 2
        && first.children()[0].is_name()
    {
        if let Some(stands) = binding.get(&first.children()[0].text()) {
            if stands.notation() == PROPERTY_OF {
                // The argument is read through the binding whole: P(k + 1)
                // with k bound to o asks the property of o + 1.
                let terms: Binding = binding
                    .iter()
                    .filter(|(_, t)| t.notation() != PROPERTY_OF)
                    .map(|(v, t)| (*v, t.clone()))
                    .collect();
                let arg = substitute_apart(&first.children()[1], &terms, &ctx);
                let mut at = Binding::new();
                at.insert(stands.text(), arg.clone());
                first = substitute_apart(&stands.children()[0], &at, &ctx);
                // The formula a property stands for is the step's own, so a
                // name in it is the step's, even spelt as one of the item's.
                // Only a letter of the argument still to be matched is the
                // item's to fill.
                let unbound: BTreeSet<String> = arg
                    .names()
                    .iter()
                    .map(|n| n.to_string())
                    .filter(|n| {
                        variables.contains(n) && !binding.contains_key(n.as_str())
                    })
                    .collect();
                open_names = Cow::Owned(unbound);
            }
        }
    }
    // An equation whose two sides are one once the binding is put in needs
    // no line (`SYNTAX.md`, "An identity element goes without saying"):
    // |X| = m at X := A and m := |A|.
    if ctx.equations.contains(&first.notation())
        && first.children().len() == 2
        && all_bound(&first, variables, binding)
    {
        let terms: Binding = binding
            .iter()
            .filter(|(_, t)| t.notation() != PROPERTY_OF)
            .map(|(v, t)| (*v, t.clone()))
            .collect();
        let put = |side: &Node| substitute_apart(side, &terms, &ctx);
        let none = IndexMap::new();
        if alike(
            &put(&first.children()[0]),
            &put(&first.children()[1]),
            ctx,
            &none,
            &none,
        ) {
            out.push(Fit {
                fact: None,
                binding: binding.clone(),
                takes: false,
            });
        }
    }
    // An equation, or the denial of one, is searched for each way round
    // (`either_way`): which way the hypothesis is read is decided by the
    // hypotheses after it as much as by the fact it is matched with.
    let readings = either_way(&first, library);
    let read = if as_written {
        &readings[..1]
    } else {
        &readings[..]
    };
    for first in read {
        let mut body_form: Option<(Node, BTreeSet<String>)> = None;
        // The letters a "there is" binds are its own, though the item may
        // write the same letter elsewhere: set-image's s in {E(s) : s ∈ Y}
        // is bound by the claim, and its "there is s ∈ Y" binds it anew.
        let mut inside = binding.clone();
        if over_sets(first, library) && first.children().len() > 2 {
            let read = body_reading(first, binding, open_names.as_ref(), library);
            inside = read.inside;
            body_form = Some((read.body.clone(), read.seen));
        }
        let forms = iter::once((first, open_names.as_ref()))
            .chain(body_form.iter().map(|(n, s)| (n, s)));
        // Whether every variable of the hypothesis is already bound, which is
        // the same for every fact tried here, so asked at most once.
        let mut pinned: Option<bool> = None;
        for i in 0..facts.len() {
            if used[i] {
                continue;
            }
            let fact = &facts[i];
            for (which, (form, seen)) in forms.clone().enumerate() {
                let is_first = which == 0;
                let at = if is_first { binding } else { &inside };
                // Every way the fact fits, since the hypotheses after this one
                // may hold only under one of them: `{a, b} ⊆ X` fits
                // `{v, w} ⊆ X` with a := v and with a := w.
                let mut found = match_every_way(form, fact, at, seen, sites, ctx);
                // A fact matched only otherwise than as written is not read
                // again as an instance or over a smaller set.
                let matched = !found.is_empty();
                if as_written && is_first {
                    found.retain(|b| written_alike(form, fact, b, library));
                }
                if !matched
                    && is_first
                    && library.ctx.existences.contains(&first.notation())
                    && first.children().len() == 2
                    && library.members.contains(&fact.notation())
                    && fact.children().len() == 2
                {
                    found = match_every_way(
                        &first.children()[1],
                        &fact.children()[1],
                        binding,
                        variables,
                        sites,
                        ctx,
                    );
                }
                // A "for all" said of a set is said of every set inside it
                // (`SYNTAX.md`).
                if found.is_empty() && !matched && is_first {
                    if let Some(smaller) = narrowed(first, fact, binding, &ctx) {
                        found =
                            match_every_way(form, &smaller, binding, seen, sites, ctx);
                    }
                }
                for found in found {
                    // A "there is" given by an instance is given only where the
                    // instance is in the domain: the step's requires lines are
                    // where `SYNTAX.md` has a witness named. Matching the body
                    // alone took any value at all.
                    if !is_first {
                        let remaining: Vec<Node> = facts
                            .iter()
                            .zip(used.iter())
                            .filter(|(_, u)| !**u)
                            .map(|(f, _)| f.clone())
                            .collect();
                        if !witnessed_in(
                            first, &found, &remaining, seen, library, sites,
                        ) {
                            continue;
                        }
                    }
                    // A fact is used once when nothing has pinned the binding
                    // yet, or a variable free in two hypotheses binds to
                    // whatever made the first of them match and the second is
                    // then satisfied by the same line. Where the claim has
                    // already pinned it, one line may legitimately answer two
                    // requirements. A hypothesis whose every variable the
                    // binding already fixed is a closed claim, and what goes
                    // wrong above cannot: nothing is left for the line to bind.
                    let pinned = *pinned
                        .get_or_insert_with(|| all_bound(first, variables, binding));
                    out.push(Fit {
                        fact: Some(i),
                        binding: found,
                        takes: !(reuse || pinned),
                    });
                }
            }
        }
        // An equation the body asks whose one side names no open letter is
        // the same on both sides once the witnesses are read off the other,
        // and needs no line (`SYNTAX.md`, the literal-instance rule):
        // t = a·m + b·n at t := a·x + b·y is met by m := x and n := y.
        if let Some((body, seen)) = &body_form {
            if let Some(same) = self_evident(body, binding, seen, &ctx) {
                if let Some(found) = match_tree(body, &same, binding, seen, sites, ctx)
                {
                    let remaining: Vec<Node> = facts
                        .iter()
                        .zip(used.iter())
                        .filter(|(_, u)| !**u)
                        .map(|(f, _)| f.clone())
                        .collect();
                    if witnessed_in(first, &found, &remaining, seen, library, sites) {
                        out.push(Fit {
                            fact: None,
                            binding: found,
                            takes: false,
                        });
                    }
                }
            }
        }
    }
    // An equation the item asks outright is met the same way, after every
    // fact: `a mod m = r` at m := 3 and r := x mod 3 is x mod 3 = x mod 3
    // with a := x, which needs no line.
    if let Some(same) = self_evident(&first, binding, &open_names, &ctx) {
        if let Some(found) = match_tree(&first, &same, binding, &open_names, sites, ctx)
        {
            out.push(Fit {
                fact: None,
                binding: found,
                takes: false,
            });
        }
    }
    // What a cited item asks is shown as a partial operation's condition is
    // (`SYNTAX.md`), after every fact, so a line saying it is still the one
    // that does: where numerals alone decide it, it needs no line, 0 < 1/3
    // at y := 1/3; and an "or" needs only one of its sides, by numerals or
    // by a fact, 0 < x or 0 < 1/3.
    if all_bound(&first, variables, binding) {
        let terms: Binding = binding
            .iter()
            .filter(|(_, t)| t.notation() != PROPERTY_OF)
            .map(|(v, t)| (*v, t.clone()))
            .collect();
        let at = substitute_apart(&first, &terms, &ctx);
        let none = IndexMap::new();
        let stated = |side: &Node| {
            facts
                .iter()
                .zip(used)
                .any(|(f, u)| !*u && alike(side, f, ctx, &none, &none))
        };
        let targets = &library.library.targets;
        let either = match (at.notation(), at.children()) {
            (DISJUNCTION, [left, right]) => [left, right]
                .iter()
                .any(|side| numerals_hold(side, targets) || stated(side)),
            _ => false,
        };
        if either || numerals_hold(&at, targets) {
            out.push(Fit {
                fact: None,
                binding: binding.clone(),
                takes: false,
            });
        }
    }
    out
}

/// Whether `pattern` at `binding` is `ground` as written: the two spelt
/// alike once each is in its standard form, with no equation turned and no
/// notation's places swapped.
pub(super) fn written_alike(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    library: &Cite,
) -> bool {
    let ctx = library.reading();
    standard(&substitute_apart(pattern, binding, &ctx), &ctx)
        .spelt_alike(&standard(ground, &ctx))
}

/// Whether `ground` writes each fact in the form `pattern` at `binding`
/// writes it, wherever the two trees stand alike: not `x ⊆ S` in one
/// where the other has `x ∈ 𝒫S`, nor `P is on line AB` where it has `P ∈
/// line AB` (`rules::OTHER_FORMS`). A line in one form supplies the other
/// where an item asks it, as a range reads them (`GRAMMAR.md`); but a
/// claim is an item's conclusion only in the form the item writes it, so
/// that what turns one into the other is the definition, cited.
pub(super) fn parts_alike(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    library: &Cite,
) -> bool {
    let ctx = library.reading();
    same_forms(&substitute_apart(pattern, binding, &ctx), ground, &ctx)
}

/// `parts_alike` of two trees, walked together while they have one
/// notation and as many children; below a place they part, as a letter
/// does from what a define gives it, nothing is asked.
fn same_forms(a: &Node, b: &Node, ctx: &Context) -> bool {
    if read_otherwise(a, ctx) != read_otherwise(b, ctx)
        && standard(a, ctx).spelling() == standard(b, ctx).spelling()
    {
        return false;
    }
    if a.notation() != b.notation() || a.children().len() != b.children().len() {
        return true;
    }
    a.children()
        .iter()
        .zip(b.children())
        .all(|(x, y)| same_forms(x, y, ctx))
}

/// Whether the fact `node` writes is read in its other form at its head:
/// `x ⊆ S` read as `x ∈ 𝒫S` (`Rewrite::OtherForm`).
fn read_otherwise(node: &Node, ctx: &Context) -> bool {
    spelt_standardized(node, ctx).is_some_and(|s| {
        s.notes
            .iter()
            .any(|r| r.at.is_empty() && matches!(r.rewrite, Rewrite::OtherForm(_)))
    })
}

/// The equation L = L, where `body` is an equation one side of which, L
/// under the binding, names no letter still open; else None.
fn self_evident(
    body: &Node,
    binding: &Binding,
    open: &BTreeSet<String>,
    ctx: &Context,
) -> Option<Node> {
    if !ctx.equations.contains(&body.notation()) || body.children().len() != 2 {
        return None;
    }
    let closed = |side: &Node| {
        side.names()
            .iter()
            .all(|n| !open.contains(n.as_str()) || binding.contains_key(n.as_str()))
    };
    let side = body.children().iter().find(|s| closed(s))?;
    if body.children().iter().all(closed) {
        return None;
    }
    let terms: Binding = binding
        .iter()
        .filter(|(_, t)| t.notation() != PROPERTY_OF)
        .map(|(v, t)| (*v, t.clone()))
        .collect();
    let spelt = substitute_apart(side, &terms, ctx);
    Some(body.with_children(vec![spelt.clone(), spelt]))
}

/// Whether numerals alone decide `fact` holds (`plain_arithmetic`), as
/// `arithmetic` decides a claim with no letter in it: 0 < 1/3, 2 ≠ 0.
pub fn numerals_hold(fact: &Node, targets: &Targets) -> bool {
    if !plain_arithmetic(fact) {
        return false;
    }
    let term = term_of_node(fact, targets);
    reals::decides(&term, false)
        && matches!(reals::decide_closed(&term), Built(Verdict::Holds(true)))
}

/// Where `fact` says two pairs of numerals differ, the coordinate they
/// differ at, as `numerals_hold` decides them (`reals::pairs_apart_at`):
/// the first of (4, 1) ≠ (5, 0). None for any other fact.
pub fn numerals_apart(fact: &Node, targets: &Targets) -> Option<Coordinate> {
    let pairs = pairs::relation(&term_of_node(fact, targets)).filter(|p| p.apart)?;
    reals::pairs_apart_at(&pairs)
}

/// Whether `fact` is one numerals alone may settle, with no line saying it,
/// where a partial operation asks it or a cited item does (`SYNTAX.md`):
/// a fact of numerals in plain arithmetic, 0 < 1/3, 2 ≠ 0, 3 is odd. One
/// with a letter in it, or a name, or a square root, a root, a real power,
/// π, e, i or degrees, needs a line: √5 ≠ 0, ln(2) ≠ 0.
pub fn plain_arithmetic(fact: &Node) -> bool {
    plain_but(fact, &|_| false)
}

/// Whether `pattern`, with a letter still open, is a fact numerals alone
/// may decide once the letters are fixed (`plain_arithmetic`): an open
/// letter stands for a term the binding has yet to give, so it is taken as
/// plain, and a fixed one is the term it is fixed at. One with every letter
/// fixed is what it is.
fn numerals_once_fixed(
    pattern: &Node,
    variables: &BTreeSet<String>,
    binding: &Binding,
) -> bool {
    let letter = |n: &Node| {
        n.is_name()
            && variables.contains(n.text().as_str())
            && binding.get(&n.text()).is_none_or(plain_arithmetic)
    };
    !all_bound(pattern, variables, binding) && plain_but(pattern, &letter)
}

/// Whether `pattern` is of a kind that may need no line once its letters
/// are fixed (`fits`): one numerals decide (`reals::decides`), an "or",
/// which holds where a side does, or a letter still open that may stand for
/// one of these, as Q of "not Q" may.
fn may_need_no_line(
    pattern: &Node,
    variables: &BTreeSet<String>,
    targets: &Targets,
) -> bool {
    let open = |n: &Node| n.is_name() && variables.contains(n.text().as_str());
    let denied = match (pattern.notation(), pattern.children()) {
        (LOGICAL_NOT, [inside]) => inside,
        _ => pattern,
    };
    if open(denied) || pattern.notation() == DISJUNCTION {
        return true;
    }
    let open_set = matches!(denied.children(), [_, set] if open(set));
    reals::decides(&term_of_node(pattern, targets), open_set)
}

/// `plain_arithmetic`, taking each node `open` holds of as plain.
fn plain_but(fact: &Node, open: &dyn Fn(&Node) -> bool) -> bool {
    if open(fact) {
        return true;
    }
    let not_plain = matches!(
        fact.notation(),
        NAME | SQUARE_ROOT | ROOT | REAL_POWER | PI | EULER | IMAGINARY_UNIT | DEGREES
    );
    !not_plain && fact.children().iter().all(|c| plain_but(c, open))
}

/// Every one of the variables the tree names is bound already.
fn all_bound(tree: &Node, variables: &BTreeSet<String>, binding: &Binding) -> bool {
    if tree.is_name()
        && variables.contains(tree.text().as_str())
        && !binding.contains_key(&tree.text())
    {
        return false;
    }
    tree.children()
        .iter()
        .all(|c| all_bound(c, variables, binding))
}

/// Whether the declared table puts the set `inner` inside `outer`.
///
/// Both are parsed sets: a number system, or a range {a, …, b}.
/// `rules::WITHIN` and `rules::RANGE_WITHIN` are the table, which the
/// elaborator reads as well.
pub fn set_within(inner: &Node, outer: &Node) -> bool {
    if outer.notation() != NUMBER_SYSTEMS {
        return false;
    }
    let big = rules::System::of_sign(&outer.text());
    if inner.notation() == NUMBER_SYSTEMS {
        return rules::System::maybe_within(rules::System::of_sign(&inner.text()), big);
    }
    if inner.notation() == INTEGER_RANGE && inner.children().len() == 2 {
        let start = &inner.children()[0];
        let begins = if start.notation() == NUMERAL {
            start
                .text()
                .parse::<u32>()
                .ok()
                .and_then(rules::numeral_label)
        } else {
            None
        };
        return rules::RANGE_WITHIN.iter().any(|row| {
            (row.first.is_none() || row.first == begins)
                && rules::System::maybe_within(rules::System::of_label(row.system), big)
        });
    }
    false
}

/// A "for all" fact read over the smaller domain a pattern asks for, or
/// None where the table does not put that domain inside the fact's.
fn narrowed(
    pattern: &Node,
    fact: &Node,
    binding: &Binding,
    ctx: &Context,
) -> Option<Node> {
    if pattern.notation() != FOR_ALL
        || fact.notation() != FOR_ALL
        || pattern.children().len() != 3
        || fact.children().len() != 3
    {
        return None;
    }
    // The domain is read only once the match has fixed every letter in it:
    // {a, …, b} says nothing until a is known to be 1.
    if pattern.children()[1]
        .names()
        .iter()
        .any(|n| !binding.contains_key(n.as_str()))
    {
        return None;
    }
    let terms: Binding = binding
        .iter()
        .filter(|(_, t)| t.notation() != PROPERTY_OF)
        .map(|(v, t)| (*v, t.clone()))
        .collect();
    let asked = substitute_apart(&pattern.children()[1], &terms, ctx);
    if !set_within(&asked, &fact.children()[1]) {
        return None;
    }
    Some(fact.with_children(vec![
        fact.children()[0].clone(),
        asked,
        fact.children()[2].clone(),
    ]))
}

/// The names a "there is" binds, each with its domain, outermost first, and
/// the body they are said of. A "there is" holds its body last and names its
/// variable and domain before it; one whose body is a "there is" again, as
/// "there are m, n ∈ ℤ with …" builds, binds each in turn, so a "there is"
/// of several names is read the same way as one of one.
fn existential_levels<'n>(exists: &'n Node, library: &Cite) -> ExistsLevels<'n> {
    let mut letters = Vec::new();
    let mut body = exists;
    while over_sets(body, library) && body.children().len() == 3 {
        letters.push(ExistsLetter {
            name: &body.children()[0],
            domain: &body.children()[1],
        });
        body = &body.children()[2];
    }
    ExistsLevels { letters, body }
}

/// Whether `node` says there is a member of some set. "There is a group" is
/// not read at a group a fact names: a line states it, or an exhibit.
pub fn over_sets(node: &Node, library: &Library) -> bool {
    library.ctx.existences.contains(&node.notation())
        && node.notation() != THERE_IS_GROUP
}

/// What a "there is" binds, outermost first, and the body it says of them
/// (`existential_levels`).
struct ExistsLevels<'n> {
    letters: Vec<ExistsLetter<'n>>,
    body: &'n Node,
}

/// Whether `fact` says `value : X → Y`, where `domain` is the functions from
/// X to Y: what "there is f : X → Y with …" runs over is that set, and the
/// line naming its witness, as an obtain from it does, says the function's
/// type (`there-is-function`).
fn typed_into(
    fact: &Node,
    value: &Node,
    domain: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
) -> bool {
    let ([from, to], [f, x, y]) = (domain.children(), fact.children()) else {
        return false;
    };
    if domain.notation() != FUNCTIONS_FROM
        || fact.notation() != FUNCTION_TYPE
        || !f.spelt_alike(value)
    {
        return false;
    }
    let ctx = library.reading();
    match_tree(from, x, binding, variables, sites, ctx)
        .and_then(|at| match_tree(to, y, &at, variables, sites, ctx))
        .is_some()
}

/// Whether one of the facts puts each value a "there is" was given in the
/// domain it ranges over (`unwitnessed`).
fn witnessed_in(
    exists: &Node,
    binding: &Binding,
    facts: &[Node],
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
) -> bool {
    unwitnessed(exists, binding, facts, variables, library, sites).is_empty()
}

/// A letter a "there is" binds, and the domain it ranges over.
pub struct ExistsLetter<'n> {
    pub name: &'n Node,
    pub domain: &'n Node,
}

/// Each letter a "there is" binds whose value none of the facts puts in
/// the domain it ranges over, or that was given no value.
pub(super) fn unwitnessed<'n>(
    exists: &'n Node,
    binding: &Binding,
    facts: &[Node],
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
) -> Vec<ExistsLetter<'n>> {
    existential_levels(exists, library)
        .letters
        .into_iter()
        .filter(|letter| letter.name.is_name())
        .filter(|&ExistsLetter { name, domain }| {
            let Some(value) = binding.get(&name.text()) else {
                return true;
            };
            // The value as written and a fact's term are compared in
            // their standard spelling, k² as k^2.
            let value = standard(value, &library.ctx);
            !facts.iter().any(|f| {
                let member = library.members.contains(&f.notation())
                    && f.children().len() == 2
                    && standard(&f.children()[0], &library.ctx).spelt_alike(&value)
                    && match_tree(
                        domain,
                        &f.children()[1],
                        binding,
                        variables,
                        sites,
                        &library.ctx,
                    )
                    .is_some();
                member
                    || typed_into(f, &value, domain, binding, variables, library, sites)
            })
        })
        .collect()
}

/// A "there is"'s body, to be matched against a fact, and the binding and
/// the open letters to match it under: those the "there is" binds are its
/// own, taken out of the binding and open in the body.
pub(super) struct BodyReading<'n> {
    pub(super) body: &'n Node,
    pub(super) inside: Binding,
    pub(super) seen: BTreeSet<String>,
}

/// `exists`'s body read under `binding`, its own letters open beside
/// `open` (`BodyReading`).
pub(super) fn body_reading<'n>(
    exists: &'n Node,
    binding: &Binding,
    open: &BTreeSet<String>,
    library: &Cite,
) -> BodyReading<'n> {
    let ExistsLevels { letters, body } = existential_levels(exists, library);
    let mut inside = binding.clone();
    let mut seen = open.clone();
    for ExistsLetter { name, .. } in letters {
        if name.is_name() {
            seen.insert(name.text().to_string());
            inside.shift_remove(&name.text());
        }
    }
    BodyReading { body, inside, seen }
}
