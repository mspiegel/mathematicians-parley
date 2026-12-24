//! A cited item's hypotheses carried to the wording its set.mm lemma asks
//! them in (`METAMATH.md`, a cited item's hypotheses, as its lemma asks
//! them), by the build's own tables and nothing looked for.

use super::*;
use crate::metamath::{numerals, tables};
use crate::Problem;
use std::iter;

/// Why an entry naming an item hypothesis the step supplies no fact for
/// (`names_unsupplied`) does not reach what the lemma asks.
const UNSUPPLIED: &str = "names a hypothesis the step supplies no fact for";

impl Elaborator<'_> {
    /// What the record says each hypothesis of `label` stands for, where
    /// `label` is a lemma the cited item's record names, applied at the
    /// citation's scope `at` (`metamath-hypotheses`, `DATABASE.md`): its
    /// list, or the item's hypotheses one for one where it gives none. None
    /// for any other lemma, or another scope.
    pub(in crate::metamath) fn lemma_entries(
        &self,
        label: &str,
        at: &Rpn,
    ) -> Option<Entries> {
        let given = self.item_facts.as_ref()?;
        if !given.lemmas.iter().any(|l| l == label) || given.scope != *at {
            return None;
        }
        Some(match given.lists.iter().find(|(of, _)| of == label) {
            Some((_, asks)) => Entries {
                asks: asks.clone(),
                listed: true,
                next: 0,
            },
            None => Entries {
                asks: given
                    .labels
                    .iter()
                    .flatten()
                    .map(|l| Ask::Items(vec![l.clone()]))
                    .collect(),
                listed: false,
                next: 0,
            },
        })
    }

    /// `binding` with each letter of `label` the claim leaves open fixed by
    /// the record's entries (`lemma_entries`): each hypothesis the lemma
    /// asks, its essentials and then each conjunct of its antecedents, in
    /// turn, fitted to the item hypothesis its entry names where it names
    /// one. `mtbird`'s ch is H2's ¬Q, not some other denial the step
    /// holds. Unchanged where the record's entries do not apply.
    pub(in crate::metamath) fn bound_by_entries(
        &mut self,
        label: &str,
        asks: &[Term],
        binding: Binding,
        variables: &Vars,
        at: &Rpn,
    ) -> Checked<Binding> {
        let Some(entries) = self.lemma_entries(label, at) else {
            return Ok(binding);
        };
        let Some(given) = self.item_facts.clone() else {
            return Ok(binding);
        };
        let hypotheses: Vec<Term> = asks.iter().flat_map(conjuncts_of).collect();
        let mut binding = binding;
        // Each item letter a value names, and the letter nothing holds that
        // stands for it in the lemma.
        let mut moved: Binding = Binding::new();
        for (ask, entry) in hypotheses.iter().zip(&entries.asks) {
            let Ask::Items(labels) = entry else { continue };
            let [label] = labels.as_slice() else { continue };
            let place = given
                .labels
                .iter()
                .position(|l| l.as_deref() == Some(label));
            let Some(item) = given.items.iter().find(|i| Some(i.place) == place) else {
                continue;
            };
            // An essential stated under the lemma's context says its fact
            // after the context.
            let said = match (ask.label(), ask.children()) {
                (Some("wi"), [context, fact]) if context.variable().is_some() => fact,
                _ => ask,
            };
            // Only a letter no part of the statement names, `mtbird`'s ch,
            // is fixed here: one the statement names is fitted with the
            // rest of the lemma, the item's facts offered first
            // (`fit_open_antecedents`).
            let mut letters = variables.clone();
            letters.extend(names_of(said));
            if let Some(more) = fit(said, &self.to_term(&item.said), &binding, &letters)
            {
                // A bound letter keeps the lemma's own, renamed where it is
                // read (`renaming`), unless a value fixed here names the
                // item's letter in its place: `gcoefeq`'s A read as a(j)
                // under the item's sum over j asks its scope's k to stand
                // where j does. That letter is one nothing holds
                // (`letters_unheld`), and the value is spelt with it, A as
                // a(k′): the item's j may be bound in the scope too, by
                // the hypothesis itself where it is assumed.
                let bound: Vec<(Symbol, Symbol)> = more
                    .iter()
                    .filter(|(letter, _)| {
                        self.is_setvar(&self.float_of(letter.as_str()))
                    })
                    .filter_map(|(letter, value)| {
                        Some((*letter, value.variable_symbol()?))
                    })
                    .collect();
                for (letter, value) in more.iter() {
                    if variables.contains(letter)
                        || binding.contains_key(letter)
                        || bound.iter().any(|(own, _)| own == letter)
                    {
                        continue;
                    }
                    for (own, item_letter) in &bound {
                        if value.names().contains(item_letter)
                            && !variables.contains(own)
                            && !binding.contains_key(own)
                        {
                            if !moved.contains_key(item_letter) {
                                let fresh = self.spare_var()?;
                                moved.insert(*item_letter, self.var_of(&fresh));
                            }
                            binding.insert(*own, moved[item_letter].clone());
                        }
                    }
                    binding.insert(*letter, value.substitute(&moved));
                }
            }
        }
        Ok(binding)
    }

    /// ( scope -> ask ) for a hypothesis the lemma states, an essential, by
    /// the next entry: from its item hypotheses (`asked_from_items`), by
    /// set.mm's own rules for `none` (`own_essential`), or from the cited
    /// sentence's premise for `premise` (`by_premise`). A defect where the
    /// entries run out, the next names a hypothesis the step supplies no
    /// fact for (`names_unsupplied`), or the next does not reach it.
    pub(in crate::metamath) fn essential_by_entry(
        &mut self,
        ask: &Term,
        entries: &mut Entries,
        at: EntryAt<'_>,
    ) -> Checked<Proof> {
        let EntryAt {
            scope, label, line, ..
        } = at;
        let Some(entry) = entries.asks.get(entries.next).cloned() else {
            return Err(self.unreached_ask(ask, label, line, "has no entry left"));
        };
        entries.next += 1;
        if self.names_unsupplied(&entry) {
            return Err(self.unreached_ask(ask, label, line, UNSUPPLIED));
        }
        let proved = match &entry {
            Ask::None => self.own_essential(ask, scope)?,
            _ => self.by_entry(ask, &entry, scope)?,
        };
        match proved {
            Built(p) => Ok(p),
            Declined(_) => {
                Err(self.unreached_ask(ask, label, line, "is not reached by its entry"))
            }
        }
    }

    /// ( scope -> ask ) for an antecedent the lemma asks, by the entries in
    /// turn: an "and" conjunct by conjunct (`rules::JOIN`), one entry to a
    /// conjunct, or to a run of them one item says together (`gbetne0`'s
    /// "between"); and where its conjuncts are not reached so, the whole by
    /// the next entry. A defect where nothing reaches it.
    pub(in crate::metamath) fn antecedent_by_entries(
        &mut self,
        ask: &Term,
        entries: &mut Entries,
        at: EntryAt<'_>,
    ) -> Checked<Proof> {
        let EntryAt {
            scope,
            held,
            label,
            line,
        } = at;
        let start = entries.next;
        let mut run = None;
        if let Built(p) =
            self.conjuncts_by_entries(ask, entries, &mut run, scope, held)?
        {
            return Ok(p);
        }
        entries.next = start;
        let Some(entry) = entries.asks.get(entries.next).cloned() else {
            return Err(self.unreached_ask(ask, label, line, "has no entry left"));
        };
        entries.next += 1;
        if self.names_unsupplied(&entry) {
            return Err(self.unreached_ask(ask, label, line, UNSUPPLIED));
        }
        match self.by_entry(ask, &entry, scope)? {
            Built(p) => Ok(p),
            Declined(_) => Err(self.unreached_ask(
                ask,
                label,
                line,
                "is not reached by its entries",
            )),
        }
    }

    /// Whether `said` is the cited sentence's premise, which the citation
    /// holds as it stands (`premise_given`) and no item hypothesis says.
    pub(in crate::metamath) fn is_sentence_premise(&self, said: &Rpn) -> bool {
        let Some(given) = self.hypotheses_given.as_ref() else {
            return false;
        };
        let item = self
            .item_facts
            .as_ref()
            .is_some_and(|i| i.items.iter().any(|f| f.said == *said));
        !item && given.keys().contains(said)
    }

    /// Whether `entry` names an item hypothesis the step supplies no fact
    /// for (`recorded_hypotheses`), which is a defect in the record: what
    /// the lemma asks there has no source the record names.
    fn names_unsupplied(&self, entry: &Ask) -> bool {
        let (Ask::Items(labels), Some(given)) = (entry, self.item_facts.as_ref())
        else {
            return false;
        };
        labels.iter().any(|label| {
            let place = given
                .labels
                .iter()
                .position(|l| l.as_deref() == Some(label));
            !given.items.iter().any(|i| Some(i.place) == place)
        })
    }

    /// Whether the item hypothesis `label` says an "and" at the citation,
    /// several facts set.mm asks one by one (`gtriext`'s triangle), or says
    /// several things, so that its entry may give a run of conjuncts.
    fn says_an_and(&self, label: &str) -> bool {
        let Some(given) = self.item_facts.as_ref() else {
            return false;
        };
        let said = given.said_by(label);
        said.len() > 1
            || said.iter().any(|i| {
                let said = self.to_term(&i.said);
                said.label()
                    .is_some_and(|l| lookup(rules::JOIN, l).is_some())
            })
    }

    /// Whether the citation reads its sentence through its ↔ or "if", so
    /// that the side it reads from is given as a premise (`premise_given`):
    /// a fact given that no item hypothesis says.
    pub(in crate::metamath) fn premise_read(&self) -> bool {
        let Some(given) = self.hypotheses_given.as_ref() else {
            return false;
        };
        given
            .keys()
            .iter()
            .any(|said| self.is_sentence_premise(said))
    }

    /// A defect in the cited record: what `label` asks, and why the record's
    /// entries do not give it.
    fn unreached_ask(
        &self,
        ask: &Term,
        label: &str,
        line: usize,
        why: &str,
    ) -> Problem {
        let cited = self
            .item_facts
            .as_ref()
            .map(|i| i.lemmas.join(", "))
            .unwrap_or_default();
        self.defect(
            line,
            format!(
                "{label} ({cited}) asks {}, which {why} in the record's metamath-hypotheses",
                self.kernel_text(&self.rpn(ask))
            ),
        )
    }

    /// `antecedent_by_entries` without the whole: each conjunct of an "and"
    /// by the next entry, or by `run`, the single item the last entry named,
    /// where it gives this conjunct too.
    fn conjuncts_by_entries(
        &mut self,
        ask: &Term,
        entries: &mut Entries,
        run: &mut Option<Ask>,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        if let Some(join) = ask.label().and_then(|l| lookup(rules::JOIN, l)) {
            let parts = ask.children().to_vec();
            let mut proofs = Vec::new();
            for part in &parts {
                proofs.push(take!(
                    self.conjuncts_by_entries(part, entries, run, scope, held)?
                ));
            }
            return Ok(self.joined_by(join, &parts, &proofs, scope));
        }
        // The run first: one item that says several conjuncts gives them
        // all before the next entry is taken, as `DATABASE.md` counts it.
        if let Some(entry) = run.clone() {
            if let Built(p) = self.by_entry(ask, &entry, scope)? {
                return Ok(Built(p));
            }
        }
        if let Some(entry) = entries.asks.get(entries.next).cloned() {
            let by = match (self.names_unsupplied(&entry), &entry) {
                // The whole is then asked by this entry, and is a defect
                // there (`antecedent_by_entries`).
                (true, _) => Route::no(UNSUPPLIED),
                // A thing in the class its `let` line names, as the step
                // holds it (`METAMATH.md`, the sort rule): i ∈ A of a
                // letter let in A ∖ j.
                (false, Ask::None) => match self.held(held, &self.rpn(ask), scope)? {
                    Some(p) => Built(p),
                    None => self.by_entry(ask, &entry, scope)?,
                },
                (false, _) => self.by_entry(ask, &entry, scope)?,
            };
            if let Built(p) = by {
                entries.next += 1;
                *run = match &entry {
                    Ask::Items(labels)
                        if labels.len() == 1 && self.says_an_and(&labels[0]) =>
                    {
                        Some(entry.clone())
                    }
                    _ => None,
                };
                return Ok(Built(p));
            }
        }
        Ok(Route::no("no entry reaches the conjunct"))
    }

    /// ( scope -> ( a /\ b ) ) or the three-part "and" from its parts' proofs,
    /// by `join` (`rules::JOIN`).
    fn joined_by(
        &mut self,
        join: &str,
        parts: &[Term],
        proofs: &[Proof],
        scope: &Rpn,
    ) -> Route<Proof> {
        let said: Vec<Rpn> = parts.iter().map(|p| self.rpn(p)).collect();
        match (said.as_slice(), proofs) {
            ([a, b], [pa, pb]) => Built(self.b.ap(
                join,
                &binds! {"ph" => scope, "ps" => a, "ch" => b},
                &[pa, pb],
            )),
            ([a, b, c], [pa, pb, pc]) => Built(self.b.ap(
                join,
                &binds! {"ph" => scope, "ps" => a, "ch" => b, "th" => c},
                &[pa, pb, pc],
            )),
            _ => Route::no("an \"and\" of more than three parts"),
        }
    }

    /// ( scope -> ask ) by one entry that is not `none` for an essential:
    /// its item hypotheses, `none` under the scope (`own_rule`), or the
    /// cited sentence's premise.
    fn by_entry(
        &mut self,
        ask: &Term,
        entry: &Ask,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        match entry {
            Ask::Items(labels) => {
                let Some(given) = self.item_facts.clone() else {
                    return Ok(Route::no("no cited item"));
                };
                let mut items = Vec::new();
                for label in labels {
                    let said = given.said_by(label);
                    let Some(item) = said.first() else {
                        return Ok(Route::no(
                            "the entry names a hypothesis nothing supplies",
                        ));
                    };
                    // A hypothesis saying several things gives what the
                    // lemma asks by the one of them that says it.
                    if let ([_], [_, _, ..]) = (labels.as_slice(), said.as_slice()) {
                        for one in &said {
                            if let Built(p) =
                                self.asked_from_items(ask, &[one], scope)?
                            {
                                return Ok(Built(p));
                            }
                        }
                        return Ok(Route::no("nothing the hypothesis says reaches it"));
                    }
                    items.push((*item).clone());
                }
                let refs: Vec<&ItemFact> = items.iter().collect();
                self.asked_from_items(ask, &refs, scope)
            }
            Ask::None => self.asked_from_items(ask, &[], scope),
            Ask::Premise => self.by_premise(ask, scope),
        }
    }

    /// ( scope -> ask ) from the cited sentence's own condition or letter, as
    /// the checker recorded it supplied (`premise_given`, `Cited::firsts`),
    /// carried as an item hypothesis is; or from what the item's hypotheses
    /// say and it, in the order the lemmas ask them: f(x) ≤ 0 of the
    /// condition f(x) < 0 by `ltle`, which asks f(x) ∈ ℝ first.
    fn by_premise(&mut self, ask: &Term, scope: &Rpn) -> Checked<Route<Proof>> {
        let Some(given) = self.hypotheses_given.clone() else {
            return Ok(Route::no("the citation reads no premise"));
        };
        let items: Vec<ItemFact> = self
            .item_facts
            .as_ref()
            .map(|i| i.items.clone())
            .unwrap_or_default();
        for (said, proof) in given.entries() {
            if items.iter().any(|f| f.said == said) {
                continue;
            }
            let premise = ItemFact {
                place: usize::MAX,
                sentence: 0,
                said,
                proof,
            };
            if let Built(p) = self.asked_from_items(ask, &[&premise], scope)? {
                return Ok(Built(p));
            }
            let beside: Vec<&ItemFact> =
                items.iter().chain(iter::once(&premise)).collect();
            if let Built(p) = self.asked_from_items(ask, &beside, scope)? {
                return Ok(Built(p));
            }
        }
        Ok(Route::no("no premise reaches it"))
    }

    /// An essential set.mm asks of its own (`none`): a naming, F = F
    /// (`eqid`), or a substitution tie (`Row::Assumed`), stated outright;
    /// one under the scope by `own_rule`.
    fn own_essential(&mut self, ask: &Term, scope: &Rpn) -> Checked<Route<Proof>> {
        let naming = ask.label() == Some("wceq");
        let tie = match (ask.label(), ask.children()) {
            (Some("wi"), [left, right]) => {
                left.label() == Some("wceq")
                    && left.children().first().and_then(Term::label) == Some("cv")
                    && matches!(right.label(), Some("wb") | Some("wceq"))
            }
            _ => false,
        };
        if naming || tie {
            return self.prove_essential(ask, scope, &Facts::new());
        }
        self.asked_from_items(ask, &[], scope)
    }

    /// ( scope -> wanted ) by a rule of set.mm's own, for a `none` entry
    /// (`METAMATH.md`): a membership the page says once or a class's
    /// sethood (`said_once_part`); a thing in the class its sort names, as
    /// its `let` line seals it at the citation; a lemma `rules::PHRASINGS`
    /// names that asks nothing, ({a, …, b}) ∈ Fin by `fzfi`; a sethood under
    /// a "for all", each one closed by `ralrimiva`.
    fn own_rule(&mut self, wanted: &Term, scope: &Rpn) -> Checked<Route<Proof>> {
        if let Built(p) = self.said_once_part(wanted, scope)? {
            return Ok(Built(p));
        }
        // A numeral's being prime, as the build decides it (`prime_decided`):
        // `euclemma`'s 2 ∈ ℙ.
        if let (Some("wcel"), [n, set]) = (wanted.label(), wanted.children()) {
            if set.label() == Some("cprime") && numerals::value(n).is_some() {
                if let Built(p) = self.prime_decided(n, false, scope, &Facts::new())? {
                    return Ok(Built(p));
                }
            }
        }
        let sorted = self.item_facts.as_ref().map(|i| i.at_citation.copy());
        if let Some(sorted) = sorted {
            if let Some(p) = self.held(&sorted, &self.rpn(wanted), scope)? {
                return Ok(Built(p));
            }
        }
        for row in self.phrasing_rows(wanted) {
            let says = self.statement(row.lemma);
            let variables = names_of(&says);
            if let Some(binding) = fit(&says, wanted, &Binding::new(), &variables) {
                let law = self.b.ap(row.lemma, &self.spelt(&binding), &[]);
                let want = self.rpn(wanted);
                return Ok(Built(pf!(self.b; want, scope, law, "a1i")));
            }
        }
        if let (Some("wral"), [body, bound, over]) = (wanted.label(), wanted.children())
        {
            let (x, over_rpn) = (self.rpn(bound), self.rpn(over));
            // `ralrimiva` keeps its letter out of the scope, bound places
            // too. Where the scope spells it, as a "for all" over the same
            // letter among the citation's lines does, the claim is shown over
            // a letter nothing holds and renamed back (`renaming_apart`).
            if x.alone().is_some_and(|l| scope.has(l)) {
                return self.own_rule_renamed(wanted, bound, scope);
            }
            let member = t!(t!(x, "cv"), over_rpn, "wcel");
            // Each one's sethood asks nothing of its being in the set: it is
            // proved under the scope and carried in (`adantr`).
            let outside = take!(self.own_rule(body, scope)?);
            let each = self.b.ap(
                "adantr",
                &binds! {"ph" => scope, "ps" => self.rpn(body), "ch" => &member},
                &[&outside],
            );
            return Ok(Built(self.b.ap(
                "ralrimiva",
                &binds! {"ph" => scope, "ps" => self.rpn(body), "x" => &x, "A" => &over_rpn},
                &[&each],
            )));
        }
        Ok(self.no("no rule of set.mm's own gives {}", &[&self.rpn(wanted)]))
    }

    /// `own_rule` of the "for all" `wanted`, over its letter `bound`, moved
    /// to a letter neither the scope nor `wanted` holds, and carried back
    /// across the renaming.
    fn own_rule_renamed(
        &mut self,
        wanted: &Term,
        bound: &Term,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let Some(name) = bound.variable() else {
            return Ok(Route::no("a \"for all\"'s letter is no letter"));
        };
        let Some(fresh) = self.unheld(&[&self.to_term(scope), wanted]) else {
            return Ok(Route::no("no letter is left to generalise over"));
        };
        let mut put = IndexMap::new();
        put.insert(Symbol::of(name), fresh);
        let moved = wanted.substitute(&put);
        let shown = take!(self.own_rule(&moved, scope)?);
        let (said, want) = (self.rpn(&moved), self.rpn(wanted));
        let Some(across) = self.renaming_apart(&said, &want)? else {
            return Ok(Route::no("the \"for all\" does not rename back"));
        };
        let turned = pf!(self.b; t!(said, want, "wb"), scope, across, "a1i");
        Ok(Built(
            pf!(self.b; scope, said, want, shown, turned, "mpbid"),
        ))
    }

    /// ( scope -> ask ), or the deduction form a lemma states under its own
    /// letter, `( ( scope /\ x e. A ) -> ask' )`, from the item hypotheses
    /// `items` the record pairs it with, in the entry's order. `ask` is the
    /// lemma's hypothesis at the values it is applied at: an essential
    /// stated under `scope`, or an antecedent, which stands under it. A
    /// decline where the tables do not reach it.
    pub(in crate::metamath) fn asked_from_items(
        &mut self,
        ask: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        if let (Some("wi"), [under, wanted]) = (ask.label(), ask.children()) {
            if self.rpn(under) == *scope {
                return self.item_carried(wanted, items, scope);
            }
            // Under the lemma's own letter: ( ( scope /\ x e. A ) -> ... ).
            if let (Some("wa"), [outer, member]) = (under.label(), under.children()) {
                if self.rpn(outer) == *scope {
                    return self.item_under_letter(member, wanted, items, scope);
                }
            }
        }
        self.item_carried(ask, items, scope)
    }

    /// ( scope -> wanted ) from `items`: one as it stands, as the build
    /// spells it, or in a wider number system (`item_widened`); else as
    /// set.mm phrases it, by the lemma `rules::PHRASINGS` names, its other
    /// side from the items (`item_phrased`); else, for an "and", its parts
    /// from the items in turn (`rules::JOIN`).
    fn item_carried(
        &mut self,
        wanted: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        if let Some(p) = self.item_phrased(wanted, items, scope, &mut Vec::new())? {
            return Ok(Built(p));
        }
        self.items_as_they_stand(wanted, items, scope)
    }

    /// ( scope -> wanted ) from `items` without a phrasing: one as it stands,
    /// as the build spells it, or widened (`item_widened`); several, an "and"
    /// of them part by part (`parts_joined`). What a phrasing's other side is
    /// carried by, so that one phrasing is made and no more.
    fn items_as_they_stand(
        &mut self,
        wanted: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        // A phrasing's other side where the entry is `none`: by set.mm's
        // own rules alone (`own_rule`).
        if items.is_empty() {
            return self.own_rule(wanted, scope);
        }
        if let [one] = items {
            if let Built(p) =
                self.item_widened(wanted, &one.said, one.proof.clone(), scope)?
            {
                return Ok(Built(p));
            }
        }
        // A function's type read at a value, the value's place from the
        // entry's other items where the membership rule does not give it.
        for (i, item) in items.iter().enumerate() {
            let rest: Vec<&ItemFact> = items
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, other)| *other)
                .collect();
            if let Some(p) = self.item_valued(wanted, item, &rest, scope)? {
                return Ok(Built(p));
            }
            if let Some(p) = self.item_at_point(wanted, item, &rest, scope)? {
                return Ok(Built(p));
            }
        }
        self.parts_joined(wanted, items, scope)
    }

    /// ( scope -> ( F ` v ) e. S ) from the item's type `F : A --> B`, read
    /// at the value v (`ffvelcdmd`), v's place in A by the membership rule
    /// (`introduced_membership`) where `rest` is empty, else from `rest`, the
    /// entry's other items, by one phrasing or as they stand
    /// (`item_phrased`), and B carried up to S (`item_widened`). None where
    /// `wanted` is no value of the item's function, or v's place is not
    /// reached.
    fn item_valued(
        &mut self,
        wanted: &Term,
        item: &ItemFact,
        rest: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let said = self.to_term(&item.said);
        let (Some("wf"), [domain, codomain, f]) = (said.label(), said.children())
        else {
            return Ok(None);
        };
        let (Some("wcel"), [applied, _]) = (wanted.label(), wanted.children()) else {
            return Ok(None);
        };
        let (Some("cfv"), [at, g]) = (applied.label(), applied.children()) else {
            return Ok(None);
        };
        let (domain, codomain, f) = (self.rpn(domain), self.rpn(codomain), self.rpn(f));
        if self.rpn(g) != f {
            return Ok(None);
        }
        let at = self.rpn(at);
        let Some(within) = self.value_place(&at, &domain, rest, scope)? else {
            return Ok(None);
        };
        let read = self.b.ap(
            "ffvelcdmd",
            &binds! {"ph" => scope, "A" => &domain, "B" => &codomain, "F" => &f, "C" => &at},
            &[&item.proof, &within],
        );
        let value = t!(t!(at, f, "cfv"), codomain, "wcel");
        Ok(self.item_widened(wanted, &value, read, scope)?.built())
    }

    /// ( scope -> v e. D ), a value's place in a domain: by the membership
    /// rule; else by one phrasing from set.mm's own rules where `rest`, the
    /// entry's other items, is empty, and from `rest` by one phrasing or as
    /// they stand otherwise. None where it is not reached.
    fn value_place(
        &mut self,
        at: &Rpn,
        domain: &Rpn,
        rest: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let place = self.to_term(&t!(at, domain, "wcel"));
        if let Built(p) =
            self.introduced_membership(at, domain, scope, &Facts::new())?
        {
            return Ok(Some(p));
        }
        if rest.is_empty() {
            return self.item_phrased(&place, &[], scope, &mut Vec::new());
        }
        if let Some(p) = self.item_phrased(&place, rest, scope, &mut Vec::new())? {
            return Ok(Some(p));
        }
        Ok(self.items_as_they_stand(&place, rest, scope)?.built())
    }

    /// ( scope -> wanted ) from the item's "for all" over D read at one
    /// point v (`read_at_member`), as a function's type is read at a value
    /// (`item_valued`): `sum-single`'s H2, every t(x) ∈ ℝ for x in
    /// {a, …, a}, at x := a, v's place as `value_place` finds it, and the
    /// term carried on (`item_widened`). None where `wanted` is the body at
    /// no point.
    fn item_at_point(
        &mut self,
        wanted: &Term,
        item: &ItemFact,
        rest: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let said = self.to_term(&item.said);
        let (Some("wral"), [body, bound, domain]) = (said.label(), said.children())
        else {
            return Ok(None);
        };
        let (Some("wcel"), [term, _]) = (body.label(), body.children()) else {
            return Ok(None);
        };
        let (Some("wcel"), [asked, _]) = (wanted.label(), wanted.children()) else {
            return Ok(None);
        };
        let mark = t!(self.rpn(bound), "cv");
        let Some(point) = self.point_of(term, &mark, asked) else {
            return Ok(None);
        };
        let (point, domain) = (self.rpn(&point), self.rpn(domain));
        let Some(within) = self.value_place(&point, &domain, rest, scope)? else {
            return Ok(None);
        };
        let instance = self.rpn(&self.restated(body, &mark, &point));
        let line = Held {
            said: &item.said,
            proof: &item.proof,
        };
        let member = t!(point, domain, "wcel");
        let place = Held {
            said: &member,
            proof: &within,
        };
        let Some(read) =
            self.read_at_member(line, place, &instance, scope, &Facts::new())?
        else {
            return Ok(None);
        };
        Ok(self.item_widened(wanted, &instance, read, scope)?.built())
    }

    /// The term `target` holds where `pattern` holds the letter `mark`, the
    /// two alike elsewhere along the way: the point a "for all"'s body is
    /// read at. None where `pattern` holds no `mark` on a path `target`
    /// follows.
    fn point_of(&self, pattern: &Term, mark: &Rpn, target: &Term) -> Option<Term> {
        if self.rpn(pattern) == *mark {
            return Some(target.clone());
        }
        if pattern.label() != target.label()
            || pattern.children().len() != target.children().len()
        {
            return None;
        }
        pattern
            .children()
            .iter()
            .zip(target.children())
            .find_map(|(p, t)| self.point_of(p, mark, t))
    }

    /// ( scope -> wanted ) from `proof` of ( scope -> said ): the same, the
    /// same as the build spells it (`written_out_alike`), or a membership
    /// carried up into a wider number system one lemma a step
    /// (`carried_within`, `rules::WITHIN`). A decline otherwise.
    fn item_widened(
        &mut self,
        wanted: &Term,
        said: &Rpn,
        proof: Proof,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let want = self.rpn(wanted);
        if *said == want {
            return Ok(Built(proof));
        }
        let given = self.to_term(said);
        // Whatever the statement, a name a `let` gave is read as what it
        // names: w ∈ ℝ for ( x − c ) ∈ ℝ, 0 < w for 0 < ( x − c ). Its
        // equation is among the facts at the citation.
        let facts = self
            .item_facts
            .as_ref()
            .map_or_else(Facts::new, |i| i.at_citation.copy());
        if let Built(alike) = self.written_out_alike(&given, wanted, scope, &facts)? {
            return Ok(Built(pf!(self.b; scope, said, want, proof, alike, "mpbid")));
        }
        // The same claim over other bound letters: ∀x ∈ ℕ as ∀q ∈ ℕ
        // (`renamed_across`).
        if let Some(across) = self.renamed_across(said, proof.clone(), &want, scope)? {
            return Ok(Built(across));
        }
        // A part of it: the conjunct of an "and" the lemma asks, carried on
        // as any item hypothesis is.
        if let Some(parts) = self.conjunct_proofs(&given, &proof, scope) {
            for (part, part_proof) in parts {
                if let Built(p) = self.item_widened(wanted, &part, part_proof, scope)? {
                    return Ok(Built(p));
                }
            }
        }
        // Its sides turned: an equation, a disequation or a denied equation
        // (`turned_proof`).
        if let Some(back) = self.turned_proof(scope, &self.rpn(&given), proof.clone()) {
            let TurnedProof {
                claim: turned,
                proof: turned_proof,
            } = back;
            if turned == want {
                return Ok(Built(turned_proof));
            }
            let turned_term = self.to_term(&turned);
            if let Built(alike) =
                self.written_out_alike(&turned_term, wanted, scope, &facts)?
            {
                return Ok(Built(
                    pf!(self.b; scope, turned, want, turned_proof, alike, "mpbid"),
                ));
            }
        }
        let (Some("wcel"), [term, from]) = (given.label(), given.children()) else {
            return Ok(self.no("{} is not {}", &[said, &want]));
        };
        let (Some("wcel"), [at, to]) = (wanted.label(), wanted.children()) else {
            return Ok(self.no("{} is not {}", &[said, &want]));
        };
        let (term, at) = (self.rpn(term), self.rpn(at));
        // The two apart in a `let` and in the system both: w ∈ ℝ for
        // ( x − c ) ∈ ℂ. The `let` is read first, in the line's own system.
        let mut proof = proof;
        if term != at {
            let there = t!(at, self.rpn(from), "wcel");
            let there_term = self.to_term(&there);
            let alike =
                take!(self.written_out_alike(&given, &there_term, scope, &facts)?);
            proof = pf!(self.b; scope, said, there, proof, alike, "mpbid");
        }
        let term = at;
        if let Some(p) = self.matrices_widened(&term, from, to, proof.clone(), scope) {
            return Ok(Built(p));
        }
        let Some(from) = self.rpn(from).alone().map(str::to_string) else {
            return Ok(self.no("{} is not {}", &[said, &want]));
        };
        let to = self.rpn(to);
        self.carried_within(&term, &from, &to, proof, scope)
    }

    /// ( scope -> term e. to ) from `proof` of ( scope -> term e. from ),
    /// `from` the real matrices or vectors of a size and `to` the complex
    /// ones of it (`gmrcmapss`), by `sseldd`. None where they are not.
    fn matrices_widened(
        &mut self,
        term: &Rpn,
        from: &Term,
        to: &Term,
        proof: Proof,
        scope: &Rpn,
    ) -> Option<Proof> {
        let (small, big) = (self.rpn(from), self.rpn(to));
        if !tables::real_in_complex(&small, &big) {
            return None;
        }
        let indices = self.rpn(&from.children()[1]);
        let law = self.b.ap("gmrcmapss", &binds! {"A" => &indices}, &[]);
        let within = pf!(self.b; t!(&small, &big, "wss"), scope, law, "a1i");
        Some(pf!(self.b; scope, small, big, term, within, proof, "sseldd"))
    }

    /// ( scope -> wanted ) by the one lemma `rules::PHRASINGS` names for its
    /// shape, the lemma's other side carried from `items` (`item_carried`):
    /// n ∈ ℤ≥m from m ∈ ℤ, n ∈ ℤ and m ≤ n by `eluz2`. None where no row
    /// names the shape, its lemma does not take `wanted`, or it leaves a
    /// variable of the other side open.
    fn item_phrased(
        &mut self,
        wanted: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
        chain: &mut Vec<Rpn>,
    ) -> Checked<Option<Proof>> {
        // The rows for the shape in the table's order, the first whose other
        // side the entry's items reach: n ∈ ℤ≥1 by `eluz2` from n ∈ ℤ and
        // 1 ≤ n, or by `elnnuz` from n ∈ ℕ.
        chain.push(self.rpn(wanted));
        for row in self.phrasing_rows(wanted) {
            if let Some(p) = self.phrased_by(row, wanted, items, scope, chain)? {
                chain.pop();
                return Ok(Some(p));
            }
        }
        chain.pop();
        Ok(None)
    }

    /// `item_phrased` by one row of `rules::PHRASINGS`: the other side from
    /// the entry's items as they stand, or phrased again where it is no
    /// larger than `wanted` and not already on `chain`, the facts phrased
    /// on the way here, so that a chain ends.
    fn phrased_by(
        &mut self,
        row: &rules::Phrasing,
        wanted: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
        chain: &mut Vec<Rpn>,
    ) -> Checked<Option<Proof>> {
        let says = self.statement(row.lemma);
        let variables = names_of(&says);
        // A lemma ( P -> ( Q -> W ) ) is read as ( ( P /\ Q ) -> W ), by
        // `imp`: `hashvnfin` gives X ∈ Fin from X ∈ V, m ∈ ℕ₀ and |X| = m.
        let (side, other, iff, twice) = match (says.label(), says.children()) {
            (Some("wb"), [left, right]) if row.backwards => {
                (left.clone(), right.clone(), true, None)
            }
            (Some("wb"), [left, right]) => (right.clone(), left.clone(), true, None),
            (Some("wi"), [left, right]) if !row.backwards => {
                match (right.label(), right.children()) {
                    (Some("wi"), [first, last]) => (
                        last.clone(),
                        self.to_term(&t!(self.rpn(left), self.rpn(first), "wa")),
                        false,
                        Some((left.clone(), first.clone(), last.clone())),
                    ),
                    _ => (right.clone(), left.clone(), false, None),
                }
            }
            _ => return Ok(None),
        };
        let (side, other) = (&side, &other);
        let Some(mut binding) = fit(side, wanted, &Binding::new(), &variables) else {
            return Ok(None);
        };
        // A class the other side asks only to hold a set, the V of
        // `X ∈ V`, is the class of all sets, which the sethood rule gives.
        let names: Vec<Symbol> = other.names().iter().copied().collect();
        for v in names {
            if binding.contains_key(&v) || self.is_setvar(&self.float_of(v.as_str())) {
                continue;
            }
            if sethood_class_only(other, v) {
                binding.insert(v, self.to_term(&t!("cvv")));
            }
        }
        // A class letter still open is the entry's to fix: each conjunct of
        // the other side fitted to the entry's items in order, `hashvnfin`'s
        // N to the m of |X| = m.
        let conjuncts = conjuncts_of(other);
        for item in items {
            let said = self.to_term(&item.said);
            for part in &conjuncts {
                if let Some(more) = fit(part, &said, &binding, &variables) {
                    binding = more;
                    break;
                }
            }
        }
        // A letter the other side binds and the asked fact does not fix,
        // the x of `∃x x ∈ A` for `A ≠ ∅`, is one nothing holds; the
        // build's spelling renames it to the item's (`item_widened`).
        let open: Vec<Symbol> = other
            .names()
            .iter()
            .filter(|v| !binding.contains_key(*v))
            .copied()
            .collect();
        for v in open {
            if !self.is_setvar(&self.float_of(v.as_str())) {
                return Ok(None);
            }
            let mut seen: Vec<&Term> = vec![wanted];
            let held: Vec<Term> = binding.values().cloned().collect();
            seen.extend(held.iter());
            let Some(fresh) = self.unheld(&seen) else {
                return Ok(None);
            };
            binding.insert(v, fresh);
        }
        let other = other.substitute(&binding);
        let shown = match self.items_as_they_stand(&other, items, scope)? {
            Built(p) => p,
            Declined(_) => {
                let again = term_size(&other) <= term_size(wanted)
                    && !chain.contains(&self.rpn(&other));
                if !again {
                    return Ok(None);
                }
                let Some(p) = self.item_phrased(&other, items, scope, chain)? else {
                    return Ok(None);
                };
                p
            }
        };
        let mut law = self.b.ap(row.lemma, &self.spelt(&binding), &[]);
        if let Some((first, second, last)) = twice {
            let (first, second, last) = (
                self.rpn(&first.substitute(&binding)),
                self.rpn(&second.substitute(&binding)),
                self.rpn(&last.substitute(&binding)),
            );
            law = self.b.ap(
                "imp",
                &binds! {"ph" => &first, "ps" => &second, "ch" => &last},
                &[&law],
            );
        }
        let (want, other) = (self.rpn(wanted), self.rpn(&other));
        Ok(Some(match iff {
            true => {
                let (tie, join) = match row.backwards {
                    true => (t!(want, other, "wb"), "mpbird"),
                    false => (t!(other, want, "wb"), "mpbid"),
                };
                let tied = pf!(self.b; tie, scope, law, "a1i");
                match row.backwards {
                    true => pf!(self.b; scope, want, other, shown, tied, join),
                    false => pf!(self.b; scope, other, want, shown, tied, join),
                }
            }
            false => {
                let tied = pf!(self.b; t!(other, want, "wi"), scope, law, "a1i");
                pf!(self.b; scope, other, want, shown, tied, "mpd")
            }
        }))
    }

    /// ( scope -> wanted ) for an "and", joined by the lemma `rules::JOIN`
    /// names: each part from the next item where that item reaches it
    /// (`item_widened`), and otherwise a membership the page says once, by
    /// the membership rule from the letters alone (`introduced_membership`),
    /// as b + 1 ∈ ℤ of b + 1 ∈ ℤ≥a. Every item is taken, in order. A decline
    /// otherwise.
    fn parts_joined(
        &mut self,
        wanted: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let mut taken = Taken {
            at: 0,
            used: vec![false; items.len()],
        };
        let joined = take!(self.joined_in_order(wanted, items, &mut taken, scope)?);
        if taken.used.iter().any(|u| !u) {
            return Ok(Route::no("an item the entry names is left over"));
        }
        Ok(Built(joined))
    }

    /// `parts_joined` for one "and", the items taken in order from
    /// `taken`: each part from the item in hand, which may give several
    /// parts in a row where set.mm writes it as several facts, else the next
    /// item; a part that is itself an "and" no item gives whole, part by
    /// part the same way, as `hashvnfin`'s ( X ∈ V ∧ m ∈ ℕ₀ ); any other
    /// part no item gives, by `said_once_part`.
    fn joined_in_order(
        &mut self,
        wanted: &Term,
        items: &[&ItemFact],
        taken: &mut Taken,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let Some(label) = wanted.label() else {
            return Ok(Route::no("the ask is a letter"));
        };
        let Some(join) = lookup(rules::JOIN, label) else {
            return Ok(
                self.no("the item hypotheses do not reach {}", &[&self.rpn(wanted)])
            );
        };
        let parts = wanted.children().to_vec();
        let mut proofs = Vec::new();
        for part in &parts {
            let mut made = None;
            // The next item not yet taken first, then the one in hand: where
            // two items say one fact, a := n := 1, each gives its own part.
            let order: Vec<usize> = match taken.used.get(taken.at) {
                Some(true) => vec![taken.at + 1, taken.at],
                _ => vec![taken.at, taken.at + 1],
            };
            for i in order.into_iter().filter(|i| *i < items.len()) {
                let item = items[i];
                if let Built(p) =
                    self.item_widened(part, &item.said, item.proof.clone(), scope)?
                {
                    made = Some(p);
                    taken.used[i] = true;
                    taken.at = i;
                    break;
                }
            }
            let nested = part
                .label()
                .is_some_and(|l| lookup(rules::JOIN, l).is_some());
            match made {
                Some(p) => proofs.push(p),
                None if nested => {
                    proofs.push(take!(self.joined_in_order(part, items, taken, scope)?))
                }
                None => proofs.push(take!(self.said_once_part(part, scope)?)),
            }
        }
        let said: Vec<Rpn> = parts.iter().map(|p| self.rpn(p)).collect();
        Ok(Built(match (said.as_slice(), proofs.as_slice()) {
            ([a, b], [pa, pb]) => self.b.ap(
                join,
                &binds! {"ph" => scope, "ps" => a, "ch" => b},
                &[pa, pb],
            ),
            ([a, b, c], [pa, pb, pc]) => self.b.ap(
                join,
                &binds! {"ph" => scope, "ps" => a, "ch" => b, "th" => c},
                &[pa, pb, pc],
            ),
            _ => return Ok(Route::no("an \"and\" of more than three parts")),
        }))
    }

    /// Each conjunct of `said`, an "and" of two parts or three, with its
    /// proof from `proof` of ( scope -> said ) (`simpld`, `simprd`,
    /// `simp1d`, `simp2d`, `simp3d`); None where `said` is no "and".
    fn conjunct_proofs(
        &mut self,
        said: &Term,
        proof: &Proof,
        scope: &Rpn,
    ) -> Option<Vec<(Rpn, Proof)>> {
        let parts: Vec<Rpn> = said.children().iter().map(|c| self.rpn(c)).collect();
        let lemmas: &[&str] = match (said.label(), parts.len()) {
            (Some("wa"), 2) => &["simpld", "simprd"],
            (Some("w3a"), 3) => &["simp1d", "simp2d", "simp3d"],
            _ => return None,
        };
        let mut binds = binds! {"ph" => scope, "ps" => &parts[0], "ch" => &parts[1]};
        if let Some(third) = parts.get(2) {
            binds.insert("th".to_string(), third.clone());
        }
        Some(
            parts
                .iter()
                .zip(lemmas)
                .map(|(part, lemma)| (part.clone(), self.b.ap(lemma, &binds, &[proof])))
                .collect(),
        )
    }

    /// ( scope -> term ∈ system ) for a value ( F ` k ) of a function a `let`
    /// line types, B(k) of `let B : {0, …, d} → the n × n matrices over ℂ`:
    /// the scope's conjuncts, the `let` lines among them, held as facts
    /// (`know_conjuncts`), and the value by its type (`function_value`).
    /// None where the term is no value of a function the page names.
    fn value_by_let(
        &mut self,
        term: &Rpn,
        system: &Rpn,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let t = self.to_term(term);
        let (Some("cfv"), [_, function]) = (t.label(), t.children()) else {
            return Ok(None);
        };
        let function = self.rpn(function);
        if !self.names.values().any(|kernel| *kernel == function) {
            return Ok(None);
        }
        let facts = self.scope_facts(scope);
        self.function_value(term, system, scope, &facts)
    }

    /// The scope's conjuncts, the `let` lines among them, held as facts
    /// (`know_conjuncts`).
    pub(in crate::metamath) fn scope_facts(&mut self, scope: &Rpn) -> Facts {
        let facts = Facts::new();
        let whole = pf!(self.b; scope, "id");
        self.know_conjuncts(&facts, scope, &whole, scope);
        facts
    }

    /// ( scope -> part ) for a membership in a number system the page says
    /// once: the membership rule from the letters' introductions alone, no
    /// line in hand (`introduced_membership`); or for a class being a set,
    /// by the sethood rule: the sethood a `let` line gives (`sethoods`), or
    /// the lemma for the class's constructor (`made_a_set`). A decline for
    /// any other part.
    fn said_once_part(&mut self, part: &Term, scope: &Rpn) -> Checked<Route<Proof>> {
        let (Some("wcel"), [term, system]) = (part.label(), part.children()) else {
            return Ok(self.no("no item reaches {}", &[&self.rpn(part)]));
        };
        let (term, system) = (self.rpn(term), self.rpn(system));
        if system == t!("cvv") {
            let given = self.hypotheses_given.clone().unwrap_or_default();
            let at_citation = self.item_facts.as_ref().map(|i| i.at_citation.copy());
            let sethoods = at_citation.unwrap_or_default();
            if let Some(held) = self.held(&sethoods, &self.rpn(part), scope)? {
                return Ok(Built(held));
            }
            // A constructor's parts are sets as their own `let` lines say.
            return self.made_a_set(part, scope, &sethoods.with(&given));
        }
        // A matrix or a vector is in the set its `let` puts it in, said once
        // as a letter's number system is (`Shapes::letters`).
        let shaped = self
            .names
            .iter()
            .find(|(name, kernel)| {
                **kernel == term
                    && self.checked.shapes.letters.contains_key(name.as_str())
            })
            .map(|(name, _)| name.clone());
        // A real one is a complex one of its size (`matrices_widened`).
        if let Some(letter) = shaped {
            if let Some(own) = self.sets.get(&letter).map(|s| s.set.clone()) {
                let widens = tables::real_in_complex(&own, &system);
                if own == system || widens {
                    if let Some(p) = self.introduced_held(
                        &term,
                        &letter,
                        &own,
                        scope,
                        &Facts::new(),
                    )? {
                        if own == system {
                            return Ok(Built(p));
                        }
                        let (from, to) = (self.to_term(&own), self.to_term(&system));
                        if let Some(w) =
                            self.matrices_widened(&term, &from, &to, p, scope)
                        {
                            return Ok(Built(w));
                        }
                    }
                }
            }
        }
        // A matrix built from others, the identity with a column replaced,
        // is a real matrix as its parts are, read as the page writes it, and
        // so a complex one.
        if let Some(node) = self.page_node(&self.to_term(&term))? {
            if let Some(held) = self.real_matrix_held(&node, scope, &Facts::new())? {
                if held.space == system {
                    return Ok(Built(held.proof));
                }
                let (from, to) = (self.to_term(&held.space), self.to_term(&system));
                if let Some(w) =
                    self.matrices_widened(&term, &from, &to, held.proof, scope)
                {
                    return Ok(Built(w));
                }
            }
        }
        // A matrix built from others in a set of matrices is held by the
        // engine, as `membership` holds it: t·P − Q of P and Q, and a sum
        // of B(k), each by B's type in the scope.
        if self.holds_matrices(&system) && self.engine_takes(&term) {
            let facts = self.scope_facts(scope);
            return self.matrix_member(&term, &system, scope, &facts);
        }
        // A value of a function the page names, B(k) of B : {0, …, d} → the
        // n × n matrices over ℂ, by the function's type in the scope.
        if self.holds_matrices(&system) {
            if let Some(p) = self.value_by_let(&term, &system, scope)? {
                return Ok(Built(p));
            }
        }
        self.introduced_membership(&term, &system, scope, &Facts::new())
    }

    /// ( ( scope /\ x e. A ) -> wanted ) from the one item an entry names:
    /// a "for all" over A read under the lemma's letter x (`r19.21bi`), its
    /// own letter renamed to x first where it is another (`renaming`); or a
    /// function's type on A read at x (`ffvelcdmda`); and that carried on
    /// under the letter (`item_widened`).
    fn item_under_letter(
        &mut self,
        member: &Term,
        wanted: &Term,
        items: &[&ItemFact],
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let [item] = items else {
            return Ok(Route::no(
                "a hypothesis under the lemma's letter from several items",
            ));
        };
        let (Some("wcel"), [letter, over]) = (member.label(), member.children()) else {
            return Ok(Route::no("the lemma's context holds no membership"));
        };
        let (x, over) = (self.rpn(letter), self.rpn(over));
        let Some(setvar) = letter
            .children()
            .first()
            .filter(|_| letter.label() == Some("cv"))
            .map(|v| self.rpn(v))
        else {
            return Ok(Route::no("the lemma's context is over no letter"));
        };
        let inner = t!(scope, t!(x, over, "wcel"), "wa");
        let said = self.to_term(&item.said);
        let (read, proof) = match (said.label(), said.children()) {
            // A "for all" over the set, read at the letter.
            (Some("wral"), [body, bound, domain]) if self.rpn(domain) == over => {
                let (body, proof) = match self.rpn(bound) == setvar {
                    true => (self.rpn(body), item.proof.clone()),
                    false => {
                        let mark = t!(self.rpn(bound), "cv");
                        // A letter the line binds again inside, h of a
                        // derivative written out, is moved off first where it
                        // is the line's own or the lemma's: put there, the
                        // lemma's letter would be caught by it.
                        let mut body = body.clone();
                        for own in [bound, &self.to_term(&setvar)] {
                            let Some(own) = own.variable() else { continue };
                            if !binds_somewhere(&body, own) {
                                continue;
                            }
                            let Some(spare) = self.unheld(&[&said, wanted, &body])
                            else {
                                return Ok(Route::no("no letter left to move one off"));
                            };
                            body = bound_moved(&body, own, &spare);
                        }
                        let moved = self.rpn(&self.restated(&body, &mark, &x));
                        let renamed = t!(moved, setvar, over, "wral");
                        let renamed_term = self.to_term(&renamed);
                        let Route::Built(iff) =
                            self.rebound_proof(&said, &renamed_term)?
                        else {
                            return Ok(Route::no(
                                "the line's letter is not renamed to the lemma's",
                            ));
                        };
                        let tied = pf!(self.b; t!(item.said, renamed, "wb"), scope, iff, "a1i");
                        let carried = pf!(self.b; scope, item.said, renamed, item.proof, tied, "mpbid");
                        (moved, carried)
                    }
                };
                let read = self.b.ap(
                    "r19.21bi",
                    &binds! {"ph" => scope, "ps" => &body, "x" => &setvar, "A" => &over},
                    &[&proof],
                );
                (body, read)
            }
            // A "for all" over a set holding the lemma's: the letter put in
            // that set from the lemma's (`member_within`), then the "for
            // all" read there by one step (`read_at_member`, `rspcv`).
            (Some("wral"), [body, bound, domain]) => {
                let domain = self.rpn(domain);
                let member = t!(x, over, "wcel");
                let at_letter = pf!(self.b; scope, member, "simpr");
                let Built(within) = self.member_within(
                    &x,
                    &over,
                    &domain,
                    at_letter,
                    &inner,
                    &Facts::new(),
                )?
                else {
                    return Ok(self.no("{} is not inside {}", &[&over, &domain]));
                };
                let held = self.b.ap(
                    "adantr",
                    &binds! {"ph" => scope, "ps" => &item.said, "ch" => &member},
                    &[&item.proof],
                );
                let mark = t!(self.rpn(bound), "cv");
                let instance = self.rpn(&self.restated(body, &mark, &x));
                let inside = t!(x, domain, "wcel");
                let line = Held {
                    said: &item.said,
                    proof: &held,
                };
                let place = Held {
                    said: &inside,
                    proof: &within,
                };
                let Some(read) =
                    self.read_at_member(line, place, &instance, &inner, &Facts::new())?
                else {
                    return Ok(self.no("{} is not read at {}", &[&item.said, &x]));
                };
                (instance, read)
            }
            // A function's type on the set, read at the letter.
            (Some("wf"), [domain, codomain, f]) if self.rpn(domain) == over => {
                let (codomain, f) = (self.rpn(codomain), self.rpn(f));
                let read = self.b.ap(
                    "ffvelcdmda",
                    &binds! {"ph" => scope, "A" => &over, "B" => &codomain, "F" => &f, "C" => &x},
                    &[&item.proof],
                );
                (t!(t!(x, f, "cfv"), codomain, "wcel"), read)
            }
            // A function's type on a set holding the lemma's: the letter put
            // in the function's domain from the lemma's set first
            // (`member_within`), then the type read there (`ffvelcdmd`).
            (Some("wf"), [domain, codomain, f]) => {
                let (domain, codomain, f) =
                    (self.rpn(domain), self.rpn(codomain), self.rpn(f));
                let member = t!(x, over, "wcel");
                let at_letter = pf!(self.b; scope, member, "simpr");
                let Built(within) = self.member_within(
                    &x,
                    &over,
                    &domain,
                    at_letter,
                    &inner,
                    &Facts::new(),
                )?
                else {
                    return Ok(self.no("{} is not inside {}", &[&over, &domain]));
                };
                let typed = self.b.ap(
                    "adantr",
                    &binds! {"ph" => scope, "ps" => &item.said, "ch" => &member},
                    &[&item.proof],
                );
                let read = self.b.ap(
                    "ffvelcdmd",
                    &binds! {"ph" => &inner, "A" => &domain, "B" => &codomain, "F" => &f, "C" => &x},
                    &[&typed, &within],
                );
                (t!(t!(x, f, "cfv"), codomain, "wcel"), read)
            }
            _ => {
                return Ok(self.no(
                    "{} is no \"for all\" or function's type over {}",
                    &[&item.said, &over],
                ))
            }
        };
        self.item_widened(wanted, &read, proof, &inner)
    }
}

/// Where `parts_joined` is in an entry's items: the next it may take, and
/// each it has taken.
struct Taken {
    /// The item in hand, which may give the next part too.
    at: usize,
    /// One to an item, true once it gives a part.
    used: Vec<bool>,
}

/// Whether the class letter `v` stands in `term` only as the class of a
/// membership, `X ∈ v`, as `hashvnfin`'s V does.
fn sethood_class_only(term: &Term, v: Symbol) -> bool {
    let mut held = false;
    let mut elsewhere = false;
    sethood_places(term, v, &mut held, &mut elsewhere);
    held && !elsewhere
}

/// `sethood_class_only`'s walk: `held` where `v` is a membership's class,
/// `elsewhere` where it stands anywhere else.
fn sethood_places(term: &Term, v: Symbol, held: &mut bool, elsewhere: &mut bool) {
    if term.variable() == Some(v.as_str()) {
        *elsewhere = true;
        return;
    }
    if let (Some("wcel"), [x, set]) = (term.label(), term.children()) {
        if set.variable() == Some(v.as_str()) {
            *held = true;
            sethood_places(x, v, held, elsewhere);
            return;
        }
    }
    for child in term.children() {
        sethood_places(child, v, held, elsewhere);
    }
}

/// How many nodes a term has, which a chain of phrasings never lets grow.
fn term_size(term: &Term) -> usize {
    1 + term.children().iter().map(term_size).sum::<usize>()
}
