# What the checker records

`parley check` reads each theorem once and keeps what it read as a
`CheckedTheorem` (`src/checker/record.rs`). Both backends build from that
record and not from the page (`GOALS.md` decision 19). Where a backend needs
a fact about a term, that it is an integer or that a set is finite, it takes
the fact from the record or from the page's lines, never from a reading of its
own (decision 20). A fact the record lacks is added here, for both backends,
and not inferred inside one.

`parley check` and both builds start with one run of the checker
(`checker::front`). It reads the corpus, makes every check `parley check`
reports, and makes the record of every theorem, the library's item facts
and the records as the page is written out. `parley check` prints what it
reports; a build prints the same, then builds from the record. So every
reading a backend uses runs under `parley check`, and a build refuses
exactly what the check refuses.

A step's fact kept in a map is kept by the line of its justification: a
step's reason, or a calculation row's, a substitute row's or a requires
line's own. A list holds one entry for each step, in the proof's order.

A citation's lines are read as the page writes them, and the record keeps
the page's names: a value is `s`, not what `s` names. The defines a step
cites travel with its lines (`Parts::unfolds`), and a comparison reads one
out only where the two trees differ and the other asks for what it names
(`matching::Reading`). Each meeting places every define it read out
(`Meeting::unfolded`): which define, in which of the two trees, where in
it, and what it read as. A backend reads a define out at those places and
nowhere else on the citation's account.

A calculating method is the exception: `algebra`, `inequalities`,
`membership` and `inspection` calculate with a define's value, so they
read each define the step cites out at every application
(`Known::read_valued`): `d·|u|` of `let d = |C| + 1` is `(|C| + 1)·|u|`.
There is no second tree to compare. The record names the defines each
such reason was read with (`defines_read`), and a backend writes those
out at that step.

## The reading

- `page`: every formula on the page, read once, which both backends write
  from.
- `page_as_read`: every formula of the page as read, before the phrases it
  writes are written out. A backend takes a sentence's parts from it: an
  "and" a phrase's meaning writes, odd's `n ∈ ℤ and not (2 divides n)`, is
  one part of what the page says, as the checker counted it.
- `items`: every sentence of every item the corpus may cite, read once for
  the corpus and shared by every theorem's record.
- `commuting` (`LibraryReading`): for each phrase define with a `commutes`
  line, how its meaning met itself with the two slots swapped, each part
  that flips by its own notation's order and each equation turned round
  (`Meeting::flips`, `Meeting::turns`), read once for the corpus. Lean turns
  the phrase by it at what fills the slots; Metamath writes the phrase out
  and needs nothing more.
- `slot_sets` (`LibraryReading`): for each phrase define, the set each
  `for` condition puts a slot in, `h ∈ ℝ` or `n ∈ ℕ₀`, by the slot's
  letter, read from the define's one reading (`phrase_readings`). The
  record's groups leave out memberships of number systems, so Lean, which
  types an item's slot by its set, reads them here. A `where` or `for`
  part's `reals` is kept apart from `numbers` in the slot's kind
  (`Thing::Reals`), both of sort number.
- `symbol_recursions` (`LibraryReading`): for each define giving a symbol
  by recursion at file level, `f⁽⁰⁾ = f, f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′`, by the symbol's
  notation: the recursion, the set its index runs over, each rule's value,
  and the calls each rule makes below its head, read once against its
  definition record. Metamath builds the symbol's frecs function from it,
  and Lean its items module's function of pairs. Which phrase defines a
  backend writes out where they stand is the checker's to say
  (`written::define_phrase`).
- `outside`, `statement_definitions`: the definitions the theorem sees,
  written out, which the statement is read with. `statement_written` holds
  each formula of the page with the statement's term defines written out,
  as Lean states the statement.
- `blocks`, `places`, `defines`: the proof's structure, where each step and
  each define stands.
- `unstated_defines`: the header's defines of functions and recursions
  whose names the statement does not write, in a hypothesis, the
  conclusion, or a header define the statement writes. Lean, which states
  a header's function, opens these in the proof, as it opens a define
  below the conclusion (`opened_in_proof`). It counts functions of every
  arity.
- `sorts`: the sort of each name, as the theorem's one reading settles it.
- `problems`: what the checker reports. A backend builds a theorem only where
  this is empty.

## Citations

- `cited`, `cited_requires`: each step's and each requires line's citation,
  with the item, the group of its conclusions taken, and what each of its
  letters stands for. Both backends apply the item from this and do not match
  it again.
  Each concluded sentence also records, where the item's reading is an
  "and", which part of it met the claim's sentence (`Concluded::part`),
  counted from 0 left to right with every conjunction taken apart and a
  chain of equations read as its links (`citing::part_at`). Both backends
  take that part by this one count. For an obtain, the sentence it obtains
  from (`Cited::obtained`) is counted across the item's groups, as each
  concluded sentence is. Within a group, the reading whose hypotheses and
  claim meet as written is taken before one that meets them turned or with
  places swapped: "T ≠ R" from "R is between S and T" is between-apart's
  T ≠ R, and not its S ≠ R at S := T. `Cited::given` holds, for each
  concluded sentence, what the item's sentence gives at the citation's
  values, read the recorded way, whole: "0 − ε < x and x < 0 + ε" of
  abs-difference-lt at c := 0, δ := ε, though each part of the claim met
  one part of it. Lean writes the citation's part from it.
  A define that gives its name a function by its rule is also read at a
  point (`Way::AtAPoint`). A step citing `f′ is the function g on S with
  g(c) = e` may claim `f′(a) = e` with a put for c, the rule read at the
  point, where a line the step cites says a ∈ S: `f′(c) = the y ∈ ℝ such
  that f has derivative y at c` by `D4, from 4`. The point and that line are
  in the record (`Cited::concluded`). Metamath applies the function's value
  at a from the cited membership, and Lean closes the step by `rfl`.
- `Cited::supplied`: for each hypothesis of the group a citation takes, in
  the group's order, where the fact stands (`SuppliedBy`). It is one of: a
  line the citation names, or one of the step's requires lines above the
  citing line, a sentence or part of one, or what one implies (`Line`),
  a requires line read as a line the step cites is and named as `FirstAt`
  names it; the `let` or `obtain` line that introduces a
  letter, for a membership said once (`SaidOnce`); a membership said once
  of a term no `let` line writes, `k + 1 ∈ ℕ₀` of a k in ℕ₀, with the
  reason the said-once walk gives, and each part the walk takes from a
  line with where that part's membership stands, `a(n) ∈ ℝ` of
  `a(n) + 1 ∈ ℝ` through the type line `a : ℕ → ℝ` and n's `let`
  (`Walked`, `SaidOnceFact::stated`), and where the walk holds the term
  beside a cited equation, that equation and the other side's line,
  placed as `places_shown` places them (`SaidOnceFact::beside`); a
  membership a function's
  type, a subset or a "for all" line carries, each of the two on its line,
  `k ∈ {1, …, n}` from `{1, …, m} ⊆ {1, …, n}` and the `let` line saying
  `k ∈ {1, …, m}` (`Through`), and of a "for all" line how the fact met
  what it says there (`Meeting`), `0 ≠ 1 + u²` turned from `1 + u² ≠ 0`;
  the membership the claim's own "for all"
  gives its letter (`Bound`); an equation the same on both sides once
  identity elements are dropped (`Identity`); an "and" whose parts stand
  apart, each placed (`Parts`), with the part at the citation's values and,
  where a line writes it, how the part met what the line writes
  (`SuppliedPart`), which Lean turns the line by; a function's type where
  the citation's values give the function as a rule, `t : {1, …, n + 1} → ℝ` of
  b ↦ 1/2^(b!), with why the rule's term lies in the codomain at its
  letter, the letter put in the domain's system, or, over a set that is
  no range, in the system a line the step names says the set lies inside,
  with where that line stands (`within`), by the one membership
  rule (`Pointwise`, `membership::shown`); Metamath reads it, and Lean,
  whose types carry the fact, does not; a page function's type cited on a
  part of the domain the page gives it, `B : {1, …, p} → ℝ` of a
  `let B : ℕ → ℝ` or of a line the step reads saying it, with where that
  type stands and the domain narrowed by the row of `rules::RANGE_WITHIN`
  or `WITHIN` (`OnAPart`, `Narrowed`); a defined function's type on a set,
  said of its values there by a line, `for all i ∈ {1, …, m + 1}, q(i) ∈ ℝ`
  of `q : {1, …, m + 1} → ℝ` (`DefinedValues`), with where that line
  stands, which on the define's own domain the step accepts only with the
  define cited beside it (`check_defined_types`); Metamath reads both, and Lean, which proves the guard over the
  whole type, does not; a fact numerals alone settle in plain arithmetic,
  `0 < 1/3` (`Numerals`, `citing::numerals_hold`), which Metamath proves
  as it proves a step citing `real arithmetic`, and Lean by `norm_num`; an
  "or" by one of its sides, with which side and where that side stands
  (`Either`, `OrSide`), which Metamath widens by `orcd` or `olcd`, and
  Lean by `Or.inl` or `Or.inr`; or no line, for a fact the citation's
  values make true (`Unstated`). A "there is" no line states whole is
  supplied at the witnesses the citation gives its letters
  (`Supplied::witnesses`): each witness, its membership of the letter's
  domain as the line that states it writes it, and where that stands.
  Both backends read it: Lean gives each witness, its guard where Lean
  writes one from where the membership stands, and the body from the
  line the entry names, `⟨b, h⟩`; it looks for no witness in the line.
  Metamath proves every hypothesis from its entry, and an entry that does
  not give its hypothesis is a gap in the build, never a search.
  A membership a letter's introduction says once and a line the citation
  names gives as well is placed on the one standing first on the page:
  `N ∈ ℕ₀` on `let N ∈ ℕ₀` above a cited `N ∈ {0, …, N}`. A wider system
  counts as given, `x ∈ ℚ` by `let x ∈ ℤ`; a narrower one does not, and a
  bound a `let` implies, 1 ≤ k of `let k ∈ ℕ`, is not said once and stays
  on the line that is cited.
  A hypothesis the citation's values make true is still placed where a line
  states it. Lean names that line as the item's argument. Each entry also
  says where the item writes the hypothesis (`Supplied::at`): its
  hypothesis line and the sentence of that line, each counted from 0. A
  backend that states the item names its hypotheses by the same place, and
  finds each one's entry by it. Each entry also says how the line met the
  hypothesis at the citation's values (`Supplied::meeting`), with the two
  trees it met in (`met_trees`), which its places are counted in, as
  `Cited::meetings` says it for a conclusion: a listed set's members in
  another order, identity elements dropped, the sides turned. None where
  no line writes the fact; for a fact a line implies, how the implied fact
  met the hypothesis. Lean proves the hypothesis
  from the line by it. Where the line says a "for all" over a wider set
  than asked, the entry says over which set it is read
  (`Supplied::narrowed`). Metamath reads the line over that set there, and
  at the member otherwise. It proves an `Identity` from its meeting: the
  left side equal to itself, with the identity elements dropped. A
  hypothesis is looked for as the citation
  writes it, at the citation's values. Of the said-once memberships alike
  it, the one written the same is taken: `m + 1 ∈ ℕ₀`, not `1·(m + 1) ∈
  ℕ₀`. The comparison reads those two as one, but the second's reason is
  about another term.
- `Cited::kinds`: for each hypothesis of a cited item that names a thing
  of a kind the page never states, `let A be a set`, `let G be a group
  with …`, `let P be a point`, the line that introduces what stands for
  it: the last `let` in reach whose names hold it, or an `obtain` above.
  None where the value is no letter so introduced, ℕ or {1, …, m}, whose
  kind its shape gives. Metamath proves a point's membership of ℂ from
  its `let`, and any other kind from the value's shape, offered only what
  rests on the sorts and that line.
- `Cited::unfolded`: for each conclusion a citation reads backwards, what
  the right side of its `↔` asks at the citation's values (`Unfolded`), its
  parts joined by "and" in order. A "there is" whose letter the citation
  gives a witness is the witness, that it is in the letter's domain, and the
  parts of its body at it; any other part is a fact. Each fact carries where
  it stands, placed as a hypothesis is (`SuppliedBy`), and how the line met
  it (`Unfolded::Fact::meeting`): `|a(n)| < ε` on a line for `|a(n) − 0| <
  ε`. The right side is
  read at the citation's values as the page writes them, g of g(x) = f(x)
  for x ∈ L where the step names g, and each fact is sought among the
  step's lines as written, a define the step cites read out only where the
  fact and a line differ. For `def:set-builder
  u := L(k)` with P "there is a ∈ ℕ₀ with y = N(a)/10^a" and witness k:
  L(k) ∈ ℝ, unstated; then k, with k ∈ ℕ₀ by the `let` line, and L(k) =
  N(k)/10^k by line 8.1. Lean builds `.mpr ⟨…⟩` from it. How the right
  side was shown is one method both backends ask (`Cited::unfolding`): a
  "there is" a cited line states whole (`Stated`), one "there is" at its
  witness (`Witnessed`), or part by part (`Parts`). Metamath shows each
  part from its record, a fact at the lemma's place in the letters the
  lemma took from the line, a "there is" at its recorded witness, and puts
  them together in the lemma's grouping of "and"s.
- `Cited::item_letters`: for each letter of a cited item the binding fills,
  the Parley number system the item takes it in, by its own hypothesis
  `x ∈ S`, and the narrowest the page says its value is in once
  (`citing::within`). For `mun:abs-nonneg x := C` with C real: x in ℂ, from
  ℝ. A letter that stands for a set, given a number system as its value,
  `X := ℕ` or `D := ℝ`, records that system as the set it is
  (`ItemLetter::value_set`).
- `Cited::facings`: for each conclusion a citation takes, whether the item's
  equation, read at the citation's values, meets the claim's equation
  straight or turned round. Both backends read it; Metamath turns the
  reading by the equation's own lemma before carrying it.
- `Cited::meetings`: for each conclusion a citation takes, how the item's
  sentence, read at the citation's values, met the claim's
  (`Known::alike_how`). That covers the identity elements dropped on the
  way (x − 0 read as x), and each notation that stands in no order whose
  parts were taken in the other order (`Meeting::flips`). Where the claim is
  one part of the item's "and" (`Concluded::part`, `within`), it is how that
  part met it. Lean rewrites by those identities (`sub_zero`, `zero_add`,
  …) where it converts a power at the step, and turns each flip by an exact
  instance of the notation's swap lemma, `dist_comm C A`. Every conclusion
  has one. Where the two meet only once a define the citation cites is read
  out, the meeting places it (`Meeting::unfolded`), with the two trees it
  met in (`Cited::met_trees`). A letter met first as a
  rule standing alone, function-into's f at x ↦ f(x), and again as the
  define g whose rule that is, is bound to g, which has a domain the rule
  alone does not.
- `Cited::within`: for each conclusion a citation takes, where the claim's
  sentence is one part of what the item's part gives read at the values, a
  property applied taken as its body, which part of that "and". `P(u)` at
  P := S ↦ N ∈ S and for all p ∈ S, p ≤ N gives "for all p ∈ T, p ≤ N" as
  part 1. Lean projects to it.
- `Cited::counted_as`: each set a citation's item counts at its values, in
  its standard spelling, that the page counts written otherwise, with the
  page's spelling (`CountedAs`): `{x ∈ X : 0 < x}` of the claim's or a
  supplying line's `{b ∈ X : b > 0}`, one set to the checker. The item
  counts in what it gives (`Cited::given`) and in its hypotheses at the
  values. The theorem's finite sets are kept as the page writes them
  (`said_finite`, `finite_at`), so Lean finds why the item's set is finite
  by the page's spelling, and writes its count `ncard`.
- `Cited::firsts`: for each reading in `Cited::concluded`, by its place
  there, each part of what the reading asks first (`First`): the part as
  the item writes it at the citation's values (`asked`), where it stands,
  found as a hypothesis the citation needs is (`by`), the cited line or
  the sentence of one, a requires line, the `let` line that says a
  membership once, or `Unstated`; and how the line met it (`meeting`), with
  the two trees it met in (`met_trees`), which its places are counted in, as
  `Cited::meetings` keeps it for a conclusion. Metamath proves the
  reading's premise from these parts, joined in order, one side of an
  "or" where the premise is one, and gives it to the lemma; Lean gives
  each to `.mp`, and to `.mpr` for the witnesses' facts. Where the line meets the fact only with a define the citation
  cites read out, `i ∈ S` for `i ∈ {i ∈ … : …}`, the meeting places it
  (`Meeting::unfolded`), and Metamath fits the definition to the line read
  out at those places. A hypothesis whose two sides are one once a define
  is read out, `s = (|BC| + |AC| + |AB|)/2` of s := (|BC| + |CA| + |AB|)/2,
  is an identity (`SuppliedBy::Identity`) whose meeting places the
  read-out.
- `FirstAt`: where a fact stands in a line. The line is named as the page
  cites it, by its number or label; a requires line, which the page cites
  by neither, is named by the page line it is on, `requires@409`
  (`requires_label`), and each backend keeps a step's requires lines under
  that name. Its sentence is counted by its
  place among the sentences the line writes, from 0. Past those come the
  line's "for all" sentences read at a block's letter, in order. Its part is
  counted among the sentence's parts joined by "and". Where the line implies
  the fact rather than writing it, `implied` names the rule
  (`citing::Implication`). The rules are a range's bound, `k ≤ n` of
  `k ∈ {1, …, n}`; a range's number system, `k ∈ ℕ` of `k ∈ {1, …, n}`,
  ℕ₀ from 0 and ℤ from anywhere, and every system holding it
  (`RangeSystem`); what ℕ or ℕ₀ says of a term, `n > 0` of `n ∈ ℕ`; a subset
  written as a power-set membership; that a triangle's points are apart,
  P ≠ Q of `P, Q, R form a triangle` (`TriangleApart`, with which pair); and
  the others `implied_by` gives.
- `exhibited`: for each `exhibit` step, the values of each "there is" it
  shows, and where each fact it asks of them stands, placed as a citation's
  hypotheses are (`Exhibit::shown`). Both backends read the values; Lean
  also reads where the facts stand.
- `obtained_parts`: how each obtain step's sentences after its memberships
  are the parts of the "there is" it obtains from, and how each pair meets
  (`ObtainedPart`). Lean restates a part the checker met otherwise than as
  written. Each pairing carries the body's part as the checker read it
  (`owed_written`), since the checker counts parts as the page writes them.
  It also carries the claim's part as the checker met it (`claimed`), which
  the identity-drop reading places its drops in.
  Each pairing also keeps where the two stand: the claim's part in its
  sentence (`part_at`) and the body's part in the "there is" (`owed_at`),
  down each "there is" and the sides of each "and". A place the meeting
  records in a part is that part's place followed by it, so a backend turns
  an equation where the record met it turned. `obtained_existence` holds
  the "there is" itself, at the step's values: "there is n ∈ ℤ with
  n·2 = a".
- `obtained_from`: for each obtain from a line, where on it the "there is"
  stands (`FirstAt`): the line's one "there is" among what it says, a
  sentence, a part of one or a "for all" read at a block's letter; or the
  line's one sentence where it says it another way, "there is a ∈ A" with
  no body. Both backends obtain from it.
- `instantiated`: for each instantiation, a step's, a calculation row's or a
  requires line's, five facts (`Instantiated`). The first is the sentence
  of the line instantiated (`FirstAt`). The second is each condition taken
  off on the way to the claim, with where the line that meets it stands
  and how what that line writes met it (`Condition`): `0 ≠ b` meets `b ≠ 0`
  turned, and Lean turns the line. The third is how what is left meets the
  claim (`meeting`), with the two trees it is a meeting of, which its places
  are counted in (`met_trees`): what is left of the instance first, and the
  claim second. The checker reads a define read out in that meeting at a
  binder's letter from those trees, when it places the argument's domain
  (`bound_read_outs`). The fourth
  is each value the step puts in a domain, with where its membership stands
  (`Guard`): f(a) ∈ {2, …, p − 2} of `a := f(a)`, by line 5.13 read at the
  block's a. Lean instantiates that sentence, passes each guard and
  condition from the line that states it, and closes the step by that
  meeting. The fifth is the letter of the line the values leave open that
  the step reads at its claim's own letter, with that letter (`AtClaim`),
  where there is one: m of "for all N ∈ ℕ, for all m ∈ {2, …, N}, …" at
  N := n in a claim "for all m ∈ {2, …, n}". Both backends give the letter
  that value at the member.
- `restated`: for each `restate` step whose claim is one sentence, and each
  requires line reasoned from lines alone, by the line of the
  justification, how the lines it names give its fact (`Restated`):
  - `Stated`: a line states it, a sentence, a part of one, a "for all"
    read at a block's letter or what a line implies; `k ≥ 1: from K` finds
    `K` saying `k ∈ ℕ`. With how the line meets the fact as the requires
    line writes it, a define the lines cite read out where the two differ:
    turned round, with identity elements dropped, or with a define read
    (`meeting`); `a + 1 ≠ 0: from D1, 1` meets line 1's `0 ≠ e` turned, e
    read as a + 1.
  - `UnderClaim`: a requires line of the claim's own "for all" letter that
    a line states under the claim's "for all", or as a part of its own "for
    all"'s body (`part`).
  - `Narrowed`: a requires line saying "for all" over a set inside the one
    a line says it over, with the two sets.
  - `Lines`: what the lines give together (`SuppliedBy`), a function's
    value in its codomain from its type and its argument's membership
    (`Through`), or a membership said once.

  Lean proves `Stated` and `UnderClaim` from that line, `s5_9 a hK8`,
  adding `.symm` or `simpa only` by the meeting, and `(s4 x).1` for a part;
  the Metamath writer reads all four.
- `restated_sentences`: for each `restate` step whose claim is several
  sentences, by the line of its justification, how the lines it names give
  each sentence, in order, as `Stated` says it. None for a sentence no line
  states. Lean proves each sentence from its entry, as it does a step of one
  sentence.
- `link_places`: for each link of a calculation that cites a line, where in
  the line the link stands (`FirstAt`), by the link's line. A link read off
  a chain, `a = c` of `a = b = c`, stands at the chain's sentence, with the
  pair as `written`.
- `link_facings`: for each link of a calculation that cites a line, which
  way it, an equation or a congruence of one modulus, faces what the line
  says, `Straight` or `Turned`, compared as a
  citation's facing is (`citations::facing_of`), by the link's line. Lean
  uses the line as it stands or turned round, `linear_combination line` or
  `-line`, `exact` or `.symm`. `None` says the line gives no equation or no
  side meets; the entry is left out only for a link that is not placed. A
  chain going down is built going up (`Chain::falls`), so a writer that
  builds it rising reads the facing of the link it builds the other way
  round.
- `link_meetings`: for each link of a calculation that cites a line, how
  the line meets the link where not as written (`Known::alike_how`), turned
  or with its identity elements dropped. Both are compared as the page
  writes them, so a define the step cites is read into neither. Lean proves
  the link through it, `simpa only [mul_one] using …`.
- `substituted`: for each `substitute` step and calculation row that
  writes no rows, how its substitution makes the claim (`Substituted`), by
  its line. It holds the equation as the page writes it, and where the line
  it is taken from says it (`FirstAt`), or nothing for a written equation
  from a define or arithmetic. It holds what the equation is put into: a
  fact of the line the step names (`FirstAt`), or a side of the claim
  `t = t′`. And it holds where it is put: which way round, and each place
  by its path in the trees as the page writes them. Lean writes what the
  equation is put into with those places as one letter, and closes the
  step by `Eq.subst` along it. Where the putting meets the claim only as
  `Known::alike_how` meets the two, with identity elements the claim drops
  (`1·x` written `x`), the claim written turned round (`c ≡ b` of `b ≡ c`),
  or a listed set's members in another order, it holds how (`meeting`), the
  equation put at every place its side stands. Of an equation a line gives,
  it holds which way the line writes it beside the step's (`line_facing`).
  Where writing the theorem's outside defines out makes the line the claim,
  it holds no place. A calculation row's or substitute row's reason is read
  with its step's requires lines. Every `substitute` step is recorded;
  where an equation's place in the line it is taken from stands in no
  sentence or part, `from` is empty and `equation` is the fact. Whether the
  putting makes the claim or the claim's other form (`rules::OTHER_FORMS`)
  is `made_other_form`; a backend carries the other form back to the claim.
  What it is put into may be something the line says that no sentence or
  part of it states, a part of a "for all" read at a block's letter or a
  set's members (`SubstitutedInto::Unplaced`); `start` is what it says, and
  Lean writes no putting into it.
  Of an equation a define gives, it holds which way the step writes it beside the
  define's own (`define_facing`), and Lean turns the define's hypothesis by
  it. A place the line writes with a notation's parts in another order than
  the equation's side, |BA| for |AB|, is still a place, and each such flip
  is kept (`place_flips`). So is each flip between the step's equation and
  the line it is taken from, `|AC| = 4` of a line `|CA| = 4`
  (`equation_flips`). Lean turns the line, or the equation, by the
  notation's swap lemmas before putting it in.
- `substituted_rows`: for each row of a `substitute` step after the first,
  how its change, which its reason proves, goes into the row above
  (`SubstitutedInto::RowAbove`), by the line of the row's reason; places as
  in `substituted`. It is kept apart from `substituted`, which has under
  that line how the reason itself makes the change.
- `substituted_sentences`: of a substitution into a line's sentences
  together whose claim has as many sentences, each claim sentence as made
  from the line's sentence in its place, by the justification's line and
  the sentence's place. A backend that names the sentences apart puts the
  equation into each.
- `define_links`: for each calculation row citing a define, and each step
  whose reason is defines it names, how the two sides of its equation meet,
  each define it cites read out where the two differ and the meeting saying
  where (`Meeting::unfolded`), or that they do not meet and arithmetic is
  left (`None`). A transitivity chain's link citing a define carries the
  same meeting as `ChainLink::define_met`. Metamath reads the define out at
  the meeting's places and nowhere else. A claim "for all x ∈ S, A = B" is
  read at its body.
  Lean closes it by `simp only [hD]`, which puts in every read-out, adding
  `push_cast; norm_num` where that meeting asks more than the read-outs,
  arithmetic is left, or Lean's casts ask more.
- `define_cases`: for each step citing a define by cases whose value it
  claims in one case, the conditions it passes to reach that case, in the
  define's order. A step citing a define by recursion has an entry too, for
  the case its rule by cases takes, and so does a calculation link citing a
  define by cases, by the link's line, and so does a `substitute` step, or a
  requires line whose reason is one, that takes its equation from a define by
  cases. `turned` says the define's name is on the claim's right side. Each condition holds, for the case it gives, or fails,
  for the cases after it, with where a line the step cites says so
  (`FirstAt`). With it, how that line's part as the page writes it meets
  the condition, the step's defines read out where the two differ
  (`PassedCondition::meeting`): `0 = b(k)` meets `b(k) = 0`
  turned, and a failing condition's denial `0 ≠ b(k)` meets it turned
  inside the "not". Metamath turns the line there before reading the case,
  and reads a define out at the meeting's places.
  It also records how the case's value meets the claim's other
  side. The check that the step's claim is the define's value reads the
  step the same way (`value_given`). Lean puts each condition by
  `if_pos h` or `if_neg h`, h that line.
- `cases_from`: for each `cases` step, by its line, each line it splits
  and how the cases' assumptions joined by "or" meet it. Under several
  lines, `met` holds, by the assumption's line, how a case's assumption
  that is not spelt as the side it takes meets that side: `1 = x` where
  the first case taking the side wrote `x = 1`. Each backend carries the
  case from the side as they met.
- `value_meetings`: for each step whose equation is a define's value, a
  step citing the define or a `substitute` from it, how the value at the
  side the define names meets the other side, the step's defines read out
  where the two differ (`value_met`, `recursion_taken`). Metamath reads a
  define out at the meeting's places. A recursion's value is met with its
  names kept, as the checker met it.
- `define_sides`: of each step citing a define of a name, a function or a
  recursion whose claim is one equation, which side has the define at its
  head (`DefineSide`): left, right, or inside a side, as `p` in
  `∫(0 to 1) p(t) dt`. The Metamath writer reads the equation by that side,
  and an inside define where it stands.
- `define_facings`: of each calculation link citing a define of a name, and
  each step citing one, which way it faces the define's equation, by the
  link's line or the step's line. A transitivity chain's link carries the
  same fact as `ChainLink::define_facing`, for every define it cites. For a
  define of a name it is the link met with the define's equation. For a
  define of a function it is the link's meeting with the define read out
  (`ChainLink::define_met`): straight where the meeting read out the link's
  left side whole, turned where it read out its right. For a calculation
  link or a step, a define of a function or a recursion says no one
  equation and has none.
- `recursion_steps`: of each step citing a define by recursion, by the
  step's line, the value it takes (`RecursionStep`). That is the function,
  its arguments as the claim writes them, and the rule that gives the
  value, by its place among the define's rules. It also holds each index,
  and each parameter over ℕ or ℕ₀, that the rule's head binds a letter at,
  with the value the claim gives it and what puts that in the domain. And
  it holds each call the rule makes, with where the call is below the head
  (`CallBelow`). Metamath takes the value by `frr2` at that rule. Lean
  takes the rule's equation at those values. A step citing a rule of a
  symbol given by recursion is recorded the same way, with the symbol's
  side of the claim in `define_sides`; a step that cites a symbol's rule
  at an index or binding the checker cannot place is a problem.
- `recursion_calls`: of each define by recursion, by its label, each rule's
  calls of the functions the define gives, in the order written, and the
  index at which each is below its rule's head (`formulas::recursion_calls`):
  C(n, k + 1) in the rule for C(n + 1, k + 1) is below at n, and A(m + 1, n)
  in the rule for A(m + 1, n + 1) is below at n. Lean proves each call below
  where it builds a recursion a proof lets.
- `substitute_ends`: of each `substitute` step with rows, where the first
  row stands in the line it cites and how it met that line (`first_met`),
  and how the last row meets the claim, with whether it meets it as the
  claim's other form. Where the first row met its line turned, Lean starts
  the rows from the line turned.
- `domains_read`: for each reason, by the line it is on, each application
  of a function a define in scope gives, or of a map the page writes,
  `(n ∈ ℕ ↦ s(n))(j)`, a define of two giving an entry for each argument,
  with what says its argument is in
  the domain (`AppliedDomain`, `DomainSaid`). A reason is a step, a requires
  line, a calculation or substitute row's reason, or a `let`'s reason. A
  hypothesis is one too, by its line, for what the build reads with its
  names before any step. The applications are those in its claim and the
  lines it cites, and those its citation reads out to meet the item
  (`Meeting::unfolded`, in each conclusion, supplied hypothesis and first
  part). They are every application in its claim; each map the item's
  statements apply at the citation's values, and each rule the citation
  gives a function letter, read at the letter the item's binder runs over
  the rule's domain; and, of an obtain, what it reads out of the "there
  is" it obtains from. And, in a reason read with defines written out
  (`defines_read`), each application in such a define's value at its
  argument: g(x) in F(x) = f(x) + g(x). And, of a substitution that puts a
  map in for a function and reads it, the map at each point it is put at: x
  of x + 1 for f(x), with f = the map sending t ∈ D to t + 1. Each entry names what it applies
  (`Applies`): a function or recursion a define gives, by the define's
  label, or a map, the page's own or one a define's name stands for.
  What says the argument is in the domain:
  - a line the step cites, or one of its requires lines (`Line`);
  - the `let` introducing it (`Introduced`), also where a line the step
    cites gives the same membership and the `let` stands first on the page;
  - a binder's member: a "for all", a "there is", or a sum or product over
    a set runs it over the set it writes, a map over the set it is given on, as a
    sequence's limit or a series over ℕ or ℕ₀, with the binder's set
    (`Member`), an entry for each set where several binders give it;
  - the line or `let` saying the argument is in the domain with points
    taken out, x ∈ V ∖ {v(0)} (`TakenFrom`);
  - a sum's range (`SumRange`);
  - where the domain is a range of integers, two bounds that memberships
    imply, k − 1 in {0, …, b} for the k of Σ(k = 0 + 1 to b + 1)
    (`Between`, each bound a `MemberBound` with its membership);
  - the type of the function whose value the argument is, r(y) in {1, …, n}
    for `r : {0, …, m} → {1, …, n}`, with what places y in turn (`Valued`);
  - the membership rule (`Shown`);
  - the membership rule applied to the argument with its define written
    out, each line it names with where the step supplies it
    (`ShownReadOut`);
  - what supplies a cited item's hypothesis, a cited "for all" read at the
    step's letter (`Supplied`).

  Each entry keeps the letters its argument holds that a binder around it
  binds, with their sets (`binders`). A define reached through a map
  applied, D of (z ↦ D(z))(r(y)), is recorded at the map's argument, r(y).
  An application a meeting reads out that none of these places is a
  problem of the step, which the checker reports, so no backend meets it.
  Lean puts the define's equation in at each argument; Metamath proves the
  membership from the entry.
- `functions_put`: for each substitution that puts another function for f,
  by the line it is on: each application of f in what it is put into, with
  what says the argument is in f's domain, D of `let f : D → ℝ`, or `the
  domain of f` where no line types f, as none does f′; an entry as
  `domains_read` has them. A letter run over
  `the domain of f` is placed by that set. A Lean function is
  defined off D too, so f = g gives f(c) = g(c) there only by c ∈ D. For
  Metamath the two are one function, and it reads none of these. An
  application placed only by the other function's domain, as equal functions
  have one domain, is left out. One that nothing places is a problem of the
  step, which the checker reports.
- `conclusion_domains`: the conclusion's applications, which the last step
  carried to the statement as set.mm writes it reads, each placed from what
  the proof holds at its outermost level, with the last step's reason line,
  where Metamath reads them. One at a letter the conclusion binds, R(K + j)
  under "for all j ∈ ℕ₀", is among them, placed by a line's own "for all"
  read at the letter (`Through`, its member `Bound`) where the page has one.
- `function_types`: for each reason, by its line, the function types it
  has in reach, as the page writes them: those the `let` and `obtain` lines
  in scope give, and those the lines it names write. Metamath takes a
  function's type from these to prove its value.
- `links`: for each `transitivity` step, by the line of its justification,
  its chain (`Chain`): each link (`ChainLink`), with the relation the cited
  line gives, where it stands (`OrderFact`: a sentence or part of the line,
  or the equation of a define the step cites), and whether the chain reads
  it from its right side, `b = a` as `a = b`, `b > a` as `a < b`; whether
  the claim writes the chain the other way round, `c = a` of `a = b = c`;
  and whether the links meet each other and the claim as the page writes
  them, not only with identity elements dropped (`as_written`); whether
  the chain goes down as cited, an order link `≥` or `>` as the chain reads
  it (`falls`), so that a writer building orders low side first folds it
  from the last link; how each link meets the one before it
  (`ChainLink::joint`), a middle term written two ways, `|AB|` and `|BA|`,
  meeting by a flip; and how the chain's ends meet the claim's (`ends`).
  Metamath reads the relations, the facings, the joints and the ends;
  Lean composes the chain from the links, or adds
  them by `linarith only` where they meet only with identities dropped.
- `orders`: for each `inequalities` step, each requires line whose reason
  is `inequalities`, and each requires line naming one manipulation, by the
  line of its justification, what each part of each sentence of its claim
  rests on (`OrderPart`). For a plain step it is the facts of the
  combination the checker decided it by (`inequalities::combined`), then
  the equation of each define the step cites, which it reads written out.
  Each fact is placed as `FirstAt` (a sentence, a part, or what one
  implies, `k ≥ 1` of `k ∈ ℕ`), in a line the step cites or a requires
  line above, as a define's kind, or as what the member a claim said of every member is read at
  implies, `i ≥ 1` of `i ∈ ℕ` (`OrderFact::Member`), with the fact as the
  page writes it. The record also holds the disequalities the combination takes
  both ways, and for a `≠` claim the fact that says it. A step with rows
  adds the line its first row writes out, and records which way a final
  `weakening` to `≠` runs. For a plain step's part, the record also holds
  how its facts and the part denied contradict, each fact at its multiple,
  the part denied taken once (`OrderPart::combination`, `Weighed`). That is
  one sum, or a disequality taken both ways with a combination for each
  reading. The disequality is a cited one, or the claim denied where the
  claim is an equation. Lean proves each part by `linarith only` over
  those facts, and the Metamath writer writes that combination. A step
  with rows, and a requires line naming one manipulation, records none:
  each row names how it is made.
- `antisymmetric`: for each `antisymmetry` step, the line that says the
  claim's left side is at most its right, and the line that says the
  converse. Lean writes `le_antisymm` of the two.
- `joined`: for each `join` step, and each `restate` step whose claim has
  several sentences, by the line of its justification, where each part of
  each sentence of its claim stands among the lines it cites (`FirstAt`),
  as `check_joins` matches them; a part said with a define's name the step
  cites, where the line states it with the name written out.
  `joined_claim` holds each part as the claim writes it, a phrase whose
  meaning is an "and", `a is odd`, being one part; `joined_wholes` holds
  each run of parts one line states whole, which the page joins as it
  stands. `joined_finite` holds, for each part, the sets it vouches for
  itself by a count at least 1, which Lean's line for that part counts in
  ℕ. Each part also keeps how its line met it (`JoinedPart::meeting`),
  and each whole run how its line met the run (`JoinedWhole::meeting`), the
  run placed through a define read out where `join_places` reads one. Lean
  puts the lines together, `⟨s3_5, s3_8⟩`.

## Blocks

- `blocks`: each block's owner, its steps, and what each part owes (`Owed`):
  the claim, what the last step ends on as the checks compare it (`ends`),
  and the same as the page writes it, the block's `let` and `assume` lines
  taken off (`written`). Metamath reads `ends`; Lean closes each part on
  `written`.
- `ends_met`: how each step that ends a block or the proof meets what it
  owes (`matching::Meeting`). The step may be turned round, have parts in
  another order or identity elements dropped, have bound letters renamed,
  or be respelled. Each equation taken the other way round keeps its place
  in what is owed (`Meeting::turns`), `[0]` of the `k = 1` in "k = 1 or
  k = n! + k" met with "1 = k or k = n! + k", and a backend turns it
  there. Lean closes the block by the one tactic that meeting gives.
  Under a `suffices` line the theorem's block ends on the goal, and the
  step ending the proof is the line's justification, claiming the
  conclusion.
- `opener_met`: how each opener that stands for part of its block's claim
  meets that part, by the opener's line (`formulas::opener_meetings`): a
  `proof` block's `assume` line, as the page writes it, with what the claim
  supposes there, and a case that says it is the claim with the claim.
  `0 ≠ b` assumed where the claim supposes `b ≠ 0` is met turned, and
  Metamath carries the claim's supposition to the block's by that meeting
  before giving the block's proof back under it.
- `ends_written_out`: for a theorem whose statement writes a define out,
  how the step ending the proof meets the conclusion as set.mm states it,
  with the defines written out (`sorts::statement_definitions`). It is
  keyed by the line of the step's justification: one meeting for each part
  of its "and", each define read out where the two differ. Metamath carries
  the last step to its statement by it. Lean states the conclusion with the
  defines' names, and reads `ends_met`.
- `supposed`: how each contradiction's supposition stands to what it shows,
  by the line of the `suppose`: the claim negated, or the thing the claim
  negates, with what it is set against as written, and how the two meet.
  Lean opens the block by `by_contra` or by `intro` from it, turned where
  they meet turned.
- `contradicted`: for each step written `contradicting N` that ends a block
  or a case, where in line N the thing the step opposes stands (`FirstAt`).
  It also gives which of the two says the other negated, and how they meet.
  Lean closes the block on the pair.
- `rests_on`: what each step, the block each step opens, and each requires
  line or reason of a chain line or row may rest on (`RestsOn`, `Resting`):
  the lines a reason cites, the line it contradicts, its requires lines and
  those above, the defines it reads them with, and for a block its own
  steps, openers, assumptions, inner defines and what its joins and closing
  contradiction cite (`ELABORATION.md`, the proof rules). Beside each step
  it lists what the step may rest on without naming it (`unnamed`): the
  line letting a letter whose membership the page says once, a line in
  scope saying a term the step writes, or a line it names writes, other
  than a letter, is in ℤ, ℕ or ℕ₀, its defined names read out,
  `assume |x| ∈ ℤ` for a step writing |x| or naming a line that does,
  the line giving a function's type or a point, and a line in scope that a bound or
  a finite set the record gives the step is said by, or a define read for
  one (`LEAN.md`). It lists the theorem's sorts too (`sorts`): the lines
  letting a set, a point, a function, a group or a graph.
  Metamath checks each proof against the lines and the sorts, with its own
  finer origins for memberships said once (R1, R2); Lean checks each step's
  proof against all of it (`LEAN.md`, "What a step rests on").

## Facts about terms

- `introduced`: the number system each letter in scope at a step is
  introduced in, narrowed where a later line narrows it. Both read it,
  through the shared said-once rule (`citing::reason`), so that a membership
  one backend proves the other can too.
- `said_sums`: the sums each step writes that the page says are numbers
  once. Metamath proves their memberships from it.
- `said_finite`: the sets the theorem's hypotheses, defines and bound
  letters make finite, each with why (`citing::finite::FiniteBy`): a line
  says so, a line gives its count as a number (|Y| = 2), a part of a
  finite set by the line `B ⊆ A`, a line gives its count by the counts of finite
  sets (|X| = |Y|·m of a finite Y), a define, or a letter
  bound only over sets of finite sets; and, per hypothesis, the sets only it
  makes finite, since a line giving a count that may be 0 cannot vouch for
  itself. Whether any other set
  is finite, and why, is `citing::finite::finite_by` over these: ∅, a listed
  set, a range, and A ∖ B, A ∩ B, A ∪ B, 𝒫A, a set-builder or an image of
  finite parts, the functions from a finite set to a finite set, and the
  product of two finite sets, and f[A] of a finite A; a letter bound only over
  sets of finite sets
  counts a define applied whose value is such a set, S of S ∈ U(k). Every
  backend asks that one function, and none decides it for itself.
- `set_systems`: the number system each set letter of numbers holds. Lean
  types the letter by it.
- `thing_types`: which of the theorem's sets, members and maps' sides hold
  things of one type (`citing::things::ThingTypes`), read over its
  hypotheses and then every line of its page: A and B of `f : A → B` apart,
  X and Y of `X × Y` and a and b of `(a, b)` apart, C of `C ⊆ A` with A, what
  the functions of a set T take and give, of `T ⊆ the functions from X to Y`,
  with X and with Y, and
  the places of two products or pairs a line joins, place by place: a with X
  and b with Y of `(a, b) ∈ X × Y`. The same rule reads an item's sentences. Lean gives
  each type its own type variable.
- `typed`: the function types the lines in scope at each step say, which a
  citation of an item over a function is read with. Lean reads it.
- `asserted`, `opener_asserted`: what a `let` line asserts that the page does
  not read as a formula, such as `f : A → B be one-to-one`. Lean writes it as
  a hypothesis.
- `places_shown`: each term a step puts where a notation's definition asks a
  number system (both sides of a ≡, the places of "divides" and "is prime"),
  with how the step shows it is in that system: said once, or beside an
  equation a line the step names says, with which side of the equation the
  term is and the line stating the other side's membership, or the
  closure table's row that puts it there (`Besides`, `WholeRow`). The
  entry places the equation and the other side's line, each by its line
  and the sentence or part that states it (`Besides::equation_at`,
  `other_at`, each a `FirstAt`). Lean proves the second from the two
  lines at those places, and does not look through the lines the step
  names.
- `members_shown`: the same of each claim the `membership` method proves
  whose term is in its system beside an equation, as the value of a define
  the claim cites (`ShownBy::Define`), or as a function's value by the type
  a cited line gives it (`ShownBy::Typed`), by the line its reason is on.
  Lean proves it the same way.
- `inspected`: for each claim the `inspection` method decides holds, a
  step's or a requires line's, by the line its reason is on, the case that
  decided it (`Inspection`): an "or" of what a term is, read against a
  cited membership of a range or a listed set, with where in that line the
  membership stands (`OneOf::at`, a `FirstAt`);
  whether a number is prime; that nothing is in ∅; a membership of a
  listed set, or its denial; the size of a listed set; the size of a set
  taken by a property from a listed set, or that set said equal to the
  members it keeps; or another. Lean
  proves each case one way. Of a set taken by a property from a listed
  set, and of its size, which listed members the property keeps, in the
  list's order (`kept`). A size a cited "for all" gives a term, deg(A) of
  "for all x ∈ V, deg(x) = |…|", is read as that size.
- `cleared`: for each step or calculation row whose `algebra` or
  `inequalities` clears a denominator other than numerals, by the line its
  reason is on, each term it divides by and why it is not 0: a line the reason rests on says so
  (`Stated`, with what says it, `d ≠ 0`, `0 < d` or another sign, and the
  sentence it is read from, the line itself or a fact implying it, `d ∈ ℕ`
  of `d > 0`, placed as a `FirstAt`, `place`); it is numerals; or it is a
  positive integer, which the one membership rule puts in ℕ (`Positive`,
  with the derivation, `shown`, and where the derivation takes a stated
  line as it stands, that line's place, `stated_at`).
  A product, a quotient, a negation or a power to a numeral is taken by its
  parts where each part is shown not 0, and whole otherwise
  (`citing::nonzero_parts`).
  Lean writes a fact for each and clears the divisions by `field`: a stated
  line by its `h.ne'`, a positive integer of letters alone by `positivity`,
  and one by any other derivation by the bound a membership step proves it
  by (`said_bound`, `typed_bound`), `0 < d`, by its `.ne'`.
  Metamath proves each the same way: numerals by their value, `Positive`
  from the derivation (`recorded_positive`, `nnne0d`), and `Stated` from
  that sentence alone.
- `conditions`: each partial operation a step's claim, a requires line, a
  calculation row or a let's rule writes, by the line the claim's reason is
  on (a let's own line for its rule). Each entry holds the operation as
  written, what its condition asks there (`n − 2 ≠ 0`; a size written in a
  claim or a define, the n − 1 of an (n − 1) × (n − 1) minor, asks to be in
  ℕ, and the n of a minor asks n ≥ 2, each shown as any condition is, a
  letter by its `let n ∈ ℕ`), and how each part
  is shown (`ConditionBy`): a line the claim rests on (`Stated`, placed as
  `cleared`'s are), the line itself (`Opened`, another sentence or what a
  binder it opens says), numerals alone, the membership rule (`Member`,
  with the derivation), a letter in the range its introducing line puts
  it in (`Introduced`), a permutation's value σ(x) ∈ X (`Permuted`, with
  how σ ∈ the permutations of X and how x ∈ X are each shown), or a
  member of a part of the set (`Within`: τ ∈ S from τ ∈ Y and Y ⊆ S,
  a ∈ S from a ∈ S ∖ Y, τ ∈ Y ∪ {a} from both). Metamath reads
  `Numerals`, and `Permuted` with the `Within` inside it. `cleared` is
  narrower: it is what an `algebra` or
  `inequalities` reason multiplies through by, which may also be a
  denominator of a line it combines.
- `held_by_lines`: the parts of the terms each reason writes, and of the
  lines it names, that those lines put in a number system, by the line the
  reason is on: a step's, a requires line's, a let's requires line's, or
  the reason under a define that says a kind. Each carries how, as the one membership rule derives it
  (`Shown`, `methods::membership::shown`): a stated line, the walk of what
  the page says once with each part it took as it stands, a closure-table
  row with its parts, a sum by its term, a power, a function's value by a
  cited type and the point in its domain, a term by cases, or a cited
  equation beside a term with that term's own derivation. Metamath proves
  the tree (`derived_membership`); Lean reads it. Lean
  names a part whole only from such a line, m of m² from `m ∈ ℕ` where the
  step names it, and never from a line the reason does not name.
  Where the derivation is a stated line, the entry places it
  (`HeldByLines::stated_at`, a `FirstAt`): the line, and the sentence or
  the part of an "and" that states it, a requires line by its label. Lean
  writes a term of a wider type that a line the step names puts in ℤ,
  `a/k` of `a/k ∈ ℤ`, as the integer that line gives, and takes the line
  from here, not by looking through the lines the step names.
  Each entry also keeps the other spellings the page writes its part in,
  which the check reads as the one part (`HeldByLines::spelt`): `3 · m²`
  on the entry for `3 · m^2`. Lean asks the record of a part by the tree
  it writes, and finds the entry by an exact match on its term or one of
  these, with no standard form of its own.
- `commuted_by_lines`: for each step, requires line, calculation row and
  substitute row, by the line its reason is on, the notations its claim and
  its lines write in more than one order of their parts, |AB| in one and
  |BA| in another (`Targets::written_in_other_orders`). An algebra,
  inequalities or transitivity reason reads the two as one term. Lean first
  takes the lines it cites and its goal to one order, by exact rewrites with
  the swap lemmas.
- `rows_commuted`: for each `inequalities` row after the first, and each
  one-manipulation requires line, the notations written both ways round in
  it and the row above, or the relation the requires line is made of: |AB|
  above and |BA| below (`formulas::rows_commuted`). Metamath reads it to put
  each such pair in one order before the manipulation.
- `read_at`: each "for all" a line a step may cite says that the step reads
  at the letter of a `let` of the header or of a block around it, with
  that letter, by the step's index:
  "for all x ∈ ℝ, x < x + 1" read at the y of the block's `let y ∈ ℝ`. Lean
  reads a cited "for all" at that letter and at no other. Each reading
  records the `let` line that puts the letter in its set
  (`ReadAt::opened_by`), which Lean passes as the reading's guard, `hK7`.
  Each reading names the line that says the "for all" (`ReadAt::line`). A
  part of a set said as `X ⊆ A` is read as "for all x ∈ X, x ∈ A". The
  Metamath writer reads a line at a block's letter only where a reading
  says so: at a block's opening, those of the first step below its `let`.
- `at_member`: each step and requires line the checker reads at a member
  of its claim's "for all" (`SYNTAX.md`, a step said of every member), by
  the line of its justification, with the binder taken off: the letter and
  its set (`AtMember`). "for all X ⊆ A" is read as "for all X ∈ 𝒫A", so its
  set is 𝒫A. It holds what `citing::at_a_member` decides of a define, an
  item and the three methods that prove one fact, and an instantiation that
  reads a letter at the claim's own (`Instantiated::at_claim`). A step not
  here is proved whole. Metamath proves the body at the member and
  generalises (`by_method_written`). Lean opens the one binder, `intro k
  h_k`, and proves the body. Neither decides it for itself.
  `SuppliedBy::Bound`, the claim's own membership, is given only in such a
  step.
- `statement_bounds`, `bounds`: what the statement's hypotheses, and the
  lines in scope above each step, bound below, y − 3 ≥ 0 of `y ≥ 3` or
  x ≥ 1 of `x ∈ ℕ` (`citing::bounds`), read with the letters in scope,
  each with the sentence that says it (`Bound::said_by`). Lean writes a
  square root or a real power of a base at least 0 as a real one, as
  Metamath proves `√x ∈ ℝ` from `0 ≤ x`. Where Lean converts a power, it
  proves the exponent at least 0 from that sentence. Inside a formula, what
  its earlier parts and its binders' sets bound is recorded too
  (`part_bounds`). A sum's term Lean reads under its range by the shared
  rule as it writes it (`citing::bounds::inside_sum`).
  Each bound a line in scope states carries where it stands
  (`Bound::said_at`, a `FirstAt`), placed as a citation of the line is:
  the line, and the sentence or part of an "and" that says it, a requires
  line by its label. A bound no line states, one read from a part of a
  formula before the part it bounds or a fact the checker derives, has
  none. Lean takes the line it proves a bound from at that place.
- `statement_roots`: what the hypotheses say without writing it, `A ≥ 0`
  of a real letter A where one asserts an order √A is a side of, since only
  a real number is ordered and √A is real only of an A at least 0
  (`bounds::roots_said`). None of a letter a hypothesis bounds. Each is
  among the statement's bounds and every step's. Lean, whose real root is
  taken of every number, states it.
- `step_bounds`: for each step, what its own lines bound below besides the
  lines in scope: its requires lines, the lines it cites, a cited "for all"
  read at the block's letter, and a membership shown beside an equation.
  Lean writes a substitution's casts from it.
- `part_bounds`, `statement_part_bounds`: what is bound below inside a
  formula, beside the lines in scope (`PartBounds`).
  - `before`: what the parts before a part bound, keyed by those parts:
    x ≥ 0 of `x > 0` for the √x of "there is x ∈ ℝ such that x > 0 and
    x² < √x". The parts are those before a later part of an "and", a comma
    conjunction, an implication or a conditional.
  - `binders`: the least a binder's letter is by the set it runs over, 0
    of the x of "for all x ∈ ℕ₀", and of a define's argument in its domain.

  `part_bounds` holds, by the step's index and read with the step's
  letters and `bounds`, every formula written at the step, each term of a
  calculation among them. That is its
  claim and requires lines, the lines that open the block it owns, the
  lines it and its rows cite, and what it cites at the values
  (`Cited::met_trees`, `Cited::given`, `Cited::unfolded`, the values
  themselves). It also holds what it instantiates, substitutes into or
  obtains from, the defines written at it, and what the block it stands in
  owes. It holds each formula its reasons read without identity elements,
  both as recorded and as read (`identities_dropped`,
  `ReadWithout::without`), since Lean writes both where it takes one to
  the other. `statement_part_bounds` holds the statement's formulas, as the page
  writes them and with its defines written out (`statement_written`), read
  with the header's letters and `statement_bounds`. An item's group holds
  its own (`GroupFacts::part_bounds`). Lean writes each formula knowing
  them. A lookup the record holds nothing for declines the theorem.
  Metamath writes √x one way whatever is known, and reads none of them.
- `page_bounds`: what any line of the theorem bounds below. That is the
  statement's hypotheses, the lines in scope at every step and every
  requires line (a step's or a naming `let`'s), each term at the greatest
  bound a line gives it. A term naming a header define is there again with
  the define written out. Lean writes a square root or a real power in one
  form throughout from it, since the statement's may come before the line
  that shows its base is at least 0.
- `finite_at`: for each step, the sets the lines in scope make finite,
  `W is finite`, `|W| = m`, or `B ⊆ A` of a finite A, each with why, as
  `said_finite` keeps them. A count records whether its number is at least
  1 by the step's bounds, which says whether its line is written
  `W.ncard = 2` or `W.encard = m`, and so how a backend proves W finite
  from it.
- `claim_finite`: for each sentence of each step's claim, the sets the
  claim's other sentences make finite, and those it vouches for itself by a
  count at least 1 (`SentenceFinite`). It is read of the page as written,
  with defines written out.
- `defines_read`: the defined names each reason is read with written out,
  by the line the reason is on. The written-out record (`written`) leaves
  off a define it writes out everywhere, so what remains is what a backend
  writes out at that step. Lean writes out every define listed, by its
  equation; one whose value is of a wider type than its name, e = p/d for
  an integer e, first moves its places to that type (`qify`, `rify`). A
  listed define Lean has no equation of is a gap.
- `combinations`: how each `algebra` claim is made of the lines it cites,
  by the line its reason is on (`AlgebraMade`): a sum of cited equations,
  each with its multiplier written as a page term (`Combination`); a
  disequality rescaling a cited one by a number, with how its claim is read
  back (`Rescaled`); or pairs compared coordinate by coordinate (`Pairs`).
  Between matrices it is a sum of cited equations, each with its
  multiplier, a number or a matrix on the left or right (`MatrixCombined`).
  In a claim of numbers, a cited equation between matrices is taken into a
  number between a row and a column (`MatrixCombined::into_number`,
  `RowAndColumn`, None for the identity), transposed first where
  `transposed` says so.
  Each also records the factor the checker cleared the equation by, where
  it divided by a term other than a numeral, and the claim's own factor
  (`MatricesCombined::cleared`). A cited w = x/c is cleared by c, and both
  backends multiply each equation as the page writes it by its multiplier
  times its factor, over the claim's (`multiplier_as_written`).
  Both backends write the making recorded and search for none.
- `one_by_one`: for each `algebra` step that reads a 1 × 1 product as a
  number, by the line its reason is on (`OneByOneRead`). It records:
  - each piece as it is held, `held`: xᵀ·y and yᵀ·x are held alike, so
    they are one number;
  - each piece met the other way round to how it is held, `turned`;
  - each word a 1 × 1 piece was taken out of, `taken_out`: (u·uᵀ)·v as
    (uᵀ·v)·u, with the pieces and the rest.

  Metamath reads a turned piece by `ovtpos` and takes a piece out by
  `gmcamu1l` and `gmcamu1r`. Lean proves each turned piece as a fact `ht`
  by `entry_transpose_one`, and `matrix_normal` takes the pieces out.
  Neither decides an orientation for itself.
- `shapes`: the shape of each matrix and vector letter and of each defined
  name, `A` of `let A be an n × m matrix over ℝ`: its rows, its columns,
  and whether its entries are real or complex (`checker::shapes`,
  `Shape`). A vector is a matrix of one column. Beside them are the number
  letters a `let` line puts in ℝ, the letters it puts in ℕ (those a size
  may be), the functions into ℝ, and the shape of each value of a function
  into matrices, B(k) of `B : {0, …, n} → the n × n matrices over ℂ`. Each
  backend builds a product, a sum and a transpose at the sizes recorded
  here, and holds a matrix real or complex as its entries are recorded.
  Neither works a size out for itself.
- `equal_by_algebra`: terms the checker took as one where the page writes
  them apart, each pair equal by algebra with no facts
  (`checker::equal_by_algebra`, `TakenAsOne`).
  - `sizes` holds the theorem's sizes of matrices met so, (n + 1) − 1 and
    n.
  - `values` holds, by the line an `algebra` reason is on, the values of a
    function it read as one, f(n) and f(n + 1 − 1), the one it was read
    with first.

  Each backend proves the pairs equal where it needs them one, and finds no
  pair for itself.
- `identities_dropped`: each formula a reason reads with its identity
  elements dropped (`SYNTAX.md`, "An identity element goes without
  saying"), by the line the reason is on (`formulas::identities_read`,
  `ReadWithout`): which formula (`DroppedIn`: the claim, a cited line, a
  requires line, a row, a link's term, a case's assumption; a cited
  item's hypothesis, a sentence of it as met, or a part a reading asks
  first, at the citation's values; a fact of a cited definition read
  backwards that no line shows, `P = 1·P` of "1 divides P"; an
  instantiated line at its values; a condition it asks, or the membership
  of a value it is given, and the line that supplies each: `|x − 0| < p`
  from `|x| < p`; what a substitution makes; a part of a
  step's claim where it ends a block or the proof, and what that part
  owes; an end of a `transitivity` chain and the claim's side there; a
  recursion rule's value and the claim's side it meets; a fact an
  `exhibit` asks of its values and the line that shows it; a part of what
  an `obtain` claims and the part of the "there is" it meets; a
  calculation link and the line it cites; a side of an equation, in a
  define step, a calculation link or a `transitivity` chain's link citing
  a define, met with the define read out, `DefineEquation` (a chain's link
  keyed by its place in the chain, `DefineAt::in_chain`): `h(x) = 2·x`,
  with h the map sending y to
  2·y + 0, records the drop that leaves `2·x`; or a fact a membership took),
  the formula as read, and
  each element dropped: its place, the operation and element
  (`Dropped`), what it leaves, and how that is in ℂ (`Shown`). The rest
  of the record keeps the page's text; this says what was read away.
  A drop where a step ends is recorded with how what it leaves is a
  number; `formulas::ends_unnumbered` refuses one where nothing shows it.
  Metamath proves each drop by the operation's identity law, its
  hypothesis by `shown` (x + 0 = x needs x ∈ ℂ); Lean reads the
  written record, whose drops are placed again in each formula written
  out. A leftover that divides, the n of 1/n read from 1/(n·1), joins the
  divisors its step clears (`cleared`, `formulas::cleared_with_drops`).
  The formula as read, each drop made, is `ReadWithout::without`, which
  both the checker and Lean use.
- `interval_ends`: each closed interval a line lets a letter range over,
  with how its ends are numbers (`IntervalEnds`). Metamath proves a member
  real from it (`out_of_interval`).
- `element_systems`: the number system each letter the page puts in sets
  of numbers is in, the widest of them, A of `A ∈ ℝ ∖ ℚ`. Lean gives `let A
  be an element` that type.
- `function_systems`: the function letters a line types between sets of
  numbers, f of `f : ℤ → ℝ`, with the systems of the domain and the
  codomain.
- `define_values`: the steps that say which numbers a define's values are
  among, by the define's name: a type, `f : ℕ → ℚ`, or the values at every
  member, `for all x ∈ ℚ, g(x) ∈ ℕ`, each marked by which it is. The define
  says none itself (`SYNTAX.md`). Lean builds a function in the widest
  numbers a type gives it, and narrows it at a step saying its values are
  among narrower numbers than Lean computes them in.
- `written`: the record with what the theorem's file defines outside it
  written out, T(k + 1) of `define T(k) := k(k + 1)/2` as (k + 1)(k + 2)/2,
  and each phrase as its meaning, its facts read again of the page as
  written. Lean, which has no name for such a function, reads this record.
  The substitution records are written out too. A define written out moves
  a substitution's places, `s(n + (j + 1))` becoming a sum over its range,
  so they are found again between the start written out and what the
  putting makes, written out. One whose places are not found so is left
  out.
- `item_facts`, of the library's reading rather than a theorem's: for each
  group of each item, what its hypotheses bound below and make finite, and
  for each sentence it concludes, the number systems of its set letters.
- `property_domains`, of the library's reading: for each item, the set each
  property its `let` lines name is of, read (ℕ of "P be a property of the
  elements of ℕ").
