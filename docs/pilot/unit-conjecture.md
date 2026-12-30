# Pilot: the unit conjecture is false

G. Gardam, *A counterexample to the unit conjecture for group rings*, Annals
of Mathematics 194 (3), 2021, Theorem A. It is the second Annals theorem done
here.

Take a group P in which no element but the identity has a positive power equal
to the identity. Such a group is torsion-free. Add its elements with coefficients 0
and 1, where 1 + 1 = 0. The sums form a ring, 𝔽₂[P]. A single element of P has
an inverse in it. The conjecture said that nothing else does. Gardam found a
sum of 21 elements that has one.

---

## Theorem unit-conjecture-false

The proof is `proofs/annals/unit-conjecture.proof`. Two more theorems stand in
it: `the-group-exists`, that there is such a group P, and `no-torsion`, that P
is torsion-free.

---

## What the statement says

P has two generators, a and b, and two relations, b⁻¹·a²·b = a⁻² and
a⁻¹·b²·a = b⁻². The phrase `P is the group of a and b` says so: a subgroup that
holds both is P, and any two elements of any group that satisfy the relations
are the images of a and b under a map that keeps products. `the-group-exists`
shows that the phrase holds of some group, so the theorem is not empty.

With x = a², y = b² and z = (a·b)², the theorem writes out α and β, and
concludes that

- P is torsion-free,
- α·β = 1 and β·α = 1,
- α ≠ g for every g ∈ P.

---

## Rendered view

**Normal form.** x, y and z commute. Moving a or b past one of them keeps it
or turns it into its inverse: a·y = y⁻¹·a, a·z = z⁻¹·a, b·x = x⁻¹·b,
b·z = z⁻¹·b. So every element of P is xⁱ·yʲ·zᵏ·t, with t one of e, a, b and
a·b.

**The exponents are determined.** P acts on the integers in three ways. On the
first line a is m ↦ m + 1 and b is m ↦ −m. The other two do the same for b and
for a·b. The three motions of an element give back i, j, k and t.

**P is torsion-free.** Let gⁿ = e with n > 0. On one of the lines g moves every
number by the same amount, and gⁿ by n times it, so that amount is 0. If t is
not e, there is a line where the amount is odd, which 0 is not. If t = e, the
three amounts are 2i, 2j and 2k, so all are 0 and g = e.

**α has an inverse.** Write α = p + q·a + r·b + s·a·b and
β = k + l·a + m·b + n·a·b, where the eight parts are sums in x, y and z alone.
Move a, b and a·b to the right through the parts of the other factor. The
product comes to four parts again, and they are 1, 0, 0 and 0. Each is a
calculation in letters that commute. The same is done for β·α.

**α is no element of P.** The coefficients of e and of x in α are both 1: no
other term of α is a power of x, by the exponents above. If α were g, then g
would be e and also x, and e ≠ x. ∎

---

## How it differs from the paper

The paper works out β·α = 1 and takes α·β = 1 from it, since 𝔽₂[P] has no zero
divisors, a theorem it cites. Here both products are worked out. The paper cuts
the product down to two equations by a symmetry, and the page works out all
four parts.

The paper has P torsion-free because it is two Klein bottle groups joined along
a common subgroup. The page uses the three actions on ℤ. The paper writes pᵃ
for a⁻¹·p·a, which looks like a power, so the page writes each result out.

α and β were also read from the page by a separate program and multiplied in
the action on the three lines. Each has 21 terms, and both products are 1.

---

## What the pilot reveals

1. **A method for the ring.** `ring algebra` decides an equation in 𝔽₂[G]. A
   cited line g·h = k·g tells it how to move g past h. Neither the checker nor
   the library knows anything of P: the rules for moving a and b are lines of
   the proof.
2. **The product is cut into parts.** The page names each part and what it
   becomes when a or b moves past it, and proves the four sums one at a time.
   Putting the four sums together is the same for both products, and is the
   lemma `four-parts`. Without it each product took more than Lean's budget.
3. **One term at a time.** That no other term of α is a power of x is
   `the-other-terms`, which adds 19 terms one by one. Each step cites
   `one-term-more` with the exponents of its term.
4. **A lemma lost its hypothesis.** A statement that puts an element of G in a
   sum of the ring did not read where the lemma was cited, and the checker
   dropped it without a word. The checker now reads it, and refuses a
   statement that reads only with the proof below it
   (`a-lemma-with-an-element-in-a-ring`).
5. **Many letters.** `four-parts` lets 27 letters and a group. The Metamath
   backend had 26 names to give them, and stopped without a message. It now
   goes on to set.mm's variables for operations and relations.
6. **A define inside another.** Lean's `set` put a define's name in the lines
   above it: where the page says `m = y⁻¹·(1 + x + …)` and names r below, Lean
   had `m = y⁻¹·r`, and a step that cites m alone could not use it. The writer
   now uses `set!`, which changes no line above
   (`a-define-named-in-one-above-it`).
