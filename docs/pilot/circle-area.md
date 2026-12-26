# Pilot: the area of a circle

Theorem 57 of `SELECTION.md`, Wiedijk #9. For r > 0,

  ∫(−r to r) 2·√(r² − t²) dt = π·r².

The disc of radius r about (0, 0) has at each t from −r to r a vertical
chord of length 2·√(r² − t²). Its area is the integral of that length.
set.mm has the theorem in a mathbox, `areacirc`, and it is not cited.

---

## Theorems

The proof is `proofs/wiedijk/circle-area.proof`, nine lemmas and the
theorem. The ones that carry the argument:

- `chord-continuous`: 2·√(r² − t²) is continuous on [−r, r].
- `chord-moving` and `angle-less-product`: −r·cos(θ) has derivative
  r·sin(θ), and θ − sin(θ)·cos(θ) has derivative 2·sin(θ)².
- `root-at-an-angle`: √(r² − (−r·cos(θ))²) = r·sin(θ) for θ ∈ (0, π).

---

## Rendered view

Let f(t) = 2·√(r² − t²), and let G be an antiderivative of f, continuous on
[−r, r].

1. By the fundamental theorem the integral is G(r) − G(−r).
2. Let P(θ) = G(−r·cos(θ)). By the chain rule, for θ ∈ (0, π),
   P′(θ) = f(−r·cos(θ))·r·sin(θ) = 2r²·sin(θ)².
3. r²·(θ − sin(θ)·cos(θ)) has the same derivative. So the two change by the
   same amount from 0 to π.
4. P changes by G(r) − G(−r), and the other by π·r². ∎

---

## Decisions

1. **The statement is the integral only.** The page defines no area of a
   region. A note says why the integral is the disc's area.
2. **Two functions with one derivative, in place of a substitution rule.**
   The textbook puts t = −r·cos(θ) into the integral. The chain rule and
   `zero-derivative-ends` do the same work.
3. **sin′ = cos and cos′ = −sin are proved in Parley**, in
   `stdlib/trigonometry`, from the addition formulas and `sin-below-angle`.
