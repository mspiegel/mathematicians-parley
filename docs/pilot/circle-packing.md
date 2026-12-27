# Pilot: a circle packing with no square curvature

S. Haag, C. Kertzer, J. Rickards and K. E. Stange, *The local-global
conjecture for Apollonian circle packings is false*, Annals of Mathematics 200
(2), 2024, Theorem 1.6. It was the first Annals theorem done here.

Start with four circles that all touch each other, with curvatures −3, 5, 8
and 8. A curvature is 1 over the radius, and −3 is the outer circle, which
holds the others. Two circles touch any three of the four, so each circle can
be swapped for the other one. Swapping for ever fills the outer circle. No
curvature that comes up is a square, though remainders alone do not forbid it.

---

## Theorem no-square-curvature

The proof is `proofs/annals/circle-packing.proof`. Three files come before it:

- `touching-circles`: what four touching curvatures satisfy, and what a swap
  keeps.
- `quadratic-avoids`: some value of a quadratic shares no factor with a given
  odd number.
- `marked-circles`: the mark, defined below.

Reciprocity for odd numbers is `odd-reciprocity`, in
`proofs/wiedijk/quadratic-reciprocity.proof`.

---

## What the statement says

It is about four sequences of integers that start at −3, 5, 8, 8. At each
step one of them is replaced by twice the sum of the other three, less itself,
and the other three stay. Then no term of any of them is a square.

Any circle of the packing is reached by finitely many swaps, so this covers
them all. That circles have these curvatures is geometry, and the page does
not prove it. It proves nothing about circles, only about the curvatures.

---

## Rendered view

(m | n) is the symbol of m over an odd n > 0, 1 or −1 where m and n share no
factor. The size of a is a or −a, whichever is positive.

**What every four curvatures satisfy.** 2(a² + b² + c² + d²) = (a + b + c + d)²,
and the sum is positive. a and b are 5 modulo 8, and c and d are multiples of
4. No prime divides all four. A swap keeps each of these. A number that is 5
modulo 8 is no square, so only c and d are left.

**The mark.** Let n be the size of a. Say that n marks b, c and d if there are
v, s and t with (v | n) = −1 and, modulo n,

    b ≡ v·s²,   c ≡ v·t²,   d ≡ v·(s + t)².

At the start n = 3, v = 2 and s = t = 1. Swapping b, c or d keeps the mark:
2(b + c) − d ≡ v·(s − t)².

**Lemma 1.** If the size of b marks a, c and d, then the size of a marks b, c
and d.

*Proof.* For every x, the number e = (a + b)x² − (a + b + c − d)x + c is the
curvature of a circle that touches both a and b.

1. For some x, e shares no factor with a or b. A prime of a or b that divides
   all three coefficients would divide a, b, c and d.
2. Modulo b, e is v·(s·x + t)², so (e | size of b) = −1.
3. 4(a + b)e + 4ab is a square. So 4ab is a square modulo e. With
   e = ±2^i·w and w odd, reciprocity turns (w | a) and (w | b) into (a | w)
   and (b | w), which agree. 2 has the symbol −1 at both sizes. So
   (e | size of a) = (e | size of b) = −1. If e < 0, then 4ab is a square
   plus 4(a + b)(−e), so a and b are both positive, and −1 has the symbol 1
   over both.
4. (b + c − d)² ≡ 4bc (mod a), so b, c and d are e times squares modulo a,
   with roots that add up as the mark asks. ∎

**Lemma 2.** If the size of a marks b, c and d, then c is no square.

*Proof.* Suppose c = w².

1. If c = 0, then 4ab = (a + b − d)², and a and b are positive and share no
   factor. So a is a square, and it is 5 modulo 8.
2. If not, let q be the odd part of c. Some odd circle g touches a and c and
   shares no factor with q, by the argument of step 1 above. So it shares none
   with c. By Lemma 1 the mark passes from a to g, and it gives
   (c | size of g) = −1. But the symbol of a square is 1. ∎

**Theorem.** *Proof.* By induction over the swaps, the size of a always marks
b, c and d. To swap a itself, pass the mark to b, swap a, and pass it back.
Then Lemma 2 says that c is no square, and with c and d exchanged, that d is
none. ∎

---

## How it differs from the paper

The paper gives every circle of a packing a symbol, even circles too, and
joins any two circles by a path of neighbours that share no factor. Here only
odd circles carry a mark, and it passes between two odd circles that touch.
Two signs need care. The size of a negative a is 3 modulo 8, not 5, and the
sign this brings into the law is the symbol of −1, so (m | size of a) = (a | m)
either way. The other is a negative e, in step 3 above.

---

## Database items

`corpus/stdlib/divisibility.records`, the simple rules of the symbol:
`symbol-product`, `symbol-of-product`, `symbol-congruent`,
`symbol-of-square`, `symbol-over-one` and `symbol-of-one`. Neither library's
law of reciprocity is cited, nor its laws at −1 and 2. The page proves all
three.

---

## What the pilot reveals

1. **A phrase can hold four numbers.** `a touches b between c and d` stands
   for seven conditions, and `a bars b between c and d` adds the mark. Each
   lemma is proved once and cited with the letters exchanged.
2. **"n is the size of a" is written `a = n or a = −n`.** It is a hypothesis of
   a lemma like any other, and no absolute value has to stand in the symbol.
3. **A lemma about letters keeps the induction short.** The four cases of a
   swap are `barred-after-swap`, over eight integers. The induction cites it
   once, at the terms of the sequences.
4. **A number named before the first step.** `let m = 2·h + 1, a positive
   integer`, by `membership`, had no Lean form
   (`a-define-in-the-naturals-by-membership`). Nor had an equation put inside
   an exponent (`an-equation-put-inside-an-exponent`), or a phrase whose
   meaning opens with another phrase (`a-phrase-within-a-phrase`).
