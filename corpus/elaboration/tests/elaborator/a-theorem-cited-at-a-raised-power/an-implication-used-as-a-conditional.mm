$( tests/elaborator/a-theorem-cited-at-a-raised-power/an-implication-used-as-a-conditional, elaborated from tests/elaborator/a-theorem-cited-at-a-raised-power.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-theorem-cited-at-a-raised-power.an-implication-used-as-a-conditional $p |- ( ( ( A e. RR /\ ( 1 < A -> 0 < A ) ) /\ 1 < A ) -> 0 < A ) $=
    ( cr wcel c1 clt wbr cc0 wi wa simpr simpl syl mpd ) ABCZDAEFZGAEFZHZIZOIZOPROJSRQROKNQJLM $.
$}
