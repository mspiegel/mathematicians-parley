$( tests/stdlib/functions/function-by-rule-domain, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  $d B x $.
  tests.stdlib.functions.function-by-rule-domain $p |- ( ( A e. _V /\ B Fn A ) -> dom ( x e. A |-> ( B ` x ) ) = A ) $=
    ( cv cfv cmpt cdm wceq cvv wcel wfn wa gdmmptfv a1i ) ABADCEFGBHBIJCBKLABCMN $.
$}
