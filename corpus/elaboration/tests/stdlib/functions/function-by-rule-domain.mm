$( tests/stdlib/functions/function-by-rule-domain, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  $d B x $.
  tests.stdlib.functions.function-by-rule-domain $p |- ( ( A e. _V /\ B Fn A ) -> dom ( x e. A |-> ( B ` x ) ) = A ) $=
    ( cv cfv cmpt cdm wceq cvv wcel wfn wa gdmmptfv a1i ) ABADCEFGBHBIJCBKLABCMN $.
$}
