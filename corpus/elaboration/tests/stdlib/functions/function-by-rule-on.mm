$( tests/stdlib/functions/function-by-rule-on, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  $d B x $.
  tests.stdlib.functions.function-by-rule-on $p |- ( ( A e. _V /\ B Fn A ) -> ( x e. A |-> ( B ` x ) ) Fn A ) $=
    ( cv cfv cmpt wfn cvv wcel wa gfnmptfv a1i ) ABADCEFBGBHICBGJABCKL $.
$}
