$( tests/notations/powers/a-half-power, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.powers.a-half-power $p |- ( ( A e. RR /\ 0 <_ A ) -> ( A ^c ( 1 / 2 ) ) = ( sqrt ` A ) ) $=
    ( cr wcel cc0 cle wbr wa c1 c2 cdiv co ccxp csqrt cfv wceq simpr cc simpl id syl recn cxpsqrt jca simprd ) ABCZDAEFZGZUFAHIJKZLKZAMNZOZUGUFUKUEUFPUGAQCZUKUGUEULUGUEUEUEUFRUESTAUATAUBTUCUD $.
$}
