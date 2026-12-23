$( tests/elaborator/chains/a-step-claiming-a-chain, elaborated from tests/elaborator/chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.chains.a-step-claiming-a-chain $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ A = B ) /\ B = C ) /\ ( A + 1 ) = 5 ) -> ( C + 1 ) = 5 ) $=
    ( cr wcel wa wceq c1 caddc co c5 simpr simpl syl jca simpld simprd eqtrd oveq1d eqeq1d mpbid ) ADEZBDEZFZCDEZFZABGZFZBCGZFZAHIJZKGZFZULCHIJZKGUJULLUMUKUNKUMACHIUMABCUMUGUIUMUGUIUMUJUGUJULMZUJUHUGUHUIMZUFUGLZNZNZUMUJUIUOUHUILZNZOZPUMUGUIVBQRSTUA $.
$}
