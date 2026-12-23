$( tests/elaborator/reading-equations/a-chain-pair-substituted-into, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.a-chain-pair-substituted-into $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( A = B /\ B = C ) ) /\ C = 2 ) -> A = 2 ) $=
    ( cr wcel wa wceq c2 simpl simpr syl simpld simprd eqtrd eqeq2d mpbid ) ADEZBDEZFZCDEZFZABGZBCGZFZFZCHGZFZACGAHGUGABCUGUBUCUGUEUDUEUFIZUAUDJZKZLUGUBUCUJMNUGCHAUEUFJOP $.
$}
