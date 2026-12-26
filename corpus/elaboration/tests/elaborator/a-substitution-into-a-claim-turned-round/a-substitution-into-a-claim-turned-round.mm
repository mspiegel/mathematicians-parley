$( tests/elaborator/a-substitution-into-a-claim-turned-round/a-substitution-into-a-claim-turned-round, elaborated from tests/elaborator/a-substitution-into-a-claim-turned-round.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitution-into-a-claim-turned-round.a-substitution-into-a-claim-turned-round $p |- ( ( A : NN0 --> NN /\ ( A ` 0 ) = 1 ) -> ( 0 + 1 ) = ( 0 + ( A ` 0 ) ) ) $=
    ( cn0 cn wf cc0 cfv c1 wceq wa caddc simpr eqcomd oveq2d ) BCADZEAFZGHZIZGOEJQOGNPKLM $.
$}
