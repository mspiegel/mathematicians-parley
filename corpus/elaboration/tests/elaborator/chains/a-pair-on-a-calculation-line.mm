$( tests/elaborator/chains/a-pair-on-a-calculation-line, elaborated from tests/elaborator/chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.chains.a-pair-on-a-calculation-line $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ ( B = C /\ C = D ) ) /\ A = B ) -> A = D ) $=
    ( cr wcel wa wceq simpr simpl syl simpld simprd eqtrd ) AEFZBEFZGZCEFZGZDEFZGZBCHZCDHZGZGZABHZGZABDUEUFIUGBCDUGUBUCUGUEUDUEUFJZUAUDIZKZLUGUBUCUJMNN $.
$}
