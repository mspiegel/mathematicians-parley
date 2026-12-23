$( tests/elaborator/unfolding-the-named-sentence/the-second-sentence-unfolded, elaborated from tests/elaborator/unfolding-the-named-sentence.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m t x $.
  $d A m t x $.
  $d B m t x $.
  $d C m t x $.
  tests.elaborator.unfolding-the-named-sentence.the-second-sentence-unfolded $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ ( A C_ B /\ A C_ C ) ) -> A. t e. A t e. C ) $=
    ( cvv wcel wa wss vx cv wral simpr syl wb dfss3 a1i mpbid vm wceq id eleq1d cbvralvw bitr4i ) BEFZCEFZGZDEFZGZBCHZBDHZGZGZIJZDFZIBKZAJZDFZABKZULUJUOULUKUJUHUKLUIUJLMUJUONULIBDOPQUOURNULUORJZDFZRBKURUNUTIRBUMUSSZUMUSDVATUAUBUQUTARBUPUSSZUPUSDVBTUAUBUCPQ $.
$}
