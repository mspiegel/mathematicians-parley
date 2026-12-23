$( tests/elaborator/reading-sentences/a-second-sentence-in-a-calculation-link, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-sentences.a-second-sentence-in-a-calculation-link $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 /\ B = 2 ) ) -> B = ( 1 + 1 ) ) $=
    ( cr wcel wa c1 wceq c2 caddc co simpr syl eqid oveq12i 1p1e2 eqtri eqtr4i a1i eqtrd ) ACDZBCDZEZAFGZBHGZEZEZBHFFIJZUFUEUDUBUEKUCUDKLHUGGUFHHUGHMUGUGHFFFFIFMZUHNOPQRS $.
$}
