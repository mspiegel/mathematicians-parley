$( tests/elaborator/reading-sentences/a-second-sentence-substituted-into, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-sentences.a-second-sentence-substituted-into $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 /\ A < B ) ) /\ B = 2 ) -> A < 2 ) $=
    ( cr wcel wa c1 wceq clt wbr c2 simpl simpr syl breq2d mpbid ) ACDZBCDZEZAFGZABHIZEZEZBJGZEZTAJHIUDUATUDUBUAUBUCKRUALMSTLMUDBJAHUBUCLNO $.
$}
