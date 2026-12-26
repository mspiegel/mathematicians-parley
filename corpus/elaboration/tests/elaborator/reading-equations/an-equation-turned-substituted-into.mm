$( tests/elaborator/reading-equations/an-equation-turned-substituted-into, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.an-equation-turned-substituted-into $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A + 1 ) = B ) /\ A = 2 ) -> B = ( 2 + 1 ) ) $=
    ( cr wcel wa c1 caddc co wceq c2 simpl simpr syl oveq1d eqeq1d mpbid eqcomd ) ACDZBCDZEZAFGHZBIZEZAJIZEZJFGHZBUEUBUFBIUEUCUBUCUDKTUBLMUEUAUFBUEAJFGUCUDLNOPQ $.
$}
