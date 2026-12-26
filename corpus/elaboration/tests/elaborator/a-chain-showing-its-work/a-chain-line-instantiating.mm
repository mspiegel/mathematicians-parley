$( tests/elaborator/a-chain-showing-its-work/a-chain-line-instantiating, elaborated from tests/elaborator/a-chain-showing-its-work.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.a-chain-showing-its-work.a-chain-line-instantiating $p |- ( ( A : RR --> RR /\ A. x e. RR ( A ` x ) = ( x + 1 ) ) -> ( A ` 2 ) = 3 ) $=
    ( cr wf cv cfv c1 caddc co wceq wral wa c2 c3 simpr wcel wi 2re a1i id fveq2d oveq1d eqeq12d rspcv syl mpd eqid oveq12i 2p1e3 eqtri eqtr4i eqtrd ) CCBDZAEZBFZUNGHIZJZACKZLZMBFZMGHIZNUSURUTVAJZUMUROUSMCPZURVBQVCUSRSUQVBAMCUNMJZUOUTUPVAVDUNMBVDTZUAVDUNMGHVEUBUCUDUEUFVANJUSVANNVAVANMMGGHMUGGUGUHUIUJNUGUKSUL $.
$}
