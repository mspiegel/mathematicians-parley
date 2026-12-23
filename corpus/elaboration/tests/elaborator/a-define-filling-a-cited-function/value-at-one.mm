$( tests/elaborator/a-define-filling-a-cited-function/value-at-one, elaborated from tests/elaborator/a-define-filling-a-cited-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  tests.elaborator.a-define-filling-a-cited-function.value-at-one $p |- ( ( A : NN --> RR /\ A. k e. NN ( A ` k ) = ( k + 1 ) ) -> ( A ` 1 ) = ( 1 + 1 ) ) $=
    ( cn cr wf cv cfv c1 caddc co wceq wral wa simpr wcel wi 1nn a1i id fveq2d oveq1d eqeq12d rspcv syl mpd ) CDAEZBFZAGZUGHIJZKZBCLZMZUKHAGZHHIJZKZUFUKNULHCOZUKUOPUPULQRUJUOBHCUGHKZUHUMUIUNUQUGHAUQSZTUQUGHHIURUAUBUCUDUE $.
$}
